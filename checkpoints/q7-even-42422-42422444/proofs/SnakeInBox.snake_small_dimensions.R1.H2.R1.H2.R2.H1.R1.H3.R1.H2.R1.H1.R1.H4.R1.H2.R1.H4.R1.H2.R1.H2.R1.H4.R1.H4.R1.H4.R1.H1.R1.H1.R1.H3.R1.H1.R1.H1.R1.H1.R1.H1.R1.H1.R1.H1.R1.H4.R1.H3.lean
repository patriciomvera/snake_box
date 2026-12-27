import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s38547 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 7453178242589612261398) (lf 57349)) (node (lf 2886000675) (lf 1008900880973791256) (lf 8191246185913173721150) (lf 2886000675)) (node (lf 97926681079912863791333380) (lf 981894675969933366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143526567) (lf 1103500665089097736) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 221195) (lf 3219847) (lf 8191264180520473935898) (lf 221195)) (node (lf 12550774955) (lf 1117015860944044056) (lf 12550774955) (lf 12550774955)) (node (lf 118760746303684) (lf 8486484160886587736122) (lf 118760746303684) (lf 118760746303684)) (node (lf 132507192058031) (lf 1103489672657010736) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5436219409) (lf 1080962874132037639) (lf 101166076264484) (lf 5436219409)) (node (lf 132504104607919) (lf 8412526040109193527340) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418129) (lf 119860189937736) (lf 62127843418129) (lf 62127843418129)) (node (lf 1121531563521802424) (lf 7010483398720960593928) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120409073868947) (lf 14228185172) (lf 7969849217236121141290) (lf 120409073868947)) (node (lf 35738356244535) (lf 8486340042399976734772) (lf 35738356244535) (lf 35738356244535)) (node (lf 1826911) (lf 131956025983066) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 7453160222693544607756) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335429) (lf 3211601) (lf 891813891356016662) (lf 1335429)) (node (lf 11611185315) (lf 131948911968280) (lf 909835981749305414) (lf 11611185315)) (node (lf 125907840311429) (lf 1117009263874179126) (lf 125907840311429) (lf 125907840311429)) (node (lf 7584145481) (lf 1103478675795738646) (lf 7584145481) (lf 7584145481))) (node (node (lf 112709673787525) (lf 98965375057944) (lf 7453277327278972731424) (lf 112709673787525)) (node (lf 95119232770189) (lf 8264952078723155656732) (lf 95119232770189) (lf 95119232770189)) (node (lf 120410416439491) (lf 8412616123096857378880) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192107185) (lf 1103490773510832196) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013723795) (lf 125351036895239) (lf 999889283538616356) (lf 12013723795)) (node (lf 3691405347) (lf 8486340038001930223660) (lf 3691405347) (lf 3691405347)) (node (lf 12544308436063486623812) (lf 8855473093253559795784) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204243271902) (lf 7969741112153366380552) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 2214846487) (lf 15301640203) (lf 7969849220534656024624) (lf 2214846487)) (node (lf 140200686117051) (lf 112162266251316) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008928926708908190) (lf 139654083887216) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211559) (lf 7010501415318493364236) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483134469) (lf 3211615) (lf 8781559988681230073878) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 1116998268757737496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127007486189767) (lf 1080987063388209206) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040681643) (lf 1103489671583268896) (lf 16040681643) (lf 16040681643))) (node (node (lf 253963) (lf 85771235541020) (lf 882793493264105504) (lf 253963)) (node (lf 3154468903) (lf 8412580074508629049372) (lf 3154468903) (lf 3154468903)) (node (lf 130305886822541) (lf 136352327729216) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 6124949611188743929864) (lf 2023651) (lf 2023651))) (node (node (lf 116560313417860) (lf 1080966172666970119) (lf 7305766428382346068006) (lf 116560313417860)) (node (lf 34638307680279) (lf 8855392013067104190508) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769417) (lf 9150611993433217990732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3514795) (lf 909828288926007304) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 1144034161448697946) (lf 891817192172601406) (lf 12819095703)) (node (lf 175926222913568) (lf 8486484157588052852788) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101313240) (lf 9371972933313251541088) (lf 15101313240) (lf 15101313240)) (node (lf 3260721) (lf 8781415867995595816972) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3162479) (lf 7453250302382673575962) (lf 581639)) (node (lf 828759099600830600) (lf 1008922871206674456) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964745) (lf 8265006138411358617658) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906480301) (lf 1103512761596231716) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 1026915282369413164) (lf 7305676355290286866468) (lf 1433735)) (node (lf 8781505959783715651750) (lf 8412724189696705167388) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 7449862223) (lf 9371981922920320254016) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 7453160220494521352200) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 954873077803057163) (lf 999890383050244134) (lf 32437673631771)) (node (lf 34638576050203) (lf 9371981911925203976236) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 8486511196778003169364) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211535) (lf 7453376393276635529224) (lf 3211535) (lf 3211535))) (node (node (lf 106113677910173) (lf 1144046256076603504) (lf 972888582535184458) (lf 106113677910173)) (node (lf 13624713411) (lf 1026922976333217846) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 1103458883646619656) (lf 1876069) (lf 1876069)) (node (lf 3522875) (lf 8191210129628363997196) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 7010483406417541988374) (lf 548869)) (node (lf 12013838499) (lf 1144008871808172056) (lf 8191264200311683235902) (lf 12013838499)) (node (lf 117111478853827) (lf 1080973869248479286) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143297191) (lf 720652914045222924) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1269899) (lf 3441021) (lf 7453223284083444187168) (lf 1269899)) (node (lf 6862972516324592599178) (lf 1117018059967332376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118760746287240) (lf 8486529196882861523002) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911023) (lf 1103500667773452336) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 1144013269854748683) (lf 855774094523088932) (lf 10805715081)) (node (lf 106114751766673) (lf 918828887084285996) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298487312) (lf 131954818023496) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2007277) (lf 6272631650169745866760) (lf 2007277) (lf 2007277))) (node (node (lf 8043618171440365453450) (lf 1026937269984591883) (lf 909820588586516522) (lf 8043618171440365453450)) (node (lf 69823350956079) (lf 8043645206227906461748) (lf 69823350956079) (lf 69823350956079)) (node (lf 12913153249393756454942) (lf 126458870415456) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391773) (lf 6272586616372495335436) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3342673) (lf 999900282413105174) (lf 1597575)) (node (lf 12148121765) (lf 900822184887795736) (lf 8191327255104513048646) (lf 12148121765)) (node (lf 8412670170696942895236) (lf 15301640246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8121000009) (lf 909809595953266710) (lf 8121000009) (lf 8121000009))) (node (node (lf 95118293049477) (lf 109960491499544) (lf 882806692772347936) (lf 95118293049477)) (node (lf 130304007577741) (lf 837755296490635292) (lf 130304007577741) (lf 130304007577741)) (node (lf 8043708269824413548682) (lf 9371846814931498893376) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175186096) (lf 1103500669249847366) (lf 16175186096) (lf 16175186096))) (node (node (lf 12147990675) (lf 136348770959414) (lf 828755801064947750) (lf 12147990675)) (node (lf 12148170899) (lf 8486367059599694495788) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 9372062992111659581512) (lf 119311307530437) (lf 119311307530437)) (node (lf 1148553160883421374) (lf 7010528434717234380808) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228112411) (lf 15436177510) (lf 8191237171017337569328) (lf 4228112411)) (node (lf 140200551866527) (lf 116560312827956) (lf 140200551866527) (lf 140200551866527)) (node (lf 1144036915530023070) (lf 8486529214475047567450) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326247) (lf 7969732107153134878732) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122437) (lf 3342687) (lf 7453205266386399789082) (lf 1122437)) (node (lf 15503581351) (lf 1008916274136809496) (lf 15503581351) (lf 15503581351)) (node (lf 1035937878814244998) (lf 1080989262411497526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857723052202) (lf 134700912476192) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 647199) (lf 1116978478823964700) (lf 909815091028377632) (lf 647199)) (node (lf 7449468967) (lf 9371810766343270563868) (lf 7449468967) (lf 7449468967)) (node (lf 1062962225558880396) (lf 8855419045659984740416) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1859763) (lf 7231754255613330292744) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856606773254) (lf 1144016568994218042) (lf 8781505954281794551846) (lf 10256632915856606773254)) (node (lf 65424633159703) (lf 125355869110316) (lf 65424633159703) (lf 65424633159703)) (node (lf 12691792317210304249880) (lf 9372062994310682837068) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3211529) (lf 1071957875511640072) (lf 3211529) (lf 3211529))) (node (node (lf 1318945) (lf 1080987065200279648) (lf 999903583229689918) (lf 1318945)) (node (lf 106115288670369) (lf 8486529193584326639668) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101264032) (lf 9372026976508780085344) (lf 15101264032) (lf 15101264032)) (node (lf 3391797) (lf 7453277316283856453644) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1630343) (lf 3457393) (lf 7969786158045244817434) (lf 1630343)) (node (lf 101166882275464) (lf 14630469656) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120437257) (lf 9150449853951027707962) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897071) (lf 1103489671985922086) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695919) (lf 1116987274916986924) (lf 8191120070829955956772) (lf 1695919)) (node (lf 62126769446957) (lf 9371954881531346681884) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 112163608428616) (lf 14966972615) (lf 14966972615)) (node (lf 8523800679) (lf 6125012661583527231496) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707987) (lf 1035937874518523976) (lf 7010555475006696325162) (lf 50031738707987)) (node (lf 1414164371814563866) (lf 837768490630168628) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558297154224275482) (lf 8855464092651374805076) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326223) (lf 8781541966586139164680) (lf 3326223) (lf 3326223))) (node (node (lf 123705863938193) (lf 10469212184) (lf 122058139484240) (lf 123705863938193)) (node (lf 14161600707) (lf 900825483422728246) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 1103472077786349576) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277119) (lf 8191237151226128269324) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 828753600967917590) (lf 548875)) (node (lf 15235080355) (lf 105557411676184) (lf 8781623061066245931070) (lf 15235080355)) (node (lf 117111747322053) (lf 13690830902) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071983720075411622) (lf 1103478675124649996) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 42334217707533) (lf 3359103) (lf 7305658338692754096160) (lf 42334217707533)) (node (lf 24741897609229) (lf 1144040757645852696) (lf 24741897609229) (lf 24741897609229)) (node (lf 99739700883462732043010058) (lf 8855473085556978401338) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203773452463) (lf 134703463465030) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1204243) (lf 109960223064118) (lf 7453367401470543560740) (lf 1204243)) (node (lf 16174817457) (lf 1026915279751790636) (lf 16174817457) (lf 16174817457)) (node (lf 6107603027) (lf 8486484168583169130568) (lf 6107603027) (lf 6107603027)) (node (lf 69826438225983) (lf 8191093033839028895752) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 156132798865434) (lf 1117009263874179083) (lf 999892582073499690) (lf 156132798865434)) (node (lf 69823216705591) (lf 8855301945472603127860) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195727) (lf 126459138850916) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211553) (lf 7231817308207136849932) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1335443) (lf 3490133) (lf 7969849206241004863510) (lf 1335443)) (node (lf 15369412773) (lf 1080966172666970136) (lf 1071967769371213898) (lf 15369412773)) (node (lf 56630151028807) (lf 17046683702) (lf 56630151028807) (lf 56630151028807)) (node (lf 1621361844068073544) (lf 765696606900404250) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 6346382602072256233604) (lf 1138712) (lf 999900283084193824) (lf 6346382602072256233604)) (node (lf 1062946280693907596) (lf 7084387479601361141788) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336231399437) (lf 116561118134336) (lf 42336231399437) (lf 42336231399437)) (node (lf 974899) (lf 1103503968053215306) (lf 974899) (lf 974899))) (node (node (lf 14295474309) (lf 900822189384204346) (lf 855785095410728998) (lf 14295474309)) (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 1098997070630109380) (lf 123158993305676) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3227907) (lf 8191120055436793167880) (lf 3227907) (lf 3227907))) (node (node (lf 6375858207) (lf 16643981323) (lf 7969903263730184568880) (lf 6375858207)) (node (lf 9371810785588751483038) (lf 9150539922645040398388) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332689952801) (lf 9150621008329054142554) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260715) (lf 7453232280287582666764) (lf 3260715) (lf 3260715)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 828752501724708890) (lf 11074117765)) (node (lf 11208532105) (lf 1117002666804314136) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 1117019159478976566) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941733) (lf 1103473179177041956) (lf 1941733) (lf 1941733))) (node (node (lf 1187975) (lf 900814488306286603) (lf 8781650066171335786528) (lf 1187975)) (node (lf 12819243183) (lf 9371846795140289593372) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 7969624018563054534664) (lf 991349) (lf 991349))) (node (node (lf 10604437638) (lf 12886040640) (lf 891803991053746214) (lf 10604437638)) (node (lf 11437512780695877238806) (lf 8855446056262632734764) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 126458065109076) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326217) (lf 855758701360300040) (lf 3326217) (lf 3326217))) (node (node (lf 35736342732817) (lf 1117018061242564708) (lf 107764488208452) (lf 35736342732817)) (node (lf 869299194036617376) (lf 9150620987438333214772) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1876195) (lf 9371981942711529554020) (lf 1876195) (lf 1876195)) (node (lf 3522869) (lf 882806691430170636) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205138888510980100) (lf 3252619) (lf 972878684917268506) (lf 9740205138888510980100)) (node (lf 32438613270563) (lf 16107044888) (lf 32438613270563) (lf 32438613270563)) (node (lf 5973352521) (lf 116560715481146) (lf 5973352521) (lf 5973352521)) (node (lf 13503584177088541343790) (lf 134701315129382) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 2214731789) (lf 12080701492) (lf 7231916400593078714404) (lf 2214731789)) (node (lf 11216124826914795126800) (lf 8855473069064303984668) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535523156041) (lf 8855355999663247949896) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 7231817306008113594376) (lf 16712130791) (lf 16712130791))) (node (node (lf 85232590957989897410068490) (lf 13691347020) (lf 792726998274670634) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 981883680853508148) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066907) (lf 9150621005030519259220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293463) (lf 8781559980984648679432) (lf 3293463) (lf 3293463))) (node (node (lf 1008894837821505680) (lf 1116978477548142616) (lf 7305793463174249873470) (lf 1008894837821505680)) (node (lf 8338874188302428700867) (lf 981890277923356726) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 134702523547656) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408193) (lf 7969903243938975268876) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 828759098526138390) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 442392) (lf 909834882237677636) (lf 1351717)) (node (lf 117111478853765) (lf 1008922871206674486) (lf 117111478853765) (lf 117111478853765)) (node (lf 7584145509) (lf 134699570298892) (lf 7584145509) (lf 7584145509))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 7305676353091263610912) (lf 81000833945388945089052676)) (node (lf 1351104630041640972) (lf 8412490002516081475612) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 13893214411) (lf 9372026955618059157562) (lf 13893214411) (lf 13893214411)) (node (lf 7584210993) (lf 134704671424600) (lf 7584210993) (lf 7584210993))) (node (node (lf 1269907) (lf 1138742) (lf 909817290051633188) (lf 1269907)) (node (lf 1466419) (lf 1144008871808253996) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8486529204579442917448) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388959) (lf 7010510420318724866056) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805813389) (lf 14630871130) (lf 972878686393663536) (lf 10805813389)) (node (lf 96114251527134608588390430) (lf 8043681235024925491252) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202833862815) (lf 131956831289446) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178789) (lf 7453205258689818394636) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3359067) (lf 7453376400973216923670) (lf 1089541)) (node (lf 8412526040113556504708) (lf 12885426200) (lf 1071975465952673872) (lf 8412526040113556504708)) (node (lf 12027736546106405347334) (lf 1117012562409111606) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15906660555) (lf 1103478676466827296) (lf 15906660555) (lf 15906660555))) (node (node (lf 7527046286980775231620) (lf 126453166161944) (lf 855771895499833376) (lf 7527046286980775231620)) (node (lf 3288719403) (lf 9371783744745506291740) (lf 3288719403) (lf 3288719403)) (node (lf 1495237412451287052) (lf 119859653066816) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023669) (lf 1103503968992739416) (lf 2023669) (lf 2023669))) (node (node (lf 116558702723204) (lf 981886982677020730) (lf 101166210482214) (lf 116558702723204)) (node (lf 12416622771) (lf 9150503889449974857772) (lf 12416622771) (lf 12416622771)) (node (lf 53332287332377) (lf 139651667968076) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326211) (lf 7969786148149640167432) (lf 3326211) (lf 3326211))) (node (node (lf 14966595743) (lf 1026940571136852058) (lf 999895880608383024) (lf 14966595743)) (node (lf 35738356162593) (lf 126455917625396) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 9372063002007264231514) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3522861) (lf 7231889365801174908940) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3211625) (lf 7453232287984164061210) (lf 13221798021)) (node (lf 12416589989) (lf 1080976068271767576) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852103) (lf 1144050653250650166) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175177933) (lf 1103490771363348516) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302667) (lf 11543863340) (lf 6494019616045590200356) (lf 1302667)) (node (lf 16040452267) (lf 126454307012636) (lf 16040452267) (lf 16040452267)) (node (lf 6375989323) (lf 9150611986836148224064) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 6272568599774962565128) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233353) (lf 1080969473014235200) (lf 7969903258232626429990) (lf 48930482233353)) (node (lf 16711622837) (lf 9150611975841031946284) (lf 16711622837) (lf 16711622837)) (node (lf 136354006204616) (lf 8412697198885266473044) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260685) (lf 7453367386077380771848) (lf 3260685) (lf 3260685))) (node (node (lf 87045020344130017658339344) (lf 1117019160754192486) (lf 108863999836230) (lf 87045020344130017658339344)) (node (lf 5033730115) (lf 864793387331960886) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 9150666050922397696102) (lf 15504007363) (lf 15504007363)) (node (lf 3522871) (lf 999900281742016524) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13490069641) (lf 3449251) (lf 7453367395972985421850) (lf 13490069641)) (node (lf 10994520700901422022666) (lf 1080983764853276696) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 119310502125765) (lf 125356808634426) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114734831) (lf 1103478677137915946) (lf 17114734831) (lf 17114734831))) (node (node (lf 3288473609) (lf 1008905281906409524) (lf 7969786163542802956324) (lf 3288473609)) (node (lf 106114751783085) (lf 9372026939125384740892) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192783) (lf 8486457146985404858440) (lf 62128917192783) (lf 62128917192783)) (node (lf 1693419988264583256) (lf 7969687068957837836296) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 120407060603027) (lf 1026932874555457612) (lf 101166478917674) (lf 120407060603027)) (node (lf 104466155389082) (lf 1144013269854765108) (lf 104466155389082) (lf 104466155389082)) (node (lf 122060489244826) (lf 9372062998708729348180) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522841) (lf 5682272791614206427148) (lf 3522841) (lf 3522841))) (node (node (lf 1008911880453062800) (lf 918828887084204056) (lf 8191237178713918963774) (lf 1008911880453062800)) (node (lf 55531042054213) (lf 1080969471201902646) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449927719) (lf 1103490769484300296) (lf 7449927719) (lf 7449927719)) (node (lf 3522881) (lf 6125012669280108625942) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 8191048005539336503318) (lf 90117)) (node (lf 6644129827) (lf 1026915279751708696) (lf 8781541996272953114686) (lf 6644129827)) (node (lf 97926681115941660810297348) (lf 1008916274136809526) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127008828350631) (lf 1103503963624030216) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 352267) (lf 3375485) (lf 972862187813601306) (lf 352267)) (node (lf 11745452195) (lf 1144037459110920216) (lf 11745452195) (lf 11745452195)) (node (lf 110514207752328) (lf 8412724206189379584058) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203907735759) (lf 1103490772168654896) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 9731940489) (lf 1080962874132037643) (lf 999900283352629284) (lf 9731940489)) (node (lf 12953460909) (lf 8486313016404165951532) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 123158724870216) (lf 62128917192777) (lf 62128917192777)) (node (lf 1121531563521802424) (lf 7305631303900850290696) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6862900449933387776138) (lf 14228217940) (lf 8191210146121038413866) (lf 6862900449933387776138)) (node (lf 35738356244527) (lf 8855274923874838855732) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034767) (lf 136354072559706) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 675616915288408076) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597573) (lf 3244369) (lf 909828289865531414) (lf 1597573)) (node (lf 12148056227) (lf 136347495350296) (lf 8191264204709729747014) (lf 12148056227)) (node (lf 8412670172896167502018) (lf 1144030862041055286) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121016393) (lf 134702523662358) (lf 8121016393) (lf 8121016393))) (node (node (lf 95118293082253) (lf 9328574488) (lf 792721500716531744) (lf 95118293082253)) (node (lf 130303739125925) (lf 8412526031313100505116) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893198019) (lf 8486403099391829803072) (lf 13893198019) (lf 13893198019)) (node (lf 16175186156) (lf 134703328395332) (lf 16175186156) (lf 16175186156))) (node (node (lf 14161207443) (lf 125351036895243) (lf 8191327236412815376420) (lf 14161207443)) (node (lf 3691405331) (lf 9150422824656682041388) (lf 3691405331) (lf 3691405331)) (node (lf 1531287650886656082) (lf 9150620998433449492552) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 140204243271870) (lf 8191102041038283653128) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 4228128799) (lf 15301959780) (lf 7305793455477668479024) (lf 4228128799)) (node (lf 140200686117039) (lf 8412634130898297126964) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479582) (lf 139654620758136) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227943) (lf 7305649320498383061004) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630618117) (lf 3244383) (lf 972859988790345750) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1144019866924613656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127007486173379) (lf 1117015860944044086) (lf 127007486173379) (lf 127007486173379)) (node (lf 15235375275) (lf 909815093511405600) (lf 15235375275) (lf 15235375275))) (node (node (lf 385035) (lf 10470121500) (lf 7453376406470775062560) (lf 385035)) (node (lf 4228243499) (lf 8486367050803601473564) (lf 4228243499) (lf 4228243499)) (node (lf 129756131049668) (lf 139650862661696) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023635) (lf 6272523563778688778248) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1080966172666970123) (lf 7453340380972290916390) (lf 1237015)) (node (lf 30239992635415) (lf 9150539918246993887276) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287234073) (lf 8855473095452583051340) (lf 53332287234073) (lf 53332287234073)) (node (lf 3547567) (lf 101164197216264) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 1026943867054456843) (lf 909831590682116158) (lf 14966579351)) (node (lf 106115691389105) (lf 8855419039062914973748) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709958062240) (lf 9150621011627589025888) (lf 123709958062240) (lf 123709958062240)) (node (lf 3309873) (lf 828759097855049740) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3244399) (lf 7969759136447480545306) (lf 1122439)) (node (lf 101166882275492) (lf 1026937269984591896) (lf 101166882275492) (lf 101166882275492)) (node (lf 4899528713) (lf 8412580091001303466042) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 101166210785318) (lf 1957999) (lf 1957999))) (node (node (lf 1695879) (lf 1035922481624170540) (lf 7453250307880231714852) (lf 1695879)) (node (lf 1450033) (lf 8486511165991677591580) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 9150666030031676768320) (lf 13893198023) (lf 13893198023)) (node (lf 8523817079) (lf 675614716265152520) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738724379) (lf 13422878792) (lf 1071947978161913894) (lf 50031738724379)) (node (lf 32439015923739) (lf 9150666019036560490540) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 9150593983432754987092) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244303) (lf 891787498379329544) (lf 3244303) (lf 3244303))) (node (node (lf 123705863954589) (lf 1144050654123114616) (lf 999910180299456586) (lf 123705863954589)) (node (lf 14161584323) (lf 1035930175722176566) (lf 14161584323) (lf 14161584323)) (node (lf 6778560549) (lf 1103464381204840456) (lf 6778560549) (lf 6778560549)) (node (lf 3162431) (lf 7305793435686459179020) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 548871) (lf 3260743) (lf 7453205264187376533526) (lf 548871)) (node (lf 15235063971) (lf 12080021528) (lf 972881979022901310) (lf 15235063971)) (node (lf 125907571876035) (lf 1117002666804314166) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805189808295) (lf 1103472078054785036) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1400971) (lf 3473789) (lf 738678305187987488) (lf 1400971)) (node (lf 1417261) (lf 1144039658134208536) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 8855464078357723643962) (lf 1663051) (lf 1663051)) (node (lf 17114718415) (lf 1103512762401538096) (lf 17114718415) (lf 17114718415))) (node (node (lf 11879456905) (lf 102263641554998) (lf 7969849213937586257956) (lf 11879456905)) (node (lf 132504104607917) (lf 11543167020) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553901350691461298454544) (lf 136352864600136) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1999084) (lf 7010501413119470108680) (lf 1999084) (lf 1999084))) (node (node (lf 8043618172539877081226) (lf 1026937272601968724) (lf 7969903260431649685546) (lf 8043618172539877081226)) (node (lf 69823350956063) (lf 8265006135112823734324) (lf 69823350956063) (lf 69823350956063)) (node (lf 105785658228184424664121374) (lf 131956428636256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440925) (lf 6493947545257412608012) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3375445) (lf 1071957876451164182) (lf 1204363)) (node (lf 11611185285) (lf 12482723864) (lf 8781650087062056714310) (lf 11611185285)) (node (lf 8412670172895966150788) (lf 15435874358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121098313) (lf 1103492969447112726) (lf 8121098313) (lf 8121098313))) (node (node (lf 112710479093893) (lf 112159514787864) (lf 909828290536620064) (lf 112710479093893)) (node (lf 130303739076749) (lf 864776894657511452) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 112163071557696) (lf 1679437) (lf 1679437)) (node (lf 16175169712) (lf 1103512763877933126) (lf 16175169712) (lf 16175169712))) (node (node (lf 14295474323) (lf 139647037456438) (lf 7453250308979743342630) (lf 14295474323)) (node (lf 12550824099) (lf 8855301941074556616748) (lf 12550824099) (lf 12550824099)) (node (lf 14564368595) (lf 116561923440716) (lf 14564368595) (lf 14564368595)) (node (lf 3162371) (lf 7231889363602151653384) (lf 3162371) (lf 3162371))) (node (node (lf 6375596059) (lf 16107233392) (lf 7453376415266868084784) (lf 6375596059)) (node (lf 864796144299262110) (lf 8265096207105371308084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1843297) (lf 8855464095949909688410) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 8191093036038052151308) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074084997) (lf 3375457) (lf 8191075029336124031002) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1026930672914726936) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035941177416278150) (lf 1117018059967332406) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 129757540335786) (lf 1103500666699710496) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 647215) (lf 810742494416699403) (lf 8191264183819008819232) (lf 647215)) (node (lf 7449600047) (lf 109961632350236) (lf 7449600047) (lf 7449600047)) (node (lf 129756131000460) (lf 9150566950839874437184) (lf 129756131000460) (lf 129756131000460)) (node (lf 1728691) (lf 7305541231908302716936) (lf 1728691) (lf 1728691))) (node (node (lf 86871553228934) (lf 1144016569262653498) (lf 7305793449980110340134) (lf 86871553228934)) (node (lf 11437260579116744491030) (lf 131952938975276) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622493385) (lf 119860995244116) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227913) (lf 7231979435594699227144) (lf 3227913) (lf 3227913))) (node (node (lf 35736342749213) (lf 1117015862219309152) (lf 1071961177267748926) (lf 35736342749213)) (node (lf 106115624272048) (lf 8855464075059188760628) (lf 106115624272048) (lf 106115624272048)) (node (lf 1859683) (lf 9372063005305799114848) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 792710505600253964) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3482023) (lf 882806692369694746) (lf 1122313)) (node (lf 101166882259080) (lf 15033171992) (lf 101166882259080) (lf 101166882259080)) (node (lf 5973286981) (lf 109963645616186) (lf 5973286981) (lf 5973286981)) (node (lf 69826572574799) (lf 1103490771497566246) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7600842271574581133446) (lf 1144008871808172043) (lf 8781415881189735350308) (lf 7600842271574581133446)) (node (lf 62125695672337) (lf 8486529180390187106332) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 8043699260418551283784) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 6272586614173472079880) (lf 8523800631) (lf 8523800631))) (node (node (lf 85231410240267290920763402) (lf 1117002666804314123) (lf 7231916403891613597738) (lf 85231410240267290920763402)) (node (lf 1414162721943142426) (lf 864790088797044788) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1558297154224209946) (lf 9150611997831264501844) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162391) (lf 909801896888844296) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454621) (lf 1026906483658555416) (lf 130854232637520) (lf 123708011454621)) (node (lf 15235342531) (lf 918839882200645686) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820260036) (lf 1103473177297993736) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3309887) (lf 7453376395475658784780) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 7453232285785140805654) (lf 286739)) (node (lf 12013887651) (lf 109955995058200) (lf 8781650082664010203198) (lf 12013887651)) (node (lf 125907840344261) (lf 1035940071326974006) (lf 125907840344261) (lf 125907840344261)) (node (lf 1108012517094375590) (lf 1103486371706159116) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 42334217674757) (lf 3383707) (lf 7453232291282698944544) (lf 42334217674757)) (node (lf 26941055082509) (lf 1117024657037197336) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175202411205714526218) (lf 9150620990736868098106) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 9372026984762097385646) (lf 111063023394890) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812127763) (lf 116557561364534) (lf 882795692287361060) (lf 1812127763)) (node (lf 16174686353) (lf 1035922479140749356) (lf 16174686353) (lf 16174686353)) (node (lf 14698586323) (lf 8486511190180933402696) (lf 14698586323) (lf 14698586323)) (node (lf 1720444884563640414) (lf 6272640657369000624136) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 156132798865420) (lf 1117009265149542484) (lf 855785096081817648) (lf 156132798865420)) (node (lf 69823216672799) (lf 9371810779537410097204) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202833862875) (lf 131956697071716) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244321) (lf 7453178237092054122508) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3539285) (lf 8191210135125922136086) (lf 1597587)) (node (lf 15369281669) (lf 1116994970222805016) (lf 8191327257303536304202) (lf 15369281669)) (node (lf 56630151012419) (lf 1026940568519524406) (lf 56630151012419) (lf 56630151012419)) (node (lf 1621361844068057160) (lf 1103492969715548186) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 7526974222789667537028) (lf 119856096296984) (lf 1071957877122252832) (lf 7526974222789667537028)) (node (lf 1062944631225090188) (lf 102265050841116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388872717) (lf 8486457142587358347328) (lf 44535388872717) (lf 44535388872717)) (node (lf 811091) (lf 134704670638160) (lf 811091) (lf 811091))) (node (node (lf 14295670941) (lf 12483354682) (lf 882806693175001126) (lf 14295670941)) (node (lf 1387172460461703204) (lf 8486403088396713525292) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1777753) (lf 126457528238156) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 7305703361494888349704) (lf 3252619) (lf 3252619))) (node (node (lf 10805829787) (lf 16644137080) (lf 8191264192615101841456) (lf 10805829787)) (node (lf 1144019871287591070) (lf 119858847760436) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 53332287299617) (lf 9371981937213971415130) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 6494019602851450667020) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3539297) (lf 7453223280784909303834) (lf 13221601413)) (node (lf 12416589991) (lf 1144024264971190296) (lf 12416589991) (lf 12416589991)) (node (lf 48933166964805) (lf 1144040757645852726) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941709) (lf 1103475378200330276) (lf 1941709) (lf 1941709))) (node (node (lf 1302673) (lf 918828887084204043) (lf 6272640672762163413028) (lf 1302673)) (node (lf 16040468655) (lf 116558702215196) (lf 16040468655) (lf 16040468655)) (node (lf 6376005711) (lf 9371954901322555981888) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 8190984947447971807240) (lf 958565) (lf 958565))) (node (node (lf 18143619768329) (lf 1026926274868150283) (lf 7969885243834116915238) (lf 18143619768329)) (node (lf 11437512784544503480342) (lf 9150593961442522431532) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454554312) (lf 131955623329876) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3178765) (lf 7969849198544423469064) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293661) (lf 1144039658134208523) (lf 972885284000301124) (lf 53330676293661)) (node (lf 106115221553312) (lf 9371981916323250487348) (lf 106115221553312) (lf 106115221553312)) (node (lf 15369789635) (lf 9150666049822886068324) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 909828289194442764) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143287027277830) (lf 3375481) (lf 999900282681540634) (lf 9740205143287027277830)) (node (lf 90067113590792198824411146) (lf 16643981336) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933703852041) (lf 9150539925943575281722) (lf 48933703852041) (lf 48933703852041)) (node (lf 110621361578709332299202606) (lf 1103500667102363686) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3288473613) (lf 12080021515) (lf 7305703376888051138596) (lf 3288473613)) (node (lf 91882494649641645491191824) (lf 9150620974244193681436) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750412365) (lf 9150503904843137646664) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114783975) (lf 7305604282303086018568) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008792731) (lf 981896878281670732) (lf 7969786166841337839658) (lf 102815008792731)) (node (lf 102816351084699) (lf 1026919677798301748) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245001371) (lf 9371981933915436531796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326231) (lf 972852292208951304) (lf 3326231) (lf 3326231))) (node (node (lf 1008911880453079196) (lf 1144000075715018776) (lf 7453367415764194721854) (lf 1008911880453079196)) (node (lf 1613893) (lf 1008911876090232886) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 855758703843328008) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3440961) (lf 8191264172823892541452) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 7453277321781414592534) (lf 1106053)) (node (lf 55528894341157) (lf 123151745204248) (lf 972885277557784644) (lf 55528894341157)) (node (lf 125907571875973) (lf 1026937269984591926) (lf 125907571875973) (lf 125907571875973)) (node (lf 8121016421) (lf 1103466581167652886) (lf 8121016421) (lf 8121016421))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 7453250305681208459296) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 8855211860285916020764) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 120410282221763) (lf 9372062984415078187066) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856716849) (lf 134705074077790) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1466515) (lf 119855827861558) (lf 7969903257133114802212) (lf 1466515)) (node (lf 3691421747) (lf 7084387488397454164012) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 8855464086054305038408) (lf 14698569875) (lf 14698569875)) (node (lf 140204310388927) (lf 7231871349203642138632) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 87971467575436) (lf 15033491552) (lf 999900284157935664) (lf 87971467575436)) (node (lf 96114251522628260181950494) (lf 8486403092794760036404) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612367) (lf 136354877866086) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195173) (lf 720652911562194956) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3391835) (lf 909809593470238742) (lf 872488965)) (node (lf 1368103) (lf 1026926274868150296) (lf 1071978764487606352) (lf 1368103)) (node (lf 12027736546106338197510) (lf 1144034160575987766) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906463915) (lf 134702523744288) (lf 15906463915) (lf 15906463915))) (node (node (lf 253969) (lf 131950724382744) (lf 7969849211738563002400) (lf 253969)) (node (lf 3288719399) (lf 7379562406379015110684) (lf 3288719399) (lf 3288719399)) (node (lf 1495239061920055308) (lf 123158187999296) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2007267) (lf 1071978764957499486) (lf 2007267) (lf 2007267))) (node (node (lf 116560313417874) (lf 1008908580441292858) (lf 972878685722574886) (lf 116560313417874)) (node (lf 12148170917) (lf 116559775957036) (lf 12148170917) (lf 12148170917)) (node (lf 66526426865737) (lf 9371954907919625748556) (lf 66526426865737) (lf 66526426865737)) (node (lf 3416479) (lf 855785093397463048) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 1080983766665396314) (lf 8191327243009885143088) (lf 10671579287)) (node (lf 175926223028272) (lf 131953475846196) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738332016672) (lf 8486529217773582450784) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3178801) (lf 7305676342096147333132) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3228009) (lf 7969741122048971030554) (lf 73735)) (node (lf 11879620745) (lf 1117004865827602456) (lf 11879620745) (lf 11879620745)) (node (lf 5436416071) (lf 7379562422871689527354) (lf 5436416071) (lf 5436416071)) (node (lf 16175177901) (lf 909817292534661156) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433739) (lf 981879282806915083) (lf 828755800930730020) (lf 1433739)) (node (lf 12819226791) (lf 131951865233436) (lf 12819226791) (lf 12819226791)) (node (lf 7449731147) (lf 9371972915721065496640) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 828744803935240200) (lf 2007269) (lf 2007269))) (node (node (lf 1261056275853262856) (lf 1116998270033264704) (lf 8191264187117543702566) (lf 1261056275853262856)) (node (lf 16711688377) (lf 9371972904725949218860) (lf 16711688377) (lf 16711688377)) (node (lf 136354476007624) (lf 8486484175180238897236) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293453) (lf 882780299124572168) (lf 3293453) (lf 3293453))) (node (node (lf 87046200935750735069642768) (lf 1144040758518464614) (lf 972886383511928902) (lf 87046200935750735069642768)) (node (lf 5033746499) (lf 12482723894) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 9372026979807314968678) (lf 15504007331) (lf 15504007331)) (node (lf 3359035) (lf 7231979437793722482700) (lf 3359035) (lf 3359035)))) (node (node (node (lf 900799099506311300) (lf 3506553) (lf 882790194729222170) (lf 900799099506311300)) (node (lf 10994520702000933650442) (lf 1026943867054456856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 110514274869385) (lf 131953878499386) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194319) (lf 909820591069544490) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957257) (lf 1026919677798285323) (lf 8191147092427720228900) (lf 5435957257)) (node (lf 132503030849709) (lf 9372062967922403770396) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750395977) (lf 8855392028460266979400) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775325369) (lf 8191047997842755108872) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 120409073885339) (lf 1035940073810214988) (lf 972878685991010346) (lf 120409073885339)) (node (lf 102816283967642) (lf 7084387492795500675124) (lf 102816283967642) (lf 102816283967642)) (node (lf 122060489179290) (lf 123159932829786) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162395) (lf 6272568601973985820684) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 954857684640038936) (lf 7453376422963449479230) (lf 1335331)) (node (lf 55531042086981) (lf 1116998268757737526) (lf 55531042086981) (lf 55531042086981)) (node (lf 6912794663) (lf 909801899371872264) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 6272586621870053474326) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 6125039690877872898070) (lf 155653)) (node (lf 11208532131) (lf 1080958476085461016) (lf 909831583702794302) (lf 11208532131)) (node (lf 97926681115943860034904068) (lf 1026930672914726966) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726941383) (lf 1103512759717183496) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 614411) (lf 3391869) (lf 6272631663363885400096) (lf 614411)) (node (lf 12550791339) (lf 1035953265466703896) (lf 12550791339) (lf 12550791339)) (node (lf 972888033719779464) (lf 8486511182484352008250) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114718439) (lf 1103492971191943216) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805715085) (lf 1080962875944468532) (lf 7305766427282834440228) (lf 10805715085)) (node (lf 11879686289) (lf 837764092583657516) (lf 11879686289) (lf 11879686289)) (node (lf 101553310987325458780586000) (lf 125357748158536) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 136905573990584) (lf 7453205256490795139080) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 8043492070650799079562) (lf 981901276328181844) (lf 7453367404769078444074) (lf 8043492070650799079562)) (node (lf 69823350956091) (lf 9371783757939645825076) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 139652607492186) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 6051225687487578062860) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1138823) (lf 3260753) (lf 101165136740374) (lf 1138823)) (node (lf 15369281699) (lf 139646432886808) (lf 972886377069412422) (lf 15369281699)) (node (lf 7822338331541218279556) (lf 14630469686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8121098341) (lf 855766400424722454) (lf 8121098341) (lf 8121098341))) (node (node (lf 112710479126669) (lf 102263909990424) (lf 8781442900588476366880) (lf 112710479126669)) (node (lf 130303739125901) (lf 8486313007608072929308) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698537163) (lf 8855337980866691924032) (lf 14698537163) (lf 14698537163)) (node (lf 132507124990128) (lf 1103500669115629636) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013756563) (lf 125353654517814) (lf 8781650068370359042084) (lf 12013756563)) (node (lf 12550840499) (lf 9371783753541599313964) (lf 12550840499) (lf 12550840499)) (node (lf 1531287650685304900) (lf 9371981927318366765128) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 140204243140798) (lf 8781397851398063046664) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 6375612447) (lf 15436144742) (lf 7453367408067613327408) (lf 6375612447)) (node (lf 140200686117023) (lf 8486421107193269551156) (lf 140200686117023) (lf 140200686117023)) (node (lf 9371954918371161129118) (lf 8412724223781565628506) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260711) (lf 7453223273088327909388) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630814725) (lf 3277151) (lf 8781650060673777647638) (lf 4630814725)) (node (lf 11745419427) (lf 918844280247222296) (lf 11745419427) (lf 11745419427)) (node (lf 927851487757353094) (lf 1144037459110920246) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 130857723248842) (lf 1103492970118201376) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 647179) (lf 1026906486276390940) (lf 891800692518862880) (lf 647179)) (node (lf 7449468971) (lf 8855301932278463594524) (lf 7449468971) (lf 7449468971)) (node (lf 112713499443340) (lf 8412697187890150195264) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023603) (lf 828739306377019400) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 1080966174479351866) (lf 7969849215037097885734) (lf 84022336846697872777953286)) (node (lf 34638307581975) (lf 119858310889516) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 9150621000632472748108) (lf 66526963769369) (lf 66526963769369)) (node (lf 3383707) (lf 972878683709308936) (lf 3383707) (lf 3383707))) (node (node (lf 14966841503) (lf 1026943869671735392) (lf 104465953325118) (lf 14966841503)) (node (lf 106115691389089) (lf 9150566944242804670516) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101313184) (lf 9371981940512506298464) (lf 15101313184) (lf 15101313184)) (node (lf 3326257) (lf 7010555458514021908492) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1237127) (lf 3285391) (lf 828759098794573850) (lf 1237127)) (node (lf 96768164659336) (lf 1035944469373550616) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852101) (lf 8486367067296275890234) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574823) (lf 134702523793446) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433759) (lf 1080958476085460999) (lf 765702101975515172) (lf 1433759)) (node (lf 35737416622125) (lf 8855446047466539712540) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972619) (lf 9372026958916594040896) (lf 14966972619) (lf 14966972619)) (node (lf 8121147495) (lf 7969669054559328321544) (lf 8121147495) (lf 8121147495))) (node (node (lf 32437673615379) (lf 13422911560) (lf 8781650069469870669862) (lf 32437673615379)) (node (lf 1414164371814629418) (lf 9372026947921477763116) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 50033349713947) (lf 9371954912317672259668) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260687) (lf 7969885227341442498568) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454623) (lf 774704900767711256) (lf 1071967774337515594) (lf 123708011454623)) (node (lf 15235326147) (lf 1080966172666970166) (lf 15235326147) (lf 15235326147)) (node (lf 13134604253569890156580) (lf 1103466580228128776) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3211583) (lf 7453367388276404027404) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 6272631657866327261206) (lf 155659)) (node (lf 11476983971) (lf 1116991671687872536) (lf 999903577189777470) (lf 11476983971)) (node (lf 117111747289283) (lf 1144024264971190326) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846534) (lf 1103473177566429196) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1663115) (lf 3506557) (lf 828753601639006240) (lf 1663115)) (node (lf 26941055131685) (lf 1080990361923141656) (lf 26941055131685) (lf 26941055131685)) (node (lf 50033081294923) (lf 9150611983537613340730) (lf 50033081294923) (lf 50033081294923)) (node (lf 17114718383) (lf 134702926594110) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 102263909990454) (lf 8191210142822503530532) (lf 11879587985)) (node (lf 132503030833297) (lf 981879282806997036) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461164236816) (lf 139651399532616) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2089087) (lf 7305649318299359805448) (lf 2089087) (lf 2089087))) (node (node (lf 1286173) (lf 1035944471856726100) (lf 8191264189316566958122) (lf 1286173)) (node (lf 34638576148527) (lf 8412580087702768582708) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913288357932668928030) (lf 136354475212896) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3522845) (lf 828747003226963980) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3391829) (lf 7305766419586253045782) (lf 1335435)) (node (lf 15369347237) (lf 1008908577555300376) (lf 972888576092667978) (lf 15369347237)) (node (lf 8412670172896167501956) (lf 16107044918) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1621357445350457416) (lf 134700241387542) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 112711552835717) (lf 116557561364504) (lf 101165807829024) (lf 112711552835717)) (node (lf 792728653582860428) (lf 10469425180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 44535388921925) (lf 8412634137495366893632) (lf 44535388921925) (lf 44535388921925)) (node (lf 958547) (lf 111058526797898) (lf 958547) (lf 958547))) (node (node (lf 14295670931) (lf 139647305891894) (lf 828759099599880230) (lf 14295670931)) (node (lf 12550824083) (lf 9150449846254446313516) (lf 12550824083) (lf 12550824083)) (node (lf 14295916741) (lf 8855392030659290234956) (lf 14295916741) (lf 14295916741)) (node (lf 3187075) (lf 7305676339897124077576) (lf 3187075) (lf 3187075))) (node (node (lf 4228112407) (lf 16107266160) (lf 891809488611885104) (lf 4228112407)) (node (lf 1144019871287689390) (lf 8412670159695316156468) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332690018385) (lf 9150612001129799385178) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195179) (lf 6272640659568023879692) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221568645) (lf 3408225) (lf 6272631660065350516762) (lf 13221568645)) (node (lf 11879637157) (lf 1035937872303685656) (lf 11879637157) (lf 11879637157)) (node (lf 1035941177349128326) (lf 1144039658134208566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857051963562) (lf 999887086058979360) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 81605370723245044590002182) (lf 94561624227851) (lf 8781559994178788212768) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8265042150715703230492) (lf 11879702699) (lf 11879702699)) (node (lf 1695823) (lf 8412724209487914467392) (lf 1695823) (lf 1695823)) (node (lf 1108019663920054450) (lf 7453115184498247565320) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 86871553228934) (lf 12886007872) (lf 7453367402570055188518) (lf 86871553228934)) (node (lf 11437512784544503578662) (lf 136350985551916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 123159530176596) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260681) (lf 7305766411889671651336) (lf 3260681) (lf 3260681))) (node (node (lf 35736342732825) (lf 1035953267949748324) (lf 891820490707484740) (lf 35736342732825)) (node (lf 106115624272032) (lf 9371972909123995729972) (lf 106115624272032) (lf 106115624272032)) (node (lf 6913040483) (lf 8855473108646722584676) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 7969786150348663422988) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9739988966106397196292) (lf 3359091) (lf 909828290133966874) (lf 9739988966106397196292)) (node (lf 1400875) (lf 15301640216) (lf 1400875) (lf 1400875)) (node (lf 48933166948361) (lf 9371846811632964010042) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574767) (lf 909818392046288934) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1187857) (lf 98959670804491) (lf 828759099465662500) (lf 1187857)) (node (lf 62126769446929) (lf 8855464061865049227292) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 8412634141893413404744) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 828747002958528520) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 1144024265575612488) (lf 7305703380186586021930) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 918833285130797108) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 9371972926716181774420) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227927) (lf 7969903241739952013320) (lf 3227927) (lf 3227927))) (node (node (lf 123708011454609) (lf 1035913683047514136) (lf 999917876880851032) (lf 123708011454609)) (node (lf 14161633475) (lf 954868679756480566) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820260004) (lf 1103475376321282056) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 891789697402585100) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548883) (lf 3244363) (lf 6494019608349008805910) (lf 548883)) (node (lf 15235113123) (lf 112155286749208) (lf 891820483728162884) (lf 15235113123)) (node (lf 112713432342661) (lf 1144026463994478646) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720617126) (lf 1103489670241091596) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 42334217805837) (lf 3408255) (lf 747685504442744864) (lf 42334217805837)) (node (lf 1351106279510458404) (lf 1144046255204073496) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12175256455500754599946) (lf 9371981919621785370682) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1974385) (lf 134703731900490) (lf 1974385) (lf 1974385))) (node (node (lf 5570256915) (lf 1105974) (lf 7453376408669798318116) (lf 5570256915)) (node (lf 132504104607889) (lf 1080958476085542956) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916739) (lf 9150593976835685220424) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640382) (lf 6494001586253917896712) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805813403) (lf 1144030862913814612) (lf 909828291610361904) (lf 10805813403)) (node (lf 96111964126363120197550110) (lf 7527172400960118521908) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195679) (lf 136354743648356) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277089) (lf 7969687071156861091852) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597603) (lf 3178841) (lf 7453367393773962166294) (lf 1597603)) (node (lf 125906229502117) (lf 1144016568389681176) (lf 8781623067663315697738) (lf 125906229502117)) (node (lf 12027628456416746422278) (lf 1035947767908483126) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16040960203) (lf 1103472079396962336) (lf 16040960203) (lf 16040960203))) (node (node (lf 7527046280383705464964) (lf 123154631229464) (lf 7305766425083811184672) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 8486340029205837201436) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1495239061920104516) (lf 9150539929242110165056) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 679987) (lf 122053643190352) (lf 679987) (lf 679987))) (node (node (lf 14295670917) (lf 12482723851) (lf 891813892429758502) (lf 14295670917)) (node (lf 169332575739954) (lf 9150485875051465343020) (lf 169332575739954) (lf 169332575739954)) (node (lf 53332287332425) (lf 131955086458956) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293443) (lf 7453277314084833198088) (lf 3293443) (lf 3293443))) (node (node (lf 10805829783) (lf 17046757502) (lf 8781560002974881234992) (lf 10805829783)) (node (lf 1144019321196232862) (lf 123157382692916) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401457315920) (lf 9150666044325327929434) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440941) (lf 828755799320117260) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3457381) (lf 6272640667264605274138) (lf 1351813)) (node (lf 11879637129) (lf 13690830872) (lf 11879637129) (lf 11879637129)) (node (lf 4899528773) (lf 1117024657037197366) (lf 4899528773) (lf 4899528773)) (node (lf 1941677) (lf 1103478676735262756) (lf 1941677) (lf 1941677))) (node (node (lf 1433745) (lf 954857684640038923) (lf 828753601907441700) (lf 1433745)) (node (lf 11745452199) (lf 9150539909450900865052) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 8486529200181396406336) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 5903633718300100444168) (lf 958549) (lf 958549))) (node (node (lf 48930482233367) (lf 1026926277485690944) (lf 8191246172719034187814) (lf 48930482233367)) (node (lf 12953526453) (lf 9371954890327439704108) (lf 12953526453) (lf 12953526453)) (node (lf 123159866671304) (lf 136353669906516) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195149) (lf 8191210127429340741640) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293657) (lf 1144039659006836836) (lf 999906881764573252) (lf 53330676293657)) (node (lf 1597507) (lf 9150666023434607001652) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 9372026978707803340900) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 101164465651724) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9731907717) (lf 3408249) (lf 7453340374375221149722) (lf 9731907717)) (node (lf 10994466657705893576714) (lf 17046683672) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436416009) (lf 9371900854828492554298) (lf 5436416009) (lf 5436416009)) (node (lf 13503584176538181550126) (lf 1103503965637296166) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 5435957261) (lf 1008905279020367879) (lf 7453277329477995986980) (lf 5435957261)) (node (lf 11216124835161333678096) (lf 9371981903129110954012) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843434573) (lf 116561655005256) (lf 62127843434573) (lf 62127843434573)) (node (lf 139654621749478) (lf 7453178234893030866952) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 120407194837147) (lf 1008918476045942860) (lf 8781442906086034505770) (lf 120407194837147)) (node (lf 104466155454634) (lf 1035926877187260468) (lf 104466155454634) (lf 104466155454634)) (node (lf 120410684874907) (lf 9150666041026793046100) (lf 120410684874907) (lf 120410684874907)) (node (lf 3408153) (lf 999873890375827464) (lf 3408153) (lf 3408153))) (node (node (lf 8265006124671624773776) (lf 94561624227864) (lf 882809985938522174) (lf 8265006124671624773776)) (node (lf 46734412161093) (lf 1026926274868150326) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1103486371437723656) (lf 1892455) (lf 1892455)) (node (lf 3473729) (lf 8781559983183671934988) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 855785094336987158) (lf 1138821)) (node (lf 10773132750418740527108) (lf 125351036895256) (lf 999906875724660804) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 1035944469373550646) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040457) (lf 1103469879702585366) (lf 6913040457) (lf 6913040457))) (node (node (lf 81000834017453136398098442) (lf 136348770959367) (lf 7010555469509138186272) (lf 81000834017453136398098442)) (node (lf 97318390292645) (lf 9150359765465805717532) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980291) (lf 7822320312737077985344) (lf 13758980291) (lf 13758980291)) (node (lf 7583965233) (lf 134706147819630) (lf 7583965233) (lf 7583965233))) (node (node (lf 1728659) (lf 119856096297014) (lf 8191264186018032074788) (lf 1728659)) (node (lf 3959857203) (lf 102266124582956) (lf 3959857203) (lf 3959857203)) (node (lf 981901281160872082) (lf 9150611991234194735176) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140204310257855) (lf 7305658325498614562824) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1302559) (lf 15033524320) (lf 1071957878195994672) (lf 1302559)) (node (lf 106115691405487) (lf 8855337974269622157364) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202699612319) (lf 139653412798566) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227941) (lf 6272631652368769122316) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 7969903249436533407766) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 1035933474257109016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 113812943986883) (lf 1026943867054456886) (lf 113812943986883) (lf 113812943986883)) (node (lf 16040878283) (lf 855771897982861344) (lf 16040878283) (lf 16040878283))) (node (node (lf 385041) (lf 136348770959384) (lf 8191210140623480274976) (lf 385041)) (node (lf 4228259887) (lf 105563585773596) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 125357211287616) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007251) (lf 5534653800828964536328) (lf 2007251) (lf 2007251))) (node (node (lf 116560313335940) (lf 1026922978950807610) (lf 999900283486847014) (lf 116560313335940)) (node (lf 12416622757) (lf 8265096202707324796972) (lf 12416622757) (lf 12416622757)) (node (lf 48933972287513) (lf 8486529206778466173004) (lf 48933972287513) (lf 48933972287513)) (node (lf 3449251) (lf 882806691161735176) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 1117012563684425818) (lf 8781623053369664536624) (lf 12819095707)) (node (lf 175926223028256) (lf 136351522422836) (lf 175926223028256) (lf 175926223028256)) (node (lf 1585320401054597152) (lf 8855464099248444571744) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211569) (lf 7453250294686092181516) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3309929) (lf 6494019610548032061466) (lf 188423)) (node (lf 12416491657) (lf 1144026463994478616) (lf 12416491657) (lf 12416491657)) (node (lf 44535120453641) (lf 7822284280641524072506) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676941) (lf 134701180911652) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695883) (lf 1008900880973791243) (lf 7010528450110397169700) (lf 1695883)) (node (lf 16040452263) (lf 136349911810076) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 8855473088855513284672) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 7010438362724686807048) (lf 2007253) (lf 2007253))) (node (node (lf 1261056276323049480) (lf 1144019867797536832) (lf 8781559997477323096102) (lf 1261056276323049480)) (node (lf 136352328261812) (lf 8855473077860397006892) (lf 136352328261812) (lf 136352328261812)) (node (lf 1117015867454554312) (lf 9150566961834990714964) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326221) (lf 7969876220142187741192) (lf 3326221) (lf 3326221))) (node (node (lf 87046201075363972919820304) (lf 1117024658312331376) (lf 1071965575314260038) (lf 87046201075363972919820304)) (node (lf 5570617411) (lf 981886979388424246) (lf 5570617411) (lf 5570617411)) (node (lf 1859779) (lf 9372063008604333998182) (lf 1859779) (lf 1859779)) (node (lf 3391803) (lf 7453340366678639755276) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3539321) (lf 7453376403172240179226) (lf 1138699)) (node (lf 11745468587) (lf 1035951066443415576) (lf 11745468587) (lf 11745468587)) (node (lf 119310502125705) (lf 139650460008506) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194287) (lf 1103492970789290026) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288604689) (lf 1026919680415924276) (lf 855785095276511268) (lf 3288604689)) (node (lf 12953460911) (lf 810742494550982700) (lf 12953460911) (lf 12953460911)) (node (lf 62127843418185) (lf 9150539933640156676168) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905708437720) (lf 6125039683181291503624) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 102815008776339) (lf 1080976070084001868) (lf 999900283755282474) (lf 102815008776339)) (node (lf 855786745484361882) (lf 102266661453876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 120410617757850) (lf 125358956118106) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195163) (lf 828744804203675660) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 11543085080) (lf 891817185193279550) (lf 2617548835)) (node (lf 46734412128261) (lf 954873077803057206) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029808136231) (lf 1103492968507588616) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 828747003898052630) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 828750302432985110) (lf 286725)) (node (lf 11476967587) (lf 1116987273641295896) (lf 7969903271426765963326) (lf 11476967587)) (node (lf 112713432342723) (lf 1035937872303685686) (lf 112713432342723) (lf 112713432342723)) (node (lf 135805726941351) (lf 1103464381473275916) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1155211) (lf 3416479) (lf 7305649331493499338784) (lf 1155211)) (node (lf 12550758563) (lf 1080989262411497496) (lf 12550758563) (lf 12550758563)) (node (lf 118760746303624) (lf 9371954898024021098554) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911055) (lf 134701986218032) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456909) (lf 1116991672963498036) (lf 7453340379872779288612) (lf 11879456909)) (node (lf 16174686381) (lf 864785690750533676) (lf 16174686381) (lf 16174686381)) (node (lf 101553901283135817486237712) (lf 126457259802696) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3113076) (lf 720650712538939400) (lf 3113076) (lf 3113076))) (node (node (lf 8043618172539944263818) (lf 1008922874092453972) (lf 7453376411968333201450) (lf 8043618172539944263818)) (node (lf 69823350956087) (lf 105565196386356) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364451407) (lf 125359358771296) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375389) (lf 6125012663782550487052) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204359) (lf 3293521) (lf 972878684648833046) (lf 1204359)) (node (lf 125906229436579) (lf 864793387331960856) (lf 1071965570347958342) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 15033172022) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584129097) (lf 1103489670912180246) (lf 7584129097) (lf 7584129097))) (node (node (lf 112711552868493) (lf 105562444922904) (lf 855785095008075808) (lf 112711552868493)) (node (lf 97318390243469) (lf 8855247889082935050268) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698504387) (lf 9150485886046581620800) (lf 14698504387) (lf 14698504387)) (node (lf 132507124990128) (lf 134703462613062) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 14161240211) (lf 131950724382774) (lf 6494019617145101828134) (lf 14161240211)) (node (lf 12148170915) (lf 8412580083304722071596) (lf 12148170915) (lf 12148170915)) (node (lf 1531287650886656068) (lf 9150666034429723279432) (lf 1531287650886656068) (lf 1531287650886656068)) (node (lf 140203706269886) (lf 6494019600652427411464) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2080595991) (lf 15435874315) (lf 882802289357127728) (lf 2080595991)) (node (lf 140200551866543) (lf 8855355988668131672116) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621381278) (lf 8486511200076538052698) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3309863) (lf 738667310071709708) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 6125039693076896153626) (lf 9463472261)) (node (lf 15503515811) (lf 13422362648) (lf 15503515811) (lf 15503515811)) (node (lf 8486430125394151096454) (lf 1035953265466703926) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857723248810) (lf 87968782614560) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 385055) (lf 1080949681804935196) (lf 8781541979780278698016) (lf 385055)) (node (lf 4228243495) (lf 9150449837458353291292) (lf 4228243495) (lf 4228243495)) (node (lf 129756131049612) (lf 8486484164185122619456) (lf 129756131049612) (lf 129756131049612)) (node (lf 1859795) (lf 7010393326728413020168) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 1116994971498381370) (lf 8191210143922015158310) (lf 10256524826167014998022)) (node (lf 65425170161687) (lf 123156845821996) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426767385) (lf 9150666036628746534988) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178761) (lf 999900281473581064) (lf 3178761) (lf 3178761))) (node (node (lf 8191210140627843104918) (lf 1035951066443415559) (lf 972881985465417790) (lf 8191210140627843104918)) (node (lf 106115691323553) (lf 8486511179185817124916) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709958062240) (lf 9150666047623862812768) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375413) (lf 7305703363693911605260) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1368199) (lf 3309935) (lf 7453277323980437848090) (lf 1368199)) (node (lf 101166211170440) (lf 1117009263874179096) (lf 101166211170440) (lf 101166211170440)) (node (lf 5436416069) (lf 8855301948771138011194) (lf 5436416069) (lf 5436416069)) (node (lf 62129856897103) (lf 1103486373450989606) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1695903) (lf 1080958476085461003) (lf 7969759141945038684196) (lf 1695903)) (node (lf 62126769446959) (lf 9150593952646429409308) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714443) (lf 9372062987713613070400) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 8191029983444245594120) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738740763) (lf 1026930672914726923) (lf 828759099868315690) (lf 50031738740763)) (node (lf 1414164371814629402) (lf 9372062976718496792620) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275530) (lf 8486529211176512684116) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293455) (lf 8191246156226359771144) (lf 3293455) (lf 3293455))) (node (node (lf 106113677893777) (lf 900805692213133336) (lf 118759604551760) (lf 106113677893777)) (node (lf 13624729795) (lf 1116994970222805046) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 1103469878763061256) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244351) (lf 882782498147827724) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 7453223278585886048278) (lf 286731)) (node (lf 12013854883) (lf 102258474139672) (lf 8191327250706466537534) (lf 12013854883)) (node (lf 125908377182403) (lf 954875276826345526) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 1103475376589717516) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155085) (lf 3539325) (lf 7010510433512864399392) (lf 1155085)) (node (lf 26941055131661) (lf 1117019159478976536) (lf 26941055131661) (lf 26941055131661)) (node (lf 50032947060803) (lf 9371972912422530613306) (lf 50032947060803) (lf 50032947060803)) (node (lf 140203773452495) (lf 134703329247300) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 792721505079361672) (lf 105562444922934) (lf 7305793448880598712356) (lf 792721505079361672)) (node (lf 12953460881) (lf 1008900880973873196) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 8412697192288196706376) (lf 1728595) (lf 1728595)) (node (lf 69826975096895) (lf 7453223270889304653832) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 18143888236557) (lf 1080980468130512980) (lf 8781559999676346351658) (lf 18143888236557)) (node (lf 34638576148511) (lf 8486367063997741006900) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913288357382577569822) (lf 139653010145376) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3178785) (lf 7010456379322219577356) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1597579) (lf 3424597) (lf 7453340372176197894166) (lf 1597579)) (node (lf 12148056197) (lf 1026922976333217816) (lf 999910174259544138) (lf 12148056197)) (node (lf 56629748359235) (lf 16643981366) (lf 56629748359235) (lf 56629748359235)) (node (lf 1621361843396968520) (lf 1103500666028621846) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 112711552966797) (lf 1105944) (lf 972878685319921696) (lf 112711552966797)) (node (lf 1062946280693907620) (lf 1144000075715231772) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921869) (lf 9150503900445091135552) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 134703731048522) (lf 974931) (lf 974931))) (node (node (lf 12147990661) (lf 864793392365174842) (lf 7453277330577507614758) (lf 12147990661)) (node (lf 837768498751226002) (lf 9371810775139363586092) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368581) (lf 9150539935839179931724) (lf 14564368581) (lf 14564368581)) (node (lf 3195139) (lf 7453250292487068925960) (lf 3195139) (lf 3195139))) (node (node (lf 6375596055) (lf 16644104312) (lf 909823887121399856) (lf 6375596055)) (node (lf 1144019871287689374) (lf 8486457135990288580660) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 53332690018337) (lf 8855473103149164445786) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244331) (lf 828753600296828940) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1155205) (lf 3490145) (lf 6493992588950267789338) (lf 1155205)) (node (lf 12416508069) (lf 1080973869248479256) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 1080990361923141686) (lf 1646665) (lf 1646665)) (node (lf 1974509) (lf 1103503965234642976) (lf 1974509) (lf 1974509))) (node (node (lf 1187979) (lf 864785690750451723) (lf 1071944679627030560) (lf 1187979)) (node (lf 11879702695) (lf 9150485866255372320796) (lf 11879702695) (lf 11879702695)) (node (lf 5436465227) (lf 8855446067257749012544) (lf 5436465227) (lf 5436465227)) (node (lf 2007157) (lf 630578719991365640) (lf 2007157) (lf 2007157))) (node (node (lf 10134634630) (lf 12885426187) (lf 882796791798988838) (lf 10134634630)) (node (lf 11437512784544503578646) (lf 8412724198492798189612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 125358553464916) (lf 136903762026697) (lf 136903762026697)) (node (lf 3293449) (lf 7453340364479616499720) (lf 3293449) (lf 3293449))) (node (node (lf 53328528777241) (lf 1080989262411497483) (lf 909834889216999492) (lf 53328528777241)) (node (lf 106115624206496) (lf 8855473082258443518004) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504023779) (lf 9150621013826612281444) (lf 15504023779) (lf 15504023779)) (node (lf 3506485) (lf 855785093665898508) (lf 3506485) (lf 3506485)))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 101165405175834) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 15435874328) (lf 32438747504683) (lf 32438747504683)) (node (lf 4899512329) (lf 112162668904506) (lf 4899512329) (lf 4899512329)) (node (lf 13503521126143398363182) (lf 1103492970520854566) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1140957193) (lf 98965375074356) (lf 7010555471708161441828) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 9150611967044938924060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1071978770998051014) (lf 8486421118188385828936) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17114800375) (lf 7010456377123196321800) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957989897477251082) (lf 954875280517398604) (lf 7453277332776530870314) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 12080037940) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066955) (lf 8855473099850629562452) (lf 122610245066955) (lf 122610245066955)) (node (lf 3277079) (lf 8191264170624869285896) (lf 3277079) (lf 3277079))) (node (node (lf 864779649745649808) (lf 1080949679992307736) (lf 1071975470918910040) (lf 864779649745649808)) (node (lf 15235375299) (lf 12885426230) (lf 15235375299) (lf 15235375299)) (node (lf 1099004218327990436) (lf 1103478674856214536) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3375425) (lf 909804095912099852) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548899) (lf 3342667) (lf 7453250300183650320406) (lf 548899)) (node (lf 8338730055520019054755) (lf 116553870131224) (lf 7969885260326791331908) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 14227767350) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870067985174806694) (lf 1103490769752735756) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 80999653353768227677749252) (lf 3441023) (lf 8191102054232423186464) (lf 80999653353768227677749252)) (node (lf 1351106279510458380) (lf 1144050653250650136) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410416455883) (lf 9150666026733141884986) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211025) (lf 16443179088) (lf 7584211025) (lf 7584211025))) (node (node (lf 1237139) (lf 442379) (lf 891802891542118436) (lf 1237139)) (node (lf 8855301943827497320592) (lf 1116987273641377836) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14295916691) (lf 9371954905720602493000) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563509310) (lf 828753600028393480) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10537361549) (lf 14630838362) (lf 101166881570864) (lf 10537361549)) (node (lf 96114251527134608856825886) (lf 109963242962996) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202833862863) (lf 139653278580836) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326241) (lf 7305631306099873546252) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7158066364012550996100) (lf 3342681) (lf 882787995705966614) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 918839882200645656) (lf 999917870841004112) (lf 125906229436549)) (node (lf 98531217785703672605851654) (lf 1080983764853276726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960171) (lf 1103473178908606496) (lf 16040960171) (lf 16040960171))) (node (node (lf 7527046286980976582794) (lf 125353654517784) (lf 7453340377673756033056) (lf 7527046286980976582794)) (node (lf 1433647) (lf 9150422815860589019164) (lf 1433647) (lf 1433647)) (node (lf 1495239061920104460) (lf 9371900858127027437632) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 13651122103079349665842) (lf 134706147213392) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 98966516678788) (lf 12483387450) (lf 909828290939273254) (lf 98966516678788)) (node (lf 169332575739940) (lf 112161729380396) (lf 169332575739940) (lf 169332575739940)) (node (lf 66526963769429) (lf 136353133035596) (lf 66526963769429) (lf 66526963769429)) (node (lf 3318163) (lf 792708306576998408) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 17046790270) (lf 972874282441506864) (lf 12819112095)) (node (lf 1581121) (lf 125356405981236) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315872) (lf 9372026973210245202010) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457325) (lf 7010528436916257636364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3178857) (lf 828753601236353050) (lf 1613957)) (node (lf 12416508041) (lf 1008918473160097816) (lf 12416508041) (lf 12416508041)) (node (lf 40136939708425) (lf 1144046255204073526) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177957) (lf 134702523777060) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695889) (lf 11543830572) (lf 7453232293481722200100) (lf 1695889)) (node (lf 12819226795) (lf 123155772080156) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 8855464081656258527296) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 6124994647185017716744) (lf 958517) (lf 958517))) (node (node (lf 48929945346057) (lf 1035933476740448320) (lf 909818389563260966) (lf 48929945346057)) (node (lf 136902151184565) (lf 8486529189186280128556) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354476007636) (lf 139652204838996) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244301) (lf 7305793433487435923464) (lf 3244301) (lf 3244301))) (node (node (lf 53330676293649) (lf 1080990363735162982) (lf 909835988728627270) (lf 53330676293649)) (node (lf 4765294659) (lf 9372026952319524274228) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 9372063007504822370404) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 972878683977744396) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13490004101) (lf 3424633) (lf 8191210137324945391642) (lf 13490004101)) (node (lf 10994520702001000833034) (lf 1026940568519524376) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5973286921) (lf 123157785346106) (lf 5973286921) (lf 5973286921)) (node (lf 16175194343) (lf 1103512761730449446) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731785) (lf 1008905279020367883) (lf 792723699739787300) (lf 2214731785)) (node (lf 11879702701) (lf 9150666010240467468316) (lf 11879702701) (lf 11879702701)) (node (lf 62127843434569) (lf 8412670170690432434248) (lf 62127843434569) (lf 62127843434569)) (node (lf 2039929) (lf 693629114774667272) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 1026932871938015243) (lf 909828291207708714) (lf 102814874558611)) (node (lf 104466155454618) (lf 1080962874132054068) (lf 104466155454618) (lf 104466155454618)) (node (lf 122060489244874) (lf 9372026969911710318676) (lf 122060489244874) (lf 122060489244874)) (node (lf 3490073) (lf 8191327221019652587528) (lf 3490073) (lf 3490073))) (node (node (lf 1008911880453079184) (lf 837764092583575576) (lf 7969876249829001691198) (lf 1008911880453079184)) (node (lf 55530505183301) (lf 1035933474257109046) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927751) (lf 1103489669972656136) (lf 7449927751) (lf 7449927751)) (node (lf 3506497) (lf 8191327223218675843084) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 882806692101259286) (lf 1204357)) (node (lf 10773348923200854310916) (lf 126450682740760) (lf 8781650085962545086532) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 1080980466318344246) (lf 117111747289221) (lf 117111747289221)) (node (lf 8121098343) (lf 1103472078725873686) (lf 8121098343) (lf 8121098343))) (node (node (lf 86321394720901) (lf 85771235328024) (lf 7305703374689027883040) (lf 86321394720901)) (node (lf 97318390292621) (lf 98966515908636) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698520779) (lf 109964048269376) (lf 14698520779) (lf 14698520779)) (node (lf 1657386792661942320) (lf 999903578733396030) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403111059) (lf 123154631229494) (lf 8781559996377811468324) (lf 10403111059)) (node (lf 3959873587) (lf 8412553061706957799468) (lf 3959873587) (lf 3959873587)) (node (lf 1744981) (lf 9371972920119112007752) (lf 1744981) (lf 1744981)) (node (lf 140203773386943) (lf 7453232278088559411208) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214846491) (lf 15301927012) (lf 7453340386469849055280) (lf 2214846491)) (node (lf 106115691405471) (lf 9150485879449511854132) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144037465621479630) (lf 136355548954736) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3162407) (lf 828752500785184780) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3162463) (lf 8191264178321450680342) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1080969471201902616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127007083520195) (lf 1035951066443415606) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040878251) (lf 1103486373048336416) (lf 16040878251) (lf 16040878251))) (node (node (lf 647185) (lf 139647305891864) (lf 7453367399271520305184) (lf 647185)) (node (lf 7449485359) (lf 8043645193033766928412) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 131954281152576) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007219) (lf 5682227753418909384712) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519223940) (lf 1035930178205564986) (lf 1071957877524906022) (lf 954862087519223940)) (node (lf 1098979476296319140) (lf 8486457131592242069548) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426865689) (lf 8855464088253328293964) (lf 66526426865689) (lf 66526426865689)) (node (lf 3482023) (lf 891813890416492552) (lf 3482023) (lf 3482023))) (node (node (lf 14966579355) (lf 1144034161180262490) (lf 8781650074967428808752) (lf 14966579355)) (node (lf 1441187619047604256) (lf 139650057355316) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025179297) (lf 9150612004428334268512) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 7969759128750899150860) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3342697) (lf 7010528444612839030810) (lf 319495)) (node (lf 12416589961) (lf 14227767320) (lf 12416589961) (lf 12416589961)) (node (lf 5973286983) (lf 105565599039546) (lf 5973286983) (lf 5973286983)) (node (lf 15906676909) (lf 1103500666968145956) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 1026915279751708683) (lf 7231889378995314442276) (lf 1302663)) (node (lf 16040583343) (lf 8486484144393913319452) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 9150620994035402981440) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 7305586267904576503816) (lf 2007221) (lf 2007221))) (node (node (lf 1269787) (lf 918844284475113544) (lf 972868784883367974) (lf 1269787)) (node (lf 1531963) (lf 9150620983040286703660) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 8412724220483030745172) (lf 1794139) (lf 1794139)) (node (lf 3162383) (lf 8191237149027105013768) (lf 3162383) (lf 3162383))) (node (node (lf 87046201075363972919787536) (lf 1144046255204073483) (lf 111063023091786) (lf 87046201075363972919787536)) (node (lf 13356277955) (lf 1008908577555300406) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 9372063014101892137072) (lf 1859747) (lf 1859747)) (node (lf 3440955) (lf 7969849200743446724620) (lf 3440955) (lf 3440955)))) (node (node (node (lf 106507) (lf 3187075) (lf 909811792493494298) (lf 106507)) (node (lf 11611234467) (lf 1080987063388209176) (lf 11611234467) (lf 11611234467)) (node (lf 119310502109321) (lf 8412697184591615311930) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735783) (lf 134702523875376) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5436088337) (lf 1035926877187244039) (lf 909828290805055524) (lf 5436088337)) (node (lf 16174686383) (lf 98967589650476) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 9371900862525073948744) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905708437688) (lf 828750301493461000) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 120409073901723) (lf 1117004867103031372) (lf 7453340383171314171946) (lf 120409073901723)) (node (lf 1564735) (lf 8412553066105004310580) (lf 1564735) (lf 1564735)) (node (lf 999919527894007962) (lf 126458467762266) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244315) (lf 7231799293808627335180) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 981879282806915096) (lf 7969885257028256448574) (lf 2885984291)) (node (lf 97926090784102505085681668) (lf 13422362678) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526599) (lf 134699301863432) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195205) (lf 7010456384819777716246) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p38547 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c01f846f00dd4ed61dc82f4a76716c4285530980b64cec42387a7047a004c0039308a677016c3a7877126754cbe9978240a76306340ed47e990ca1fa297ec0cd25fa077a9d7c113034e020c1b0834502d64e6498dd3330efd1cbe00c80cd26361cba9d6c8470f654eae08b93a980ca070c0a6480190e22002407c7ed101d4e9e3f593a5908e1e0a996d32d01994e8e3b080cca63b0d84066931d02d549a606692690a094e86066850b24d349a43af539fa70e0f029ced36503b14e6e9b18756a733044c0a2427386c209ca9cbc08304e54e561c283baa727498c1b39391912a1f7644387dca71f21943d8538d90521fb43ae538b8f66211c3ad5389810e041c1539358a70f21dc3f94735908e1cd2442c70710ea221c44247418da2144429f87409077221c41d52d5a6661eba3edd2d50fb521de43c88768ecf1d9c066482d910e20b219ac6d706694a7618e83348f571eac94e82eea70b08049aad35526011fbe1dd87ef0fb54e0e0f583cea7030c74199c6d706654dfe0de83b4a487490c383537d91260f4a9bdc31f07220d9a449c10526552246449889124c54cf699e83d2a6f3040c39b52fb81a6036497d537780ca07040a55375878a04240f7537384ea4dc6066931b0f594dbe43f87aaa6db054c036536b876e0bd29b4c0cd265e4c029b3c8710f454d963c9936390e21d2a9b0c5ab03b94cc602e80cd266205229afc7bb05e94d7644987daa66b039c1da52ff8f5a4cd4178525b80924a423aac8810ea921b697f82f08d6f1adc383925b10d94d6e3a28716a5d71b44975535980a202c29abc08300be08049a2935584ea4d4e3d0935191021eb2997d32f0f454d3e0f583d2a69b017c9a2532d8ebe21fc3a9479f81e60a4c1784737810e011c058472d8f3e1e9c39687370e8e203499648098ec60332399c0cd0ebe1d8c39687330e8e2024996d32d00e14d2e06684370ec64d264388808a68f1e7c9a2c201047d4d0e0e0815180ca05429a0c19903dd4cfe1ed843aa67b06dc1da533b80da00140a25339812e0bbc99bc755266b22043de533390e21db2998c76d265f21c43b147c38e6e1f0a996c009086d4cae043819925f54ca643f876aa6230174988532790ca1e02983d3070f3d4c960d38144a64721fc3cf532191021df2402c87f10094c7e0b680cd263b1df498dc8810ec14c661e383b0a62f1e3c0ed5315876e1334989c1d9019a4bf697e878e830f02240c3531182264c3e0668763261b1ccc3b68146a617045c0a5476f8ede21943d25309828a01b43b5930790fe1d1a982c7370f4d4c0e3d380cd0e6e1d9a980c20104794bfe06687bb25fb21fc3af52fb809e02c297cc0d5076921a6297813c8e7f1cfc43452f78e8a1c520c5c08903154b4627485a8875f13a42e043ad875e03941d647d98dba104429847438e861f62108d2d10fb5083e10782110d994bd697085b4a5e708ec1a652f18dde1bfe36c835b0dfd1bf636c854f0df91d0629188310df21d0443d52ef80f2120a976c1cf0b6d4bae3a29262a5d3029426552e782c60642931c6e30e2d1cee39d888524c51f2644387c8a5cb075450152e381d2169a3a2c8910e8a220e4418706a5c34b2442652df8db21bfa96ec20b006d1fbe3a287eea5b7213c3a087f707794b663758716a5af07541de52d58e8a1fbc1de482f8fde1f4e44987d28e7b20bc39e888991121c1a3e5c7cb077a1cf43f952d391224b4644987c6a59f0cd4944c70725121f2a966c3bd25971fc4964c73b110a1c1a963c6d10df14b160aa834e90df21bc35b478b8f164b0e43c882ea5831bbc39147778e821dda41cc89310714afe36c86fca57b07ac2e452bb8e7a1f5c1a752b990f21f2a180c315060203aa95bc6bb0e154ad616b8288a567197420e84c2a5631b0435d854d0df94abe329849f09854ab6375838706994aae00f803308494aa6104820706f54a9e2749276a54b0e841bb52a38676046c09b526b89a21a7493545a387ce168a6a3c6df06aa0cfa69ecd3d1a8e18643128d449a8f351c30d8d429a7b350469f861f1a794a869508f7308b63d92950c47108be3d8a94fc2f10f3e4a7643f87baa537034c06b85a0a53313a40e185a0a52f21fc3f1529581ae039c0f8529380d21112948c063021201ea947c009000a00042688459086a051c405928d90ca1dba945c325067d038e06e80e3006d4a2643c88888417082410586cca50f01a42718444a50b1bbc2cf5283867a04da940c10924ff06d40f7527d8d461aac169927b89da03aa93cc11d0a3949de0dc85a0a4d70024000845b086a49ac28347038de21c0a2dcc5850b7149d6084806308fe01ea41fc87f107d07e608b813883e707e406981f28e0b154438252738db21c12938c6d90dde1c02937c10d062d49b6282926b900a49a643f881ea4cf0b4c34945a3811a138c254459f8b46039c2cf42378e0e0eec44288870fe1089e11b8227006d490e444873d0f96221439d88752485499637385450df1498e3688706a4c31af4385525f8ace4976383883924b7224c441420d841a0a2292cc29524af1c1c3db886b11154956330870a8adb161c2b684db0e25494e304923ea4a31c54927c873249b224c448524b824e0612924cd8b0a6e354a923c6d10dce1be2922c5150a2e00da921c6f90d620cca920c31f07020d9291fc20d05aa092a91ec2e90529) (ReplayFast.packedGroup 6 0x15848ac827b04061ada3b6c18d00b6020c15e8105261a1ebc438876d2676456c3b88146a6771eb4440876126a54c36041808704f609dc0ff828b26b2435a8acd30d0f5d30de07c805b06c2020c15e877f0f0221c4432874b0f6209ec13b80070516224c9b690928fc7044c0d480f900b60d8404182bd0fc605c40b5818d0b0e456c61b8153212604143b84c37835203e402d8361057a4e643b5887f0e8e016c041933b108e1ecc9f7827a8ee3055c12191588b0f4cc40a485870ee21fac1cd47e380b6020c3bf878110e221943b687b1273209dc0a9828b1126424a335c241010e017c16387e3283e0d14800901b1dc2405c04081a901f20d84100827b0f5e1eb43d988711102211c3ce87a30ec21e443de87e50f0608fc06685f5099a30dc2af9385207e4e9c80583b9276a0e5c17786950cd61c34145828d2082403c349805101aa039405885a5031a4d829d3c10503724e9c1db9340a74f03e416382ef274b0a2c4495385a80e40ea61bc08102e205bc0888005031a013c09b8331067a403c146821c8fc70b1c02f87e31dea419c8309001010608040d693b9260241243d188710f5e224c14582748fc70b1c02f8081186e06a4043916f202e3cbc73e93b9213604140cc804f112649540594243837216fc0f842418fc60904121912f22563c7c82c90131f620af4041836100b603e40d4803b051e09dc3d787ad0f6621c444088470e961d843de875b019a4f6404b818d031e424c9a9915b270a0edc0f985bf22b2455c0ab847300dd4e1615e82f309ea455a9a9c05b057a1be6a03915684870d14a14900084831f8c37c87e3048202040d48243225e44ac78f90131f620af41b0805b02260a3c13b87e78fce1eba3d3c5bf03e5090e0d4808100be0b1c3d38f3522de406c7e483610402044c077803b04f61ebc3d6887111021cc43d187610032090c066843387aa10cc2fa84cd265f46ac61dc06908991e9e163805f01021e9c61bc36104022fc613d87af10e21e8c9804bd9837216a23d3c2c7035202042af90171e5e4ee407c909b2612055c8c587a717b246325eec4d323112f6607c82c72312134c9ee47a7837216fc3d385a08fcf21c43b681488fc7450c8cf907522fe3d3c8178fdd00be0aec040820101f2069c01d828f04ea1ebc3d6887111021d2c3b087bd00e21dee06682f109ee4812120d42d04821be682c90671f26418402f82c700fe0a3c9c24241a85a4e9404081a9285606a404082c7048245bc80d83610402044c278c17107334e3c13d4241858e017c0d4808109e20edc3bd80f9284e2fc47de93b9261200ec84d815723161be43d38b710e1a0e643f387e310e221fc3a587a30f7601c4120862105e92dc62df8b0d8372169a3d3c05f099a13a4276932f230e17f48c7470fa52a169a37cc3791cf646342bd8bdd06aa0d6c5b88c39253a1f443fd887d0e1e30ec39286e10df11c3e38786f88ef706a40408f2f1dc20d849e18113274e05c2278c2c70352020458684f10ef603e4a138bf102264ee4984909b02ae06e48c585bf03e607dc0c680d702da169c3be870d11021f941cc477b9e5e0d841bc8bd889e30b1c02f81a901020ee45f881130f4e3cbc7de909b01f24c2401d8157231616fc0f9818d02da46243bf877d0ef621c4440887f0e961d843a98071019a13c404c47a7858e017c0d4808106c21e9a5f8c2c700be020480b8f8106c24c04147935304ed2c36a10942517e250bc61b82e9161a195432586c10e4950be33c8726a85b50b482c8345200150b604081a9285250ae897912b20263ec415e836102260a3c0b88277271f4e3c3c054298352020402f82c7068a406c77090171f0203e41b0820100760a3c13d87af0f5a21c4440874b0ec21ef403880cd05e213dc81d53a5a0da470ca0f93a5226d1fae42387eaa84f0b1c02f81a92786509c98053a5858e017c0d4808122ee408c1b081130f4f4c040b893a50f4d509e3d188710fcd50962bf94238d861c92a10c57b17e230ec1c2837917b9507e89b941d868a408a40bc7ed102d506e43f877aa83301fc07982930082025aa0bc87111021e743d187bd043e08fca0ac61905e11cd600c87350f4d504e019842a829706d40a55411836a03aaa07c03508554d2e22d934aa6e34dc413d540d89d2185aa05cc35186e1864619540980be08faa03c10109a603323b2c765019950162578d3ca75f017c9d7540384be0f32558d32d01352aa65548387156150060fe823ca7ff0bfc07553fd81d20ed29fdc2d107694fe634d8506a7ef0d1498053f5900a1d1a9f9d321100d4fc60c681eea7df001c036532fa65e03329f6c2c126014fae40388139102204a9f4c08b059a03aa186c30d01d54f9e08681f0a7cb0f240f753e380ce0b3c07553e188d214129eec1a901024f729efc34526114f76089834526614f6e13d801302d54f6601d809aa7af4d8c3d7473381f2135c39953d3899e016c1ed93d2a7ab016c9e9c45d086d4f4640f85068ed31da406653cf819a1d7c43f874700e14f3602d8153028d4f2e1c081d8a74316c49d053c9a6c6208a399c46300b61cca9e3c28d05dd2cbe3af80cc960f2c6c5978391160d4c0e981823ea78b1e9c423877102914a0e02a9282a777016c9dd53c386c20e52222c3df08894f060a993bf81ee4ef602d8072a77700f403653b982a603dc15d9308a76f)) (q (ReplayFast.packedGroup 6 0x4d1602882ab0ca602d299fc69b09aa141a99dce6f0ee14ce63a39329028d4cae1a693258fa61f1a985c2ab0e154c0e3ce87aea603207444552b5889e112a3d2c23d0f4a4a340a4526b8b7e2f748c64771809e1dc23f2c27b26a21f92284c1010a11161e0d88586965f06ac98847ab85721eaa558c07f2671223e03f8ab0911b017c9814733810a1cca396c0610e590e66161839884e7020c139488781f64f82440c4d3276521fe15e93b490f3136499f4871820249aa437c1a1279921ae0d093b890cf13449ea486580fe4f62430c2c126ad1c1636c870480e3016c038406d80b601b2037c05b00dd179636985e482d702040b5423d80be08f204dc07f013509e6041827884eb020c13a416d810205b20b8c08102e110de0308436812f01fc04b4493810a124a21ac061086910ee030843a8873018421c416f810205ba0a4c05d0291051e02e8146828b01740a24491810a124204cc07f0131027603f809c866f1b5c19b45278daa149a292c6d50a49148e36a852284f7020c13d4495810a1252290c6d50a4109de041827690bf21e443747d790f21f5a40cc88710311e2644387888e6321c4398485b90e2216a3cec8710f39214643f8b2e8e5721fc395481190fe21823fdc87f10211fe63fd87f88fc31fec3f047d18ff61f423dcc7fb0f711e363fd878c8ef31fec3bc484f90a2213a418c85110612076428881c903721ac40d485590d621523f6c7ed10bd21263f68848906f1fb441b48298fda20a2401c7ed1005211e423886690bb211c42e484590ca21123cac8650f291ffe44087fe8f3722043cd4707911e1c1a445c88d0e0d1ce6445870680331ce400c47318e620062395c72b00311eb607b805b0f594a8e1b081a905860e5294ec05f27d94a2e089805d26494a1e36b929ca4eb06dc9ba46fd8de21bf2929c08b25691c0e36c8702a497015495144a9811a12a205cc087017102d604380b48bdb1b6c2f6523f80ce494a125c06704950a260458288841b022c106444780d2111a03dc06300f502ce04380b28163021c05840b7810e02da0a6c065029917ae36d85ea8be71b6c2f945ef8db617ba2f8c6db0be114c636e8530867f1b7c19f47018db21c028cfc089249506160448184830702240c1418981120622224c0690891112e034844aa2b31bc495f4c378dbe4a2a5f8c3e7250d1f9e02692748fc7019c91f477183321dc23ded15d09aa455a3d5c7ab04e91ede32e870a8f6705640ed47ada73a01b23d1c5dd006d053e032814e85c31a34170478185321f343bec86b0f6d01ce039877b80ca045c0a74771820a021c05992550161052e032814a8e6f011c08180870e6e02cc33082ae8edb017c3d794170f591dae1478fd28ec709747d24761857a03f41dc82ee8ebf1a74864474b84ea1eb43d98881108e1ef43ad82ef012e0edc9f846f9851e0a347d24399810606a41b0839902d519ae2d8915a889b020c3ca879110ca22043d8877d27b5090603281b5261501ce03982412286467c8bf9075010211322b0d10704ba470a226d1c3089a0404902444d84020aec12e9107051a09d43d68881240a1ef434e82f084830904833912f22de406c222c08103520d84089805f058e08041a287e704f5090615e8241088a113415e8083040215848008f8106c209ec3d787ad10e222043ce87a30f7a408c14780f30402017c12e900f00824d141788619043d15861a282010106017c15e85611f260a3c9aa4561868a0804041805f057a0d845f84445857a44ac82c90131f62020c0d4836100ba044c079828f04ee1eb43d98881108e1d843de878302d606340c7909302120bbc1db81ef03721be48ad4241857a0904222844da0c2405c0d48345089a45da278c66109851136089805f278a017c12e940121c5111615e844520020d14100808300be4c043d188710f5e09d4146905304ba41b2222c2010106017c15e836104f61ebc3d6887111021e8c3de844502024fdc81d444580be0af4980941f068a111412e900b201e0ee49e344458332040c39b828b05e21a7481d43418352017c1a2939884834164120810122ad09068098113035244ac1b08083057a09040c6816b0f0221943d8827b03fe435c12e91368483040c15e8737261a0a2c066c7ad11021ef4178869d22ad01ce12083412286467c83a917f1e9e40bc02f82bb0102470c10081a700e6054c0ab90b7240e04142b040738226069c07c820101020aec02f807309e2033485b407381f2017c0cc90b7047e01cc23a9204847f044c0d3874710fe1dac9e640cd819a09d43d787ad10e222043a587610f7a1dec03940cd82a603e410082bb00be021c145828d220e014405880b901a2035c19e9205047e21c43b180cd09a247ec335805f088a11343a385f510fe4d1a335c035006608e4959813e888b01b4039803f089e11148f9423f82a6017c3a587a300e608fc227845d0bea112c8fd4509a80e134c2d8875f10fe1e3c40f81df05d214222b0c1992656090c145920904ea1eb44408761280e4812278d3a522b209d21a3c08109e10d06120866b225e44ac78f905920260af4041836100b603e40d481130fc60d1c1a08c3702e205ac2af876d2126054c1dc856122b61dc43d688810f221f940ef83970b561c342cf477181f2016c04182bd04f6001c8ab806d0e961a7443887bf2769158608980831cda) (q (ReplayFast.packedGroup 6 0x9d4145828d016a3c3c255870b05563d6434e84670a0d447e7b5911b899a134c26884d51ede3d847b887bb838a01a49e34737a686013c0cf807b04ba1cdc88f844f010e03f4100805f0572020c3dd911b0ece21449d6881f04ea0a2c14680b522324ee491947bb81fa0ae43d087a926464d4441487bb04ea0a2c14680b5223212ac34e850d03aa0bd288dd22d00c603f415c934d24621344a03900f222a055423e911aa80f0804146940725fd48b626984dd207648840aa847d2459501e34e9230a23f063412e807b01fa501c2278087033e080402f911f2849501e10082b9000a044c807828d280d509607e82b901061d9c42893ad0f1e207c13a81d905160a3417480b5223248ce2558506a23f018c10082b9099a48cc13a828d2232134c26a911d284a447a919c06301fa067c10082b90f5e1ec49b393270f2a4d340b681db0abe160c919847d2462134427c9115289b0a3497f5231a4620714917531b8b06051c98d816ca87b067c3d89351264e1e549d1816d03b613342af85830b563dbc91ac1c50b4148ce91a81c5245e16cc91952358b56133407582df287a13542d99234a87b16849175425838a4f1a9b5c71f1edd3fce3e1936b28853fc6a1e83aa9d5b4d0c77047aba5120cca3d3c64b0ba2177c11c475f8b6629fa3a5c5f91ee1199e1ef8c3a8b1b0334100808300e60dfc3af80f90cce5094333875f019a01cc2c680d501f2080415c874b0f4e477c7e9828f007609d497f87af275a4d8c3ad807109fa21923d3c1b701f2080415c808306fe0f149a194430ea61d1c3d3828f007621943d592ff00e213f41de8ead25951e9e0db820100be3fbc7c081a70226055c7f89399010609ec3d89351264e4e8c0b584d3031a1e9c7f9474b81f2080415c944d0e95513e036803b1fa551360db80f905720f14a21874700da4ef401d9356a88708049b7944184f64e661af83aa8b1b199c3af80cd0b1a01ca3a5cfd3051e00ec9cc458d836e03e410082b90e9651047e981b70402017c04183c5268607dc7c085ab034e055c7f885bf1fde3fcc26987670eca4eb4422827b06be163438683aca88308040db874b01f24d0c7c081a702264d5c9f0d33927794d5e23a8feea17f03e410082b910c209d497f87af0c424f0a3a5c0f90572020c147803b0e95199e3af80f9019a01cc9ab90ab0cce035406990c92686402c08981a70402017c15c8083217e0a2c1469089067a4acc0c693e104f60d7c1da83ab076e510c3b387c30d3a0bd29f0c7b126a24c9c9d1816b09a613541af90cb219a1c7c1da50bf8402017c15c808304ea1eac97f9351076e1a6c9d194410765199e9ab8073019a1d7c9a1900b034e199c0e290cb2192391407c820100be0ae404184d30ece20249d6936304ea0a34844870b055642fc01f846900e1199e9a1900b009e391404380f9289a0634333828b27c1199e08981a70402017c15c808310c209d43d592ff0f624d441db9327274605ac333835f01c20eaaa26c04f1c8a03e410082b90162511c145908904ea00f43b6544b88ea4ef29c7c16b271e09eaa24c35f02d5511e19e930b25655116864944389aa510626990cd0e3e432a9abd35700e5082e1058238a8674d8c038542187be111a99fc0f908e64cfa9abd357284150b6155870aa8433a543b853a581f20ae4146939ca6af04140db83c52681390e385876b8dbe1b641ae475f819a0804041807306fe1d7c3b58e431f320a3c07993568ed750cc100808306fe1dac7668dfb28411d7e06693a51e0a1d7c08090c88ebf42ac100825d21120a343af92fea74b03349d28101285a3daaa1ec2df0e4150b60808073285a50f2a1fc5fb23ad50f6080943d051a4462a1ec105036e018c080808710c248c62fd85f924424fbc91853a5a74a37f43b854398b5607daa03c76d04e94e9603980cd287209749d29406a8771344446543984c650de0cc9274a86b0f5c21b543381e604047f7543181d20eaaa16c25d23bd50ae74a870aa853194c35554259c863e64a10c28f26ad505e0d393ed8226051a3b5c1b727da09743b5940784024f169e292fea7db042410093ed076e07bc0c6940184021be497f82b927ef4ee49ba869d1fdd4fbe16f84eb01d54fb604193590f560a3c7d253e1a7ae02d29eec41109854bfe15c92ff04e9199e266866701d60b7c86653db903e14129ecc71f0b4d4f5e329870aa7ab1c7c16f83b2a79b4adc2f5528ba53a1dbc94553c785be03aa9e2c69d23bd4ee634e9118a67720e42c18566819b4cec8498073019a4ee478f53c3a6c64ef29dcd3432026054c07e823f277a11d48ab53b587be10a2959c04f028204dc05c8031256608e29d9c153022601b43a3932910dd4e9e96487d4a73b07fc01e939984ea4f5c03640cda6760332558c28f0572020c55880070f554e1632a82b0a6eb01040ff936d812e4e2c13a40cd819a424a9b0c18d26f14d66041828d03fe1eaa066c0fd226e0ae412e90d7051a07fc0668274a67701cc99d913706fe3ec49ac90d701e60a3c0db82b9078a4d0c12e90131e3e069c01d936101aa455c1d5835f08ea09dc9eb8070a6c300ec02e80f3051e0ae404181ef031a025c3ab87530eb64d8c42887c300e20bc427b9156a6b303cc14781c91cda020c0ff9357a59a1eaa9aac7f907794d4e1f283e30d990aae02882ab098202d29a3c1ab10a1) (ReplayFast.packedGroup 6 0x10bc1ea8447235539ee99981469cb700ec077936c8df345bc1608fc904ba49d487a818d05224dd407a91ae896b0aac03980cd0576461407e84b520c23e4c100828f04ea1ebc9b1934320021be477a803b02a601b237cc0fd20c2080415d8f93051e09d412e905300821db225ac4b50df23ef472d81532686405a72dc03b031e39ec0cf80fd0f5a01b43a3941b0e0e1f849a19017022621ac920816a97bb0c741b246f98576080437c803b23191be69a180fd1f02054c11f9357277912d607e84b51f7a3cbc0c7825d0df2010487147638966026237cc2bb04ba438c0fe829317b912d60cf808101fa0aec02f82010df24d643b184b51d591d8e9ac80390402067c04080fd03920aec02f81550ec63b347b6828f031e4dd402182751e1e3d649a8833d0a5e4e8c09e802b021e447a3b1c201033e020407e82bb00be12d63b1828f031e010c13a9351274603f41478201057609d49d6875b013a4dd497f84f5096a206c39c825d1cb54d6610082bb231a3b3415d8201231a1d8e3b180fd04324d640e69400a773035406983aa8df30aec37c8ead01fa4d0c7c0828f031e4dd412e900e8df3080415d805f0df2044c04080fd1d9a0a3c0c7943d04e91be610080fd0576097437c92ff2772063c9fb53b99fde4ee47d2518d81fa063c147936ca30b033415d82ab00e646148308f932092080414780f304ea1ebc9d693630eb6463477a803b00e2219497f84fd20fd463612e927520a606349ba5185819a0aec02f82ab00e616347de909b01e606dc8c28f2f282a50dc8c5c081034e055c8c58fbd007646248c688510e8e4f6623a8070a4d710a432e84c6a31b06dc266926b09aa134c8c793d9231950568c28f2f036e03cca0a943782a2405aa0ac03b00da4cbe3a39329282d461607982bb04ba49d4871818d03fa0a4c0208bdd812e1d5c3ad879d26ce1f0c10f94152811033682c80cd22550aae0399185055644bc833916f1e6a4cbc850933917ba46baa12c3330f921fc41dd53b7810210ce08982c10402017c036874726462144395843326994ce60a9933897bb03dc0cf8bdd26734d0c80d51b58b66076a5eec11301022f7401f91a5236a0b0402f932310a24d3426684d10bea199c8d54bdd8582080402f806d0e8e4c8c428872b269a133426883d517b94cbe742877097bb17d499742aba30a01cc155912b1cfa3cbc02f82bb01f21dc484d8bdd23114ace99c93ba97bb4d0c80b9061034e020404392b3099a2f7426a84d301aa034c8c7918d0e3e0ed41bd86cb274b15f42d452b382a621448dac7472895461e0db815097bb2f742688069230d1eee089886e85571eec08291b5230a01cc9db82ab1dea41fc9a1900102a64f1227bd35d11050aae3dd8105276e46d403984f7055540f6a2187469fe70f7c94944f7833e03b4100805f009e4d0c959815902a638ac81d903d09ee403c9d2828b280e40d401f80ed01a6035415c84750d3a3fcc0385407867a14bc09e803104724fbe2f4870aa74b080434e92fea5674f149a1934505164e9402780ed1d5e446481d833d2566029411f806d277a00fc227870b243217a411c8035084d4f1607680d301aa0ae423a869d277a3fce3a38ff30e9d4ede2c69048a68b067c07e820100be0ae4041827510c24edc3d793510bea4d8c9d193bd099a10c4227844b24411eee8c28073278a1eec7198ef5268640040a981a1274a414ca23818d26891eee9e291b500e60aac02787ba89ef0ae4041828d007a09d497f87af26a24d8c9d184f700e14ede15c808304ea4bfc3d7935126c64e8c27b93bca17f002421a47bba686067c07e820100be0ae40418087217e054c81d84750d3a4bfc14580b509564f1c26684d109aa134c81c90410f7640fa85fd343033e03f49d290bf051602c40c693452232403c23a823f27794d1607e833d268a4ef49db84751d5e50b490c534581fa1d343ca81d9076e0d749a293d18db21c2a9e2c58d1c661dc4824529f857617e434c929f281146d60669058a30b01cc8c2912f235e021c0318103236a419c040916f0582080402f804700f6113ca1b90a1033e03fc9e2828b016a12ac446885126d6207c0e285050b6246ca8dac4d3236a07148d953c58582080402f827510c24d449b593a3038a134c8d951b5899a135407582df23694dae2fc85fb236a4fbc8d5518580e64dac895918523114c5e4289316a30b040483080810576017c023810300c6021c03d825d089e438c34e9185051602d425588932136067c9e38bdd97ba4f140e2918ca78f21449e853c5899a135407582df231d46160fe82bb05e21efc3ce9367281217ec8c3847b230a01142f1821ea6d74dac82c907f0402040412e905327731a74a26536b80d60aaa39bc2010e6d48ce16f86928e6f011c03d80630e6e0a2c13180b1016a021c9199345098548ce2038411082648b409e9231806208e2916c129044600da39bc0fd27890aae2c680cd00e60aac06a80d302063dac9a18ee10226013c07e819f0402017c15c8083245a1d9c42893ad0f861e3c13a827b05160a341af87371e1e0eac19e83b725660bd40c6869b03ba3dc42d8936aa45b4d0c7708113033e080415c84d309aa3dbc7b8871f0e6f0ed41af837b271e0c94196818d026d0aae03980cd0b1a1cdc07e819f1ed637f402780870402017c15c808322361d9c42893ad103e)))) (q (q (ReplayFast.packedGroup 6 0x6349ba933b836e0f1c16882c1261b080494cc1a702264e649c7444d836e0b4493a90230582080402f81a71fa6018c041808726f203ac14584cd26e509de0fa82c10402020c02f807304ee042c083810d1dea3d3c7828ecd26d63dac1b0818f089a4e3c13d930d03b600149a88753274613cc04c427780e609dc2b0c5611de937ee1e4906c8ac3097c836427783ea0b04100808300be01cc13b856126d61e7494c8dfb1e9e3c141b08399089a09ec08a81db0f624d4499393a311064cec0b7529985821be412d825f21fd49fe12d900e8f3b0b04100818d031e3c1485b804906c209ec3d793330f3a0d04805811704b604dc844833100820a4410e4561a4fe15847a793af04823b822b0c2c10df21584160820106c20e6413d81110f5e4d9c0a5866aa4ff0b047b8c201031a3dc47a7836104f61ebc3d893330fd20d043de927f1dc13dc6a0882c104020d8413d87af0f624d9c3f4866b0f7a4a02335c25f0b07507c94e427783ea0b04100808300be01cc13b866b26d64f147a78ecd1e0a0d849d78087089a09ec77081db0f624d4403285ab264e4e8c0b784cd0abe160c7b781c3253203ac7b082d309be3dc29e2c1f500e650441008399275e04440a7937584be408a335c27703ea0b0410080730cd63d3c7668361275e09ec77087b1036a1fa40cc87bd03dd19ae13b81f5040219ac7ee8399275e04440a58f808cd719ac0cc93748cd70664335427780e607d413b93c527ee37f4766918d23654fde9fb941584be3f4a9fbd36b031a0b04100808300be4de4145827526a24e8c9fb941184be470a9fbc063010e13340758201058206349bc828b04ea1ebc9b393f6a80f0b0412f90ff239e178c02291a4a7ef4fdc0e1825f23c6500626991dea7ef4a7412f941ca78b09dc0c681f505820804041805f26ea3d3c76683610352021c13d87af26a24ccc9d18341099a3b849dbc06528214dd60fa82c10402020c02f807300c64dd47ee8361035209ec3d7935126664e8c1a084cd1f0206d4075837911494dd6160820126f20a2c13a87af26660c0c940825f23860d0481147bb8352069c817427783ea01cc16982771d9a46cc154864884ef0b4c160820100be1eec13b8fee8f7706343dd536b8352067c85b5297a6660d028d9c18d1feb013c058466b80e619ac736c0e503dd1eee17b93788cd70be41e48fd326f23d0213bc0831fba3fd41b081a909aa4dc20fac07320b244ac1558f1f0cd63ec40fa82772366424c3dd819f01de00ec736806d0e8e1d243a6941b0eaa1e5404b81db04de05ac0b78883022a20e48ab85b10acd46ce039905905563c7c3358fb103ea09dc16880ef007604341e381b70f76032c03687490ea21d54414809705160c5c34a915708ea50e428547bb80e644ac155866b1f6207d482c87bb1e3d45362e685e4a1af00ec03647bb84ee03bc37c90d704b244da13bc18d031e424c086930283eb0aac78f866b1f6203bc895905922864db482c912b05563c7c3358fb101de00ec039806d031e424c086818d228606a41b082c301de016c04087470ea24dbc94b8851105209dc14580950f761ef418b869522ae11d4269850d22b616ac0dc81f48f7b0edc1e492a30482507a3ddc2d30f7919ae0398107010e0aac78f9059225639bc8d9909301ee4dac9b6914305a219ac01e803f21ae50b48a6466b81ee067c02d808100da1d1c3a6936326521e540ed866b0f76404a8aec1c5075519ae03281c101d6133440482c522ba1cc43359156a6db4c343a3806d000a001c1cc530d86c20b0ca0d936f261a004c13d536b820e063402780b1055239bc3855359878e0b440838051054e02d49abc317268b196438551b3833246ca99cc25921ad4c361b081a902d546ce039810720b244ac15591b322864c0e1e3927b836e07ba8d9cf1f2712435c01e810705860d8498687af26c601b48d8c0fb22ad0aae1559136a35f0e7c07551ab838a1cc28d2c1ff04ea4c0c10f5195a6f24636154870aa30b04e40a0811b067d44be2eb864aa23f16cc28250f587ae10d2850c67b01d50aae12f8073855601cc8ca50678eaa1e42039c2ab00e645da80dd35308513f2601d818f0f593db6a048017086d10ce27684329cb713a461d473185be49ea2c6c4e9089513d62e8864a885f175c30940cd8c9e192a039c2ab20da033410082bb00e60a3c13a93ad0eb603cc041805f055616340cf818f0ece02748ef84f525fd01ce155807320d908fe9de93c90a0901ce1558fd30b1a03341558073085e3d0411f81530e6108fe11f87308a134d940ed423f847e4f148ef423f809e067c07e80830576017c8ef9345051602d4255823f0a1201b49de91e3007e113c22e91cf23ae0f7c39bc4e9252512d625a8731a686408a25ac201010605548f0847d287e475ca1d91de88671c7c919442f855603342c681030e6d0aae03982ab096a44bc833916f1f92020421790a1033e03c43988f35267200ec9a1843320351cc67e4912f0582419c850818f01e21be412e90f48df30a449ba442fa2de0804833808105823f2474281b7078a1be479a80ef00764d0c80d81a702264edc0ab91b1085e063472d828b052243d402a9407234a0b0423780710e8e4c8ca21934d01b6038406a936a885f06dc10082c100be07cc0f785bf01aa035c8d791b32886134c3a38809111a01c439885f5089e) (q (ReplayFast.packedGroup 6 0xf1c7b84277828603b40fa807304ee1e747e48ecd01e238ac7824fc984be3e967e980f523bd3dc60db93408f3b1e740768e2b1e0a3ac607f8f6a9c5706dc1e39187232a3b823cec79d04be1eb685580ff23bd1e763ce818d26760f1c168825f26ea408a3cec25f26f20aa4a15427784ee07d40a180bd00e61e743bd87ac8f3b097c8e18201017a0d841cc827b02221ebc9b3929d029e5072335c20106c209ec3d79367048219aa13bc1f5028602f407680731ee21e7413b94151d9909de03981f5028638ac7a080bd01da46cc145818d009e02cc9c48f710f3a063413b81170272501c208807a9c5703b48d982a904be37f438547ad84023d3c770836106824b5413d4277840209dc7e99379051609d43d791c3252e408a13bcf4f1dc20d14945414380e6050c13b87ad1c5645da749c6830e4138ae71590609cf70f0c0c6818f2136043493d4e2ba686405c08981a704b24acc87147ad828607d413b906122fe06a416393df09e71dec80b44318d824b7a1c7c47d00f509de0a180731e5e059612f9176828707d403982770286059483682d105820f0c12c905327760e3c3a3819d28850e3e16882c10106017c9dd874710a2510c73d81c5210105961c781ab033e067416882c10402020c02f87ad08623e64865803b00da1d1c991936f269a09ec2fa835f02ca0ed4395871f07aa43342fe8e5b218510c63d68431071e067416882c1078e13ca3d6c431071e067416882c10f5a38ac1e394430e8e4ef423a91191d5e4d62715c107010e06ac0cf80c9033a0b44160939921960194758873109d2433486490c30bfa1174396934c8f5b067c0ce82d105824eec3a39443078e42aa218c38f033a0b4416083c328861d1c9dd87ad27790e3e1c78e2b086139162698850886310c41bf82e31fa642ac7e48e93046d38ae1c7843105a20b041e381b709e7510c3a3944e88630804160843104f60d7c16883c3275e38ac12c8201058210c413a8fa50106017c72287470e9a2144a218795038a4224279900f21ae44727d2c03d05223e049d98f989c8b4eec036803b1f4938ae1e182d1036e0eaa1c7c38f0582017c041903d0e8e2144100936f04ea0a2c13d835f0e9a1e5472290ab05a2021c08384cd1d62013c058818d03b20edc7154eb180ca07040754e45a07a1d1c160820126de09d4145827b06be1d343ca805f0106214408382d107864ebc715c3170756071402792fb016a063432c870b1c8a38ac75890d783b6044c98d503da7764ef43d6847523bd1eb612c847522310e3e16882c1078e06dc81e93bb071e49fc87f438fa77606dc1e38107010e0b449b993bd099a03ac034825908c644520a1c27703ea01cc0a190750f5a4d5c86b838f0e8d435e86b8f92a6af09dc0a1807303ea1eb47c982c1040210c413a829120a6096483647ada0ea1eb40d19049071e1d1c9dd905324ff06649c4438f85820804991936f253a0e3c13d47ada0ea1eb4824906d0582080493f93570e8e1d34991936f0f2a4a749e5827aa6af4eec12c9052a4ff041c160818d2712414c9ce828b1fe91eb683a82c127be0904800414384ee07d40398143020e04343d68fdd216e063c16086f9220e09648e15111807611a4259806f1fd74e6c04c47ada6d60b041008361086209ea279cfa5031e4222226c1b527c9050e13b81f500e649fc0a1824126d5050e03981f504ee49fc16082010106017c0a1843104f60d847ee803b00da1d1c3a4874d10a21d543ca8241216e063c04c81db09e64812218c2c10106017c3d7935126c64d9c9d1806d277a4d34266803f0076113c21885f51fca50847f5414380e607d413b927f2222050c8e1436385a64d5a0a1d1110582113444990b702860b8c02780b1031a1eb41b1938ea613194c3254363858208049dd874726464dbc94e934d04f61bb41b1834f105f20bc1dd47ad8f5a096401e9106a2230b04100808300be0d849b6827b031a1ebc9a8938926c64d9c9d193bb00da4ef49a684cd007e113c21885f52222508488a527f85820804984902f06c24db413d818d0f5e4d8c9dd806d201e00ec93f530985821eec98483452386044c959938f84b2441a93fd3891f01113614582a7273a441a13bc1f500e609dc22685609d5b1a2c3904e7b89a641fa226c44d01a6042c083810d1d9a3c140c78ead033e0b44160820102264e3c1af83ab07863d02226c44d1d5a3d041608e7b1d9a49fc78293c5831e1be412c8f0ea4ff0f0c0db9195a7e24cea73dc3c30226069c16882c10402020c73d938f06be0eac0e28f6f165e134c7b54e7b8226069c160820123660a2c13a8e7b0f5d113622691950582097c93f818f2155465616083c704be4654940818d24ff1be412d90fea32b06dc1e382c127e21be499d927e889b11349a19194a75f070416883c307554c5632793138cf219228cad41504be021c9cc806305a20b04041805f232a4c548059313038a40fc9d787650f2a076c2d891dea75f0714a00903ea62b097c043939900c60b4498a53138582020c02f80eb099a4c4c9b9531585820804041805f02264e3c855835f262a07148f19401165d4c56075931507554c4e1db9312a32b0b0410091b3051609d43d79333031a4e649f68e2b23294e660cf81a72015113622683c705a24dd60db83ab029604841bd537385820804041805f0ece4eb4a20444d889a) (ReplayFast.packedGroup 6 0x39f407781431f79045608a8241202d04560b28f2f20c20aac7de803b0792043402f8e7d034e044c226811522fe0b448c58e7b0592463c38586a1062e0a2c04b875726c601c423a9188822b0b1c08a444d83fa096487142ab8792043444981991ee20a9c226917f21c6405c3dd82c703fa044c08ac3450f4902ee0398115017603dc07d80ef055643221b1c6b90e150aae7f78eaf028502ee05d811500e61eb41b1825f1d6102ee08a8073017638cc0a18f9301ea41fa13dc1b703ed02ee120811500e602ec07f879c817701cc2c1811501da0aac03984b5017603b412f83c91dc23dac08980f51d9a3dc416082011e9e0d841a2827b0f5e4ccc0a4458386c642aa25ac4b5078e06dc0f781991f4912d67a0825b0b06496c0cc866b1f910d8e12f8f04822b02f41b184b5022a41240a9877b2001045625a8363055602f408a80728b0f00f40384561885e1a4a1a3c5df0f4507062af85a0822b0b04100805f01060454168834701a606740e081c50b0e054c81d90230ac240fc1e1876710a24eb440f827505160c5c34a84751101161e04190c90df242ac404936304b2422401e93d8868f04541a3815105a24e642ff8153204615842c345ff85a21be42ff4347a756045416882c104024e641a3874b02a6161c811474b85a217fe855858787864dca1a3c2d1068e054c8118e9507861c7c1d94347899a4e64168900b288a044c85583c3076216a41af874a822b1dec08a41f583ea134c26e922083eb48bc2689222822b0454073936b0582080402f8dfb06c207d413d87af26c64d9c1a381532076134481c934d0b0e17d401f8c3b07be40d22c3c2c1269a01c42fa92b4873700cc08d811d18760e662ff86050d990d1e10082c106c209ec3d793332016044c1a28148822b05449b582c10402017c0418dfb06c207d408a85610226054c1a283470b0e432a08ac201058237ec1b0827b0f624c9c9b5805f03ea16043de839b02a60734714839902de045492f439b84020b041b0827b0f621fa4266900b02260d141a3839b0abe1c342d44dfba16e054c81747bd8582080402f836103ea09ec26687b1264e1fa49518397068a1c3480585a90abe05c40b7857d022206340c785130272013c7c0474b8abe0d1a37cd0c909a6432a25ac2ab00e612d483f82c11bf61d2c83a81b70df11d2e6fd82c10e961be637c906c8e9706e484084d30e9606d4800474b8582017c04181ad068a4da237cc10d03de06340cc82591f261be482944b580e60aac1608201096a06dc3a587bd02a2408a3dec10d078e06dc0f7818d05a24a623a5c1b7078e0b44160810d03de06340cc9343261a3e6225ac10d0f7a1d2c7d8819d036a06e425a91c29f6307bc0c691c304020e640888113029a408a3a5c2c10402017c041874b033a06d40dc84b5240a48242698767275a09d414588931fba09641489106896b0b04100805f06c207d413d87af26ce12d42b0474b821a0b040f7818d03321d2c16082010732044c1208f999f021be412c900e9d2b40ec26a90408f7b0b0410083c90f7a470a737c6dd0e151d2e12c8e6e8ac340ec269903e896b0d1494e4363855602f40398561096a3c1477a8f411ed63a547a782c106c6041c3a5436385823e640cf83630e974f147664363878637f4160820100be020c043911b27461d9c9a8930504ea0a2c05a83630e9650227ccc04f00aa3b347cc8f0e9d2b067c100805f03ea134c7b78e9527563b8274ac20105820d8413d87b10fd2044c1a28399039a4a8a25ac07304be41b403982ab04be096c7d88073017a0aac085825f1d2a012403d82c12156067c25a4e958216012403d825f04b64daca01810b0402017c8e191df1d2a404c0fa847b09aa501c8f2828b06c602d2809d1c323be475c26881f49f630b047e990ab21fe3e660c786f88fcb0b4418b456180e6043415582c10402017c7cc8ef51ed615843f281ef031a066476686f91e1e09647a047e5878e3d3c3dec3610fca1ef27ccc2ab058201cc12d925b1f3238cc82981431f26010414891a510c2178c2fd907908f641f27ccc07304be096c15582c10b0606340cc8fd30df243fa335c2c10cd5160e92d825f04b604347cc858326063f222c1c2c104020d847d8827b076e1ebc94093670b053f261608fdd220e010414891a510c2178c2fd91f308f647ea7d8c241283e509a7ccc25f0092096c8c286dd028515860ce81b703723d3c2b08f6e9cdf3f7437c91068f3b3dac12f91de855702f41558f1f0f3a424c0a9877b2025390e1f583e90d991e761558f1f23621e7489b4e2b81060b0c0fa8769002e203c21a479da2ae0aac78f807320b2016c3ce8fb10792043471581b703de063499c803b0522025c3ab936327b138ae3ce8fb1079204348a1933903520b0c0ff86f903ea063426981ef0372456a3cece6f0285158626981f48683020c161931c83eb020c161836126e1050e8c68892817b050c05e81f51e5e03ec8c44277868a0d043b7823c83eb01cc0b280bd828609dc07d907f028609dc07780f7017a03b40fa80730ac23e643ce8fdd036e0f1c9a191951f011e76100836104f61ebc999834104823e022b0c14304ee03ec07b80ed00e615843ce90c88ac3050c13b80fb01ee07d405e807321920804449828b055209d43d79367253a09042b0941f238515861e48e4284ef01cc13b85608f3b))) (q (ReplayFast.packedGroup 6 0x21c045802d011226dc2d087250d821bcc325824b0ca63de404a8970a01b192c326864f0d253fee2c290729f831b4429b9303123127867de808d0116275c2eb864d0cc61a144f083910e293ef61c680db01b20c4432783cb26260ed27dbc6770d493ece963939910e90e361c68f0911b13eb632c94269ef70cd4793c7d110fa4b1a784c3031c63021c045938491df152c29847b190aa1f32399c62513451cbe18d8334871b0e3449b448f810e0224a0f438d86b626cc9e28087011602241aa848f1f0a0f241e28e3109b60e3439744db8da24f94477438d86aa3e141e483c51c62036c046808700fa022c0168f0909b60e3439982931ef60d147d64733a02a0d14893438d8496095c1c644db810e022c8b482931f6d0e362fa81a9071a0e443d88fbd1ef63ecc761805d0e6603e47dd86091f821a6426d47b18bea0a4c02090151e4e45bc02e80ef0df245b430491750f62136c3a3862b00e1136e26d8f9d8ce63e2e42387669e130d547c283c9078a38c41db80db011a021c045802d1f164374869900d1f3a438c86c81a9071a092c12b805d01e617d4784873321c2182487586990f624d7a7c7c6d10e0d3e2e046808b051600740168f8e9c630a2c0468087003a022c0168e3106c23f147c78fa09c630a2c046801d011600b47c58e311f1f045411c4f878056007409b472f9f123fec82e905f068a0a4c82a824f2099123e015801d06aa04da246c48d091e1cba7bccf791f0e0d147c74fc585220a347e250efa5124e027c5c08701120a441468f8a9f433e8414790eea84f023404384c6a843023404485930af5507e0f5819aa83b1b4429b9017911622244189016915b1b444568913130e50564429264a1a74374806834521a5504629c94078a22148a4aec08d01122572a01c5110a72500629193f5866a413e3e888329f0b021c044819a9c63021c04580891f0a4134147904e92bb144c2be436b811602241b58e3109ed24b6043808b27e9243e4ae892d070a243a4aec381072225729fbc9c10722247237cc4d70df14c4e046808b26254fd618182b0a7e308a415952bba576225a92ed25d0ad14fb636f870aa7cb0c7496753df807601bc9cd8864a7b3244c29b891ea79716041c892eaa78b00ac06c814ca7771b5429b9302a767144485b53af8e7a14829cec6790d4d24e62c28938a7331b5c964538f84260854366537581060ae43b3449589ae0f6c21d93eb09294dce02f81fd0e554dc6027936d820e0a7c05a536b8dd21c529b4c10d26b306dc07544bd897a1c2a9abc10d268306e4075533ba3a611a48f3533989d6112a14ec2cd053a4c761038288a637012c03d4d218c5218946904d1b8c3e188c30d8d1a91232244439530fa4fa03ac044837aa61b1b44981c885248d4bfe1748236a007400c92352d58dd24d6a2c1c58308690d4e326865309510d2e1a586b106a54ad61469396a56700ec2578098a53b0a3c94e52a380aa04f294ec09727164e5a94cc60904954a5e993875901314a2e0d3811302d5479602091e4a5034f24283527fa736025a93ec08b05ae03aa93dc5a324bf194c323522f824a062a911c05d261d488602c8036a41307fc1489396a40b0c2433080a7056147ee15c81ff051a09d28f9c4df0bee10da8f2c4af0526026c8ebd33705e146ce34d82f4a36306ec8d2c11f0299433627190cca32b06f41b882d70755463e1b8925285530aa48c6c1070169462e95c87f2a3130e44923924f0e2d461e9268712a2ff16dc44cc84f113145de29192c3112d456e18183d2a2af0d6c939514384520cfa895c6e30e81050608c81828277050400f813aa23b1b1c2f5511b8a261f6288cc2d7076544562898530a20f193c38550d789da1a4a866c3e7088d432e36a90b78e7a148a855c73d0a4d10b636b87388847108c011842ca1370c6c3e883328be31b242f85093903612da844d3010971420639d8875205d41fe192837aa0fb01fc0418ffea0f30c4435250778a7e4b1a83ac10d0b8206e493e506d86360e1c1a7506785020dea830c5d10c89416635f870aa0a707ac1e6504986fe0dda820c49f0aed40fe0bd8578a07b175401b5039906221ec9635033907a4b0c291502f8dc64b1a811c31107a5405e43b85230d5e4b1a809c1d50b79403e2ea85d3006d0c36289857685f70bec186500ba0021712801d387077940060f481e301d53ffe17482969fdf08c419f4fdd86fe0ef23c3d35d0f0d3f2e35d86469f930a043234fb18f1a1c1a7d2c6d711060c749ae836a9f330a041ba4f718cf21a8a782c30b0d4d3ac6042807f1c513a563688e7d8dc239ee44292c69c670c0c1e54e2989fe12da6fdc71d06ed1fae43b92c68f7b0b5c1b8937e8f77017c4069349260a202400794088f63021426d88508f5f021c08280ea8f5b0f7c23c92928f4b014c05947a38f4a069c3d147a58f4a3ffc0d790768f4b06b40d481b120051e8e0d581a920651e763aa88068e9703ec07780f91f951be61ed84630cd710dc9fa80708bff175c3224395857a0ee43b387eb0729160e9fa806e89eb011c05944f38112165c2c980eb004e061225ac661099111362b8919e8557025c83381da82cb04941928182828704640d981950305045632884f4817b060c0c381270aed02ee14681ff25fd01ce03980bd017644ac0b28f2f022a426c0a984f2822b45dc0b28f2f022a) (q (ReplayFast.packedGroup 6 0x42a6a1590a900d2018ca1992f5a5ea3d5aa19c0630a114bd62338f628a13116c97a406d82a61424036542b88de50aaa16c293013550ae23190a900d2504623a9214a153504422790a8a84f19941c3936aa84b11bc23b9216a83f3a9c2348ea0a823507c2319410a83f01a403192a0a82b08044465413858248229a6c2c1269950460349312a803196c38553f79eca11547ae53e587563d3246bc9ab129a0ba446b53cb8d0a1c8a854c52f215214bc9e553d9804e006c36f86dd02793b3e7b584b11d9d3c9e7939286a79700a400d84290cba10929ddc87526bf1f24397531388ea11dc912531190164d249468809001a051a97ac4551eb54a762e785eca153009c00d93ed027918563e483368c2318543608610a08f0684823501fa03e054c854526b893e19128c3c661015e132a8bac1fd1f7140de3799036a2df1b8c73d516987b612428aac1a7262144be43a87c90665449e3e592868cd7005c003866aa1ff153c09e50ef807e01bc20087ff0e911e763ce8098a1d701a40318486a1c70c6ca1250dd8ffe0ffa76dcf4502aa3b6a86cc1532161419682f91550bee459282fc5fb0bf248aa82ed187109541561c392d920a30eec826c7f9113540de03480670cfe185280ac3a1079d3ff682792868be3197c11a85f1067d3f9603480671fb7173c3094fc18e9a202c22e8435001201ba7dcc2bb11191cb639694089f6b0f5c22984349f2307f416494089f1b14147c5d43310453e0e023810300f53dfe27584469ef3175c32649e181ce035c0fb49c98d0e27162eb860c93830f84254499986c20a3c4e0816b000a004c4cc49c18f064c9c9d6875904e6001c04b499d8ac605c24ccc2b9253905260d3811302911d9e02e81af0ecd26561f786cc932715cc2d1498780ae109c21589858a5e121a4c1c197028125fe7c5866e92fb1b9c6164979943e186c50e49758dde4afa4b7c67f126f1bcc39046b18d5e1ac4a00491d836e49f2489c19b009e02d247cc49f099122762e785ea8b97198405782b08817102c20d803689b7007ca09448d870e0ef21b5c08d011644ba138c6d721dd059e039808701160c0c11482ac8127105c2424073926e024c0b3807284df0234043802f003a49ac2624167871a123c0b487010a9a059a0b4c0dd01b6023404586c10de21bbc80641678056007409c40738126123c48c8073071a23a44648973011a021c045808912fe025408a81670b9626f20b3c9d112fe036c06c8087005e00744ae9421132610ac1da89e307f60e447ed409380e60dac1c684db12e625fc4ae89bd11d22274046808700fa0074045802d011204544e888f9119204cc4838239043641447cf90ff21b6059c0b48093012209bc138848c91f325fc0438089012a172e0b18f8c89b701cc1b58919063e264c36a84db11f2023404586530c96172c2eb86b70dda276247cc08d0112143c288857d1379230e1498fb489b70e34039836b1396136c4ee88b18622140632786aa89b725fc4c9808d005e007404584ff022a274421583fb23a10dae1c6836b09b614044ce898311621b5404380891f820582458c5391161140606e80d9010e022c044895d033623642d08fd920e645f41b0828f23920f1c8cd44db91860dac1c684db01ba036404489990b4214021b5c38d06d60e3496f86ef118b26644ce8585136d22b604680890af5207640e8f83095a3dfa40ec4af096240da3c6c6ef25bd1cce37892de8a03058c83944db871a0dae1b592de897713fc97a436b81ba036404680890d861bbc2d3857e82c34b842db40739232236426d93c5071a1ccc0b0831f0da2021c044807302c61c1c1b58f8d1ffa1f84147829106ce41948288345049a415a039c07312ba26620b0c08d0116058408a88c482c31b44441924d0dce189430d89e080e7236426d838d0e66230c368808d011601cc08a89c50e0e1f4448988f90dbe05849eb897482c3261c046808b022a2714043802f003a12ac04a88ac80e7236426d838d0e66230c0468087011201cc4b9896f012a3e340b18985284215ec9e5899480e7236426d838d0e66230c046808b022a25cc039864f02c225f4312897882c31b44383878d005e0074046808b022a25cc215838d01b603640438089012a3e340b1816128420ed41e681c90325058604a86d1259221d4445881d011a022c08a93c5010e01f404489bb13720fec9238fb91efe12ec7f28f910a7e09bc08984cf0a0205849114073863e1b9c368808d010e022c04486490c96198c36385cb0afa247403980951f1a19e4441816327ee2704926871492e702340438653098d247e327931280e70c7c37386d101b60234043808b005a022408a864b0b96175c1258073123a025435b8f8d0aca26ec31289b8923b25bc35b851112e522b621583fb1fa11cce399848f130e22d429f930d123d228632b870a8e67123c046808b0dba045439991071391136e7bc84db114222b2489c21b2701228636888a1282a227a450c6d102661c1c96487d110ea499494388a0915b136c2d593bb115923063688e7a89b716ac36888c109b64f64489888b1062213c4518087011224747e0c1c9033524762db8581011a02242bd94111239136e09984da9ef324647e089830da21c1c3f0831f12ba3de480a83669ef325747bc901582c626627bcc39106fe25749e288d90b56037406d80d9011a) (ReplayFast.packedGroup 6 0x549e2a685c0aa4b16146be552386324b3e36b92ceaa430734a444c399872332c1c38db8aa3f086ca78551d8b0a3632a4cc0ab2931546e3728d9caa334de4265551788e211ac22f9214aa2b1b241ba549d81ce5272a89c5130a620f84a88c057084d543e2ea82250bd954365f88610a93b035ca4e550b83a61232a84c387046d541e32b86a29e0b196c782550587660dd2a81c21b2a030e1c87154ff8cb21a8aa7ec5111b0553ee1fd93aea9f3016421454f78a224eba292c3fb0a4953d635c86bb0c1953ce36286c90c1953c618d86d70f5553be1d094b2a7eb4fd429354ed90ba2032a11c17f0752508c2bc503d8a6e2f1a210c5f30bda108481e54eb86220f2a3d8c7b1066d53a629d8d02a75f1b549d754e7862250a2a72c21b225f44bc92354e386261aa2a70c21b2859537e1718236a97f4b2444a94bf29294ffe18993fea9bb1bbc39054db84362c2aa6cc551257d014602880b8a9af0b8c35454d58cc65252a69c21b292d26561f68994a9a3086c94454cfa53a184412686a8a137426c38354cd89ce03aaa65c50f0a4553263618578a98f025414c5089812a4222a62c051016552f618d94bca9870e1c96654c185c60abaa44c387291152fe33186a2a97b086419954bb8a3606042bc54b98d8a4a92a5bcdd7070e312aa5ac6d70d6239ea9aad355113552cea3a8724a96316141c392ea8f131e243f8512f863644baa57c0ad056152b618586aaa9574a1c19a831b17c152a60e981cd14f5185630a92c6a94f0234922853107c252960958036a7ab4f5456054a381ce0ecaa50c6e31f65527e08c8136a93b07bc2e2549b8702400aa4cc41f0995525e18d8332a73f4e7c96354958dd60e1c38a54938066008c09e549182e6066a17dc2fb0d4d393e7278bdc842308445ee53698de6185a1f7c3ef26d1523e9698714a91b104c44e548b8d6a148aa44c7cb0e5d4da61f085ea9f630e849b4473d8b9e52020c9cfb10325149639e8524a90f1ba43328712a90b092c13354838aaa49caa40c6f10c19467e29c919e8c2b185443a547fa4f21b32a3ec3070d514cee99d8f44a8f70c2415a547981ca07da448c891258d51de1c28c7aa8db0c0c15a546b80b2132a85bc6d7216d4eee9dd924697631b4436a8bb0a6d719949b55453836603aaa23c4210995511633186a4a85b1b54944d289066d509611685f2a7ab073c51d539183a606429b4c6410e4d4c0636d870aa5331bbc3925265823204fa916c1d319c546ce29a85371a15467e29a8a469d730c1c3554e4fa7221c52725ce4b0b5a16cc7274e4b9c9616c475c4f8d81f63e324ccc2bd133146263759188a2231b447d842ab81e20aaa7e2c22f24590d060d483409f8303ec7e04fa19f8a3e82849c10123651ece07b87b289e706fc2794277858e09da1cdc4eb07352ac60798ab08e63021c398507d8caa511a830c0412859142623185089f27118ca12499d83562672690c61b1a411d8e07a87629f130b449b44eb181ea4442139c2c304e5220607f888090ff03f443f487980c221e24e1c4cf28a526260df939692d7041ca22496185ba4a6246ec38725b1236e0e293d490cb03bc43248d58da24992469c32506e9233e3289060889b06fc226420d85aa083214cd257053112de32784b70ca2273c479865511ce086c03f808328da239a396c5fd0e59206e0bd857a8b6b13b416c80ea8ad713a43d644b989fe16d225bc8f30dae4c0432888f3131215ac469808500fe3ac425c84b711ba13f440d88cf03d625842e448cf91e6262409d881b810a01fc46984b907e63ac446e86550102020c4b585c90a6206e44498513233e3e4c31d8f888ad71954467858111a61b5c040808500fe51ac83e89c30e72220c40d88391d6212e42b588dd07e60fec46d88d512d64452467c6d70caa194492b88ce931326244794953885a1df483e48cf80fe020c467946f12a5264631d837a9313234c36b808500fe51dc328873921261b5c39c88dd0b8225ac46984fd010a01fc40d84b912c325844c483fb134126264c48625132151de4698eb1103610b2a3ac6c506e951be10d82989387195432888de92d7152c2a686511342189c312896a91bb01fc04186550ca22374a3789c2a8e7152c2e0547183d617124bbc17b28ad259e96f92bf0c1e183427487ad049e17ba4b0c5510a9a259c1fd896091a719444694297a4ae0a5a469c8d30ca625da469d4710caa234aa38c08300fe51be10d946d853251ae3dc86d70e0d234e32988d2a8d31bc437f546787421c8aa32c6c90c25518e2e886510bd90d4e1a98646a8c30c941bb472d8cd61cb2a2fc6250c3e3222a2ec10d0b8d516e31386210c56373a989c107054e0c5a950c5cf0c19348e95084632625346e30c86270c4a348a68ccd1d1a363462398c06302061cc2a2cc1fd058e08f227ac10309e9515e2898578a8ab06fc0a045db8bb600daa29c3d9095a1242a28c37b0769467e0ca919ea89f011423385e30801513632985dd093a1912a25c2050495511e14082aea88b0a7ca21c0530161510623284b3008603d426883d71f6a201c9a487ff10460ffc29c85048d6f0c6c35b543f8a221482a1cd43910f550f6389924f258d4b8697085bca87719dc30853978ae606129bad397275a4dd2a1cc84f0b7950de42787f6a86706bc0a3542b85d20f02a08c46f282101b60d080f700d9))))) (q (q (q (ReplayFast.packedGroup 6 0x5a5e0bc9695893e15f2340c2ff0d021aa2b49c2ff0cfa1aa2abac0d901b60eccaba5691820602d22e9c5d3081e17aa4ccc0f313315a3e29985c8ad1b15642e4568b81b2169ab44c5a90b855a1e30386ccad0b0e1411b4a0f870a283ab41c0d528f15a060cd8119254559be02b813cacd759ac673548f806e05dcab25167833604a48b351bb870a523c9c0517b851a0eea8b9c6770c8d459e0448036a2470834a8650db8112022c1bd48c3a2ce230c86d50f9a2f646641478fd6a1cf062c0cd4fcd811a59ba7dfc1c506ed3ea67d491731f9a0a4487c4fa99f520a341498fbe9f533ea414790e69fef448c7fb829323752c161c3838516092de61c08b78acff1b44965567d82f22e9ab3dc5a70af559e616682d30c8d59de1668288aceb01642f55673a9ee36e23b1c0430ec559c60de818aacdf0f8401b566d81d20a220fac4d903e90fb61f684a8aa3b54746c147cb8f960ccab2ac71725b25952b04c0d32c112ec636b8bb0acd7326c1c08c58acd30e141de56678936130ab32d1c723da1c448f75325ac02360a836d497264a41b2b28c1750af1300e5fe8c030a6e302a113c129044d5906b289640acc70e14635556187be595aaadd5612ab5048e09186ccacc3116c23a8f3eacbf192c33e8288acbb17b42e985d52cb704a401b5657864e0ca401b52518dc64942a1ec6e328795906634839117f53596b208cc08a6b14d4b2b8d64acb302bc2634dcb870a0e1c5ed45359a5235e429a8dcaacaf14ec29b8d16acab1ba46285653870a31c2adcd1c723320ee48574a35870228d2ac9d5b914d5467e8cf959298bb1bd43664bed98ba0e445f65651870e0e145f34ccb99961614668564f8236047436656138dc6584ab26c31d06362f7ab25c38526d55926051819a974f146c2bc4b6b96d60e445bd4b9d974e13ec5ce56478db659128d7c39d235d591632a870aac87028c18482b0ac8332c429f8a38ac7f13a4243453d9aaa29cc29e8d0aac7314ecb1c563d80565862b1dcb3b0a7e27f2b1cc54714bd58de3658530a4bb580492e56358c3618945e7563383921722b0dc6d3110a586ab18c17b0af958be0f18195223158b606a80d3076558ae0f185c4ac5317042e485972001589e1ef8448ac4b09a498d8262ac4718746ec502386aa408ab10d5ef067d587e1c383ba8fd71b4c44487eb2c3b1b8c6d0561ba58e1b9c3128c2cac070fecb01409f813e01d40875619803a04f2a81c2e92a05585e5b1821b17a958565b38ce725fe377ab09c6eb185d58461ab83ccac1f0e1c9aa9494ac1b1bc4a6c560baaaa2e5ab04c0d70b51581e1c387458e8a4daab02c38725fd580e1fc8cf299d70fec1fc8ceaac0314446aa554d874e55341ba55ff8a8a29b2afec6d122de365aafdc6d302c1176e2ec85daa7bb19649ee55f982f60ddaafbc54513f957d635a856891231b8c44855f38da645baa68c6d329a155ee18d957aabe31b9c61255ef844608bc01b55ed8882184aaf5d51f16c957a61d982df05b6184242fc31b0dd6217aaf3c6e718514c0e3689303185157969c68504a6eb0ae49ba55e38cfe1a8aaf0c6d31cf5577e29f8a6aabbb571c5a655db83aa4b32aecc6eb1b1d575e1fd83f919e1575636992feaba7153c4ba517fa2fe1c5aae8c0552461573e01895a2ab9b0754a6155cb8a72222496792c3291557261ac8700a87f0ba4a1f55c7a5921fc4a15505da0ba16daae2c5851b01570e3758c28ab8323749699496ab7f1b4c9ad557b843655eaadec6d3259156ee7c18264ab73161453455b7aaaa30027eed2c902c21fc47ee55b58ef2214aad9d2d72b63462c19a55afa58213b494c55ad89ca1682ad5c0350a393f762c08fdd253156a61ac878cab4f1aac12d8482ab4b390c61d55a383365686027813cab27564c67a5595ab2a340aacfd5710af9567636192deab3708dc1748d9ea4a3494496347f58e7e1fd24b3c5cf12cd56663798722ab2f08c42f755958a7a29aaac9c54314bd564601080310279563e1ad9022ab1b1b1496f511986f644641bb5547806a551aac5c2190f55562606b85a6ab0f184c1288484ab0b14fca5a55838b021c92a1fc1d5078140e63739039287d56060108035084955fe0268264aafb08cc2f9557b8f020ccaabcc6e70dca3072a23c65d0156511a6b2cd650a8233faabbc31b0dce0d3224bc497098555d604480252ac9551e018851d2a8d53a6aa98374a36753a48d995611aa953a66a694e91b19546e371951aaae742a44b14b9589fe140c5ca557189ca169aab7cb970a86282aab6c503172d55ae5df8585176555a61e68259079d559e0318069090555961bb83790116554aab1c08901160de2ab0c5450a82291aaafc0cf01b255760fb8f84aab729ac2a38d02aab3556490685b3217955662d785ad2171555e85d920b0b62483aaaac31b259d554e195832d006d55463738beea97352e4aa5554f87420f32aa6c2d90e45552e1d08724aa931b8c7bd55478db60cac2ea86ccaa8b1d1438955438d8614a495f5051a0a21c52aa0c657260154fe309860f2a7b13ac949548d8cba5232a9dd495070e4142a9cc65d083a22723dbc6db0f6d53be2e785eea5974b2c1e04fb19f6253baa9bc2e90436438aa9ac195030954ce32e85eaaa6316149ad552f90fa491aa96c1d30b6d54aea4b90e30f8e0b8c9269445292954a60e991110321) (q (ReplayFast.packedGroup 6 0x51a41ac84b50bea0224779808b1e5a036c06c801d005a3c743098201269a1b243d0935110d23c3411c828b06f609cc9f2486981163cb410080891de6021c76580db01b20a44a09827306be4f9225ac08b1e5a021c129824f1e660ab4786828d11b109de06d80d9019e00bc015801d005a26a44d997a5096a25c44d1861d06b60d640a6824b1dbe3c742fc8f6904ee21a478181f71f5a5cfc2134869805600740aa88691ec909de0458f2d04020b0406c802b029a3b7c0448ef3011a3d8406788a904ee229cb9f8f4d03ee22d446d8f031ece075c26c8b2e92e3268c30c89ac896b021c765808d1ec200740168f57096225c44d185e31e1a0d6425a8238ae7f00bc00e8fad090e5cfc24157198af65c644de57a582d24b7a210c65d08415e8e01a8033065d5e8632d93d0ae0715f4b818576853f0a7c168837b037a03aabcfc03703025592bcec08b011a0452bcdc229055d5e662739232af2f042498d579589321912bc9c6bf0e12022c04390db056201caab6d56d17755e4638486aaaf1f186c546578dac6a2f2430f8bcaaf1703ec07c8e86a7c74f8c307578983fa5e1e15d9408af0b12fc215578381ea5b64257879c90df03ec437577d895e3e32bbdc04d27695dbe36d86dd276941d629986db2ef614fcbbe90752ede5e06542977f8c3e2a1abbec53f0a6e5dcc30d8a7aaef71b6c36e8d510c36353a506ca0d04362a22bb9c5370a7e29f2bb7d76f0c4a186cbb957799ad65dde6ba86191ae15dd630c8a88aee714fc5464c73870231cabb7c6db0dba5dbcbb8c61f0c4a359abb7c6db0dba5db66b4861b1add41d63849074aed75a8c35150758d5641d42e457698a7e29b2bb3c6bd01ba4fdc2d05593ab2629d2bb2c6eb07224bdabb1c6550bae191abb0c64f1ee15d7e1aa94eaaebb06e40d994b8aeb7175cbacc6850c8d53061c09241077609b4a60575788fa4a4abaad64f006d5d4634285d72ea15d4e1718262aea31bcc307574f87420f2aba6c57d28aa15daba5c6850c195d26116865f0bd9259e4b394dcae8f107429856a389da5a8aba2c68529b95d0e24f881aae830d741314fbf837e3efab9fc42b0a96109a76ac1a7033e3b52b9ec5b103b95cee02d80f905721d92b48c37b06720cb409e4aeb8c4a2baa023c0472d2140e629b9038ae73015c298573787220c7c1b256b38cbe5acab9ac65505020de41ba86c9024a262432551738bae45cab99c65d0be52e9e08c8ba6ae6319dc2ff572fa38217ec8984017857617ec00b572d99c231941c88bf68e5b137c396572b81de01c23f7d24107021fba826d6a10e491236826848cae53153495f5477997e51dc6d048e993a223a410d8906ae4f0cf41e9572583ba1f063ca87c09db73b6c0ac8153204d5c8e0188136ae430b7ca28571f822605b29c7d38f05115c76272857313815c6e0de837101795c667b385631ec15c5e2af971589ca2702036c03b00d95c4e2af8184ae234bac53a52fd857a4bf2b87c35724e55c361ed84d7086d5c2e01d806eae132304b83c6e717fd5c0600f9700ae0b0c7c1b35703837e060ab80c033084d5bfe01a8033065e4d4ab7ed135068a4702b7dc04d00f611fc2e456f990061d724f6cae313da075456156f7821206d40fb51b581fe46d2aabd5592aad5bd6024813c9f2304240fb4ae982a2053c069801f00f522366dd8d670a6e373a3ddc4e307ce30ea3d4c5f91f221ea43f6862c802f1eec21b8011002e22324f4cae903aa074c4f44ae99472073c55e49f393e6334c52181cf159127ce4f98ae9039a2a0a4f9c1d503a627ca88fc459223d5b5632896d4ade7017402f8350ade3164c2bc56ef8a7e2302a07c059281e08e2b76c4cf0a0d5bae1ac82312dd3563419f56e7864a1b3259ec4e5095127ee59e8a010a6e27ea59ec5450a7e2cf2b1dd63b16995b9632993d0adc704240f856e1a48a14c25eec26d17b95b7e253857686170c2c1e756dd80b23f327eec9750a663f72836c6eb20d94aee37592bb25b14fe608093f8a63306dc98c53cf80b64f3ab6dc10105e2141c41487c49f6b13447da42d581160b5407556d989ae0f6c21a42158512085432256d78b5e06943d956d58ba2191ab69c219213523c6478955512295b4689d8345238d560e1bf9582ad9f03bc37c56cd8432099ab65c5d71f915b269af8894ad8f1b14361817b1bf640fa86cd02921b23d1ab62c5451ef54d9607b81d926ca01bab61c06700c60c4413456c1863e0e041a656bf8dba14ac36654599f920a04a8a4fc98caa3f2239ac1fd0e6a51627e0c4d11f811dc63848770a1270afc84941f58b0207d28b9c64f22e55af605784b4a84b197ca124731838a1cc2830c0f320c123e632988f88d6f1b5c35b4e2b835238aa3b6c2bb0ed90e560d18394965f0204597531180ba4c424b3c6f112cd21be234803f00dd160e0a98fc108ba4a344378015000a160a025c04b25b942ae36a90aaad770c1c114826a85f30c2417c80eaad73015c9558138ad6f176494956b58dde1c8416f9298ad6708b494e56b1809201eab57c6f30d221c8ab56c2490c1d5aae2f5950f08155aa602b8424ad4f16642e256a583da5a823c5c5110a461e2c97356a385a64d5ab50c3a5074603aab4fc5930b8956c6ad89668ad3b161496c547b814651eab4dc647041a185ab4cc087011a13229fbc089011a15f27c9cf9327ed) (ReplayFast.packedGroup 6 0x1f404587830c3622ac8b9898c9157059c4548fad00fa1b4446488b31156144429248c98da214fc80b48bd8d5e2302454c1670292036406781ef026601f4bce87830c4a22ec4dd898f12fa1d023c1c6d1116e26e43c1898a90bf01f44aa862512b11eae4be88c08f0714fc9d9456580fa24f4312894482cf0364067816703de022404681f10afa1b2c86d9421091b036c06c83b50121059e0b381eb284222b42c081c9136e24644a88361891a23720b3c0d900562574067836103ed01f601588a900fa059c4de895d0aca0d860a49618804b25740128087005e00ac00e802d06c115964ae80d9004a033c043802f0056007401681f706c304e48b3813c84f30094043802f003a00b48b3416780fa22a406c80cf117a2324aae8f0900fa22f446481670abe22a44e580dd01b202247c282792ac60f141d089e30b4a3fea13cc07d0406241c36b8947063a1eac03e82032f3a23a2101c8d900e5059e03e88bd119222a4101827902ce557a13cc07d117a23247c2807d117a036406788a903ee080c2af89cb01ba021c00e802d2f3a238c4f185a50b0a0d84718827911d208e47d54361928e036c00e808b005a4c6418188e9047243a41b0910c84f35e741db801d011600b471888e9047243a455890fa840723242af89cb01ba0364012808d010e00bc00e808b01120d7c46c890721b65594aaf8f850dae24a418c837f07420f1c1e289e30b4a161496c92bb2336478c7ec917d112e4a2c147856510be1e0c10193ad04f122f62af807d117a22a44e580dd01b2033c015801d011206340e781f111c6278c2d285852096058c4a388d9026d238e03e979d123e27444ee861913b21a1440548c581ba036404680892cf501f603e80dd005e30ec03e80dd005e4a4c42288c491b70fec85548c58056007487f9158915301f406e802f13664a4cb068c3a914f19541b548798daa4bfa0a4c8d902cd01f603e8149136521161ac8732901702340458f788ceb429c0a9901c80fb01f44d98f871f0a19d44058169257d210618e95b0901700bc00e80d9019e07dc2a6855104de10944b287e988c6504233ac0db01b2022c04486ff01221b1437794508b1f074c965407daf3a01f21cbc6d7046d0e3612b861281230e3446d407d80fa02444d942c587420c0c039420181b6036403983aa82d71b14a32414986b25e92048c16925be4afc067802b003a0d6403d854f2de901f60a4820100fa0e5c06d802d0496037406c808b01123c4c77480910d26203436494511e32256c1be8361125e24341c3894a8123036c016824b011a3c7c26b80871d820224774808b1e26018406c8f250bee192432686550ca61b24471897b28a205ac04a809106823c6203ec0db005a092c046808b0e1a01f41cb8f131e3e3c9426b83db0bee0b1433a89cd10c64c549a489d70c4e10da03ec07d072f17ec4d4407d80fa26a20b5c0891dd20364015811302d501f601580d901b600b4125807d02d7053476b407d81b600b4125870d0b1e3c8c38f808b1e2602247748f1906c20b0c0d38113011a3c7c26b80871d821c3403080d9019e01f4420844f2db2201c405934926421fa4404816b072e03c40c683b703de3bf2420c9650c3a268a2c7c0891dd2069c0468f1f07b6135c017801d0ac6163c42188412692204c21a8491089e115425584271e35203606e80db011a022c8064149829212d406c95e928d226ca3d1c18f03b512562978428829312d42fa8201011a021c03e808b011220349e289ad092a1e8c0a48ebd1db23b9c77082c309ba0f6c771806101ea4d2a24ac9ad01ba0364454895d092a21e42d3808b011a3cbc0438ec3005e0074b068429108a3caa43cc8a912ba0234043802f003a02241b08ebf1dea25c4b0684291de22116262850912bd125645480dd01b2169c4ae808d005e007404580892c1a10a42be86cb0a120df449841498e6626b42fa80870056022c04481491da63bec7988361058612544039351264248249458f11031a4a0a24ac08d1ede0f6c26b843a829306b437885f5011a00bc00e808b011213740a48ef51e5e0d841618495087610e41eb844f1eb210a44ae972911891256046808b1e5e021c76684dd00c201f4403934926a2202490480f31e1e096479a41498bea021c0448879100e4c840a484951d7e0d84089899c829321e44058845251a13740d6808b01123bac08985630292229c1c8858e892b17d443c934909ba06b4030807d01120b0c24a880901ea3bda4d6c5f5011a02247a78eef135a12547aa49ad811a3d3c0438ec70de200bc00e89712c1a5ca421485091e9613144afc4b112bd25c606e968a892b158c24a480d92e212d44f185f5101a08024add5631f792036494838d12b60e1c1ae808d1e9e0f6c26b808b1e52021c76383310876201c406879b260a4d3478c824f04a63c2c7d0804103fe08724b8c4b513c624a44b888db12b525c61c38f3a91b7558c7198072871b022c044837907192366045808920fd229e04580891dd63cc4434c87927e6267225ac6f304ef175cba5420184ee080445384b50de6271438f8868896b229c25a93f71153037406c85a8896b036c06c808b01121b0c36589c5096a1c7ca2844b581123bcc0458f2d1e9a0df425a48a781123bcc046971890d30224779808b1e5a0094017801d1e9a559425ac361128d080637892df0de2))) (q (ReplayFast.packedGroup 6 0x5dac355519fa33e56546a650f18a5e43c224ac05709294c6608681f6a62b5e8c721531184765d4a983c287042d4aae02b852f255604f2982d08d2022054c78b52e785b6092a3c3c163039a0e0497387872e094b4e2a69272a2cf459c39252cb8742459caa545f38ca217ca95dc6d725924baca5087f10b5e0ef294bc4d10a0d4a2e02183ff2df20262944ceff0d8e5a52941c545205d16ee2c085baa4d71b5c94452238dae572a180c301079d03361a380cca443181c300832f841e0cba508ca1110fd34b6aeb8cfb07ee34b2904c30f07a5478e0cd871f038a0b7c27685a902f60ed22c1c4d10b05466e0d081daa2e31a84385516b8de6165c3478720a2cf0f341e596a30e4543fe9318367912a1f7441d95f506cd43ee0349560a1eb3d6c2578f58a06b207481a50f180ae524c214479d81ea00ec3ce93d2a1d3023c14788c2a1bf390c94950db804200c409c50d385b64572736c0d51cd9108601880352b02108421450c9825e04a42ed501b80ae406a850c33d2545421609d907fadea3c8e08c819a97d73c8c149828f210a434c1dc8bea8877137421d505d821224727f8cff10e4932a61c083911951412e027819aa067196c73750238232061280fd0c909623e6a80bc1050167013c059500f9c861122806cdcb17dd3fee2c2905c9f7b55b45da4f8b8c9e195418b4d199a32516c7c586290c4637327c5d45b1f16374a7d5c5952ca13e86329926a9f171784a2d96229f0b00d414482d928993de602180f1031e4a5c0b64a0f8cb6283a7b7d00f0bdd3db632a828105653da633c87229ecf5aaca87900f081655f27b0d49725a652527a7c6772d953cd632d94ac9e6719f48504f31839a4b32797c10704d13cb60198023026d2d4e5b18b5309fe2ce278fcf1f0a7e15146a64f2b811a019c16e94cc9e535dcc6a84f25811a13949a04f239e460a3c14890f1096643da791cf23052645ac25991709e47437c25990e49e3f363429c8d549e3b1a5c34c91b89e3716146c54a6194c229ca78cc1bf2b59298676d95df14c13b6e29b8a5e9c13278c2348f64832738240c94b0580fe0ae4147886c85830b0458249bb9db626ea789c31b2b16518a788d02f070e21f492887f90cc6535c1dd4f0fa07e58c47df95709e1b07142d34f0b8caa0a043254f0991f2103401b85df050e3bfe24f93089ddf06cc08c95349c8b1984b2c4d2189a606c44284a2785be4d624e2c063294924f607e8eee902f24f44e283870722289a1c7c049071d124626980f5095e158c0b68785264e205c3ac84910012026268dc0ff1c89346668c8d211a36349a029c0531f993bf634984e70c953bee32985fe9deb0a8c3854ef3807e11a459249ad807e11a44d64cdb807a336a777c2bf10113bae15d84d108b617ec58c882326924d9c7b64ee989ce0b4c6304ee789a21144a1a4ee38caa0ad2770c2cf04953b7e38f9608847b0d1411e46038c06182c36646018c025a1a647c1a5191d3b6626a82cb10113b5e07b8ed382b201ba765d31108693b1e011807a9d8720a4282498b93161412760c45121e9203e3b9880f08713afe07d93ce9d7b04349db4eab899e0f642494e6b8d3a25c2718d4ed0c61048e0a681210245336e9838070996f035c61d4c8f89a64e8263ac1c50e3e19049d24c6180c6042c0754c2383460af44284be181060b0c4044bdfa6a64882597c03d164b03ec0384b1982021a742854b078bf65022582c08328292ac61468860946b211c4134a258c6a1c2a3b0c76114230ee40d19724941f196448949e393c63d7422e921a93c7114422b8f7293bb151c2a08a6093b714fc2a28d5e93b3196c183979a93af5cb464a838118a527566268cdb0702323a4e8c9d117ea0e4463149d1870e0e145f049cdae5a0e1c1c28be293972c1c5828b1907022c924e2c93d146a290a4ded44b04d524f649e8a24937742bc77f8157200d26e6b20966a936f2fcc1c88c609367407c79e49ad81f63e2c4b849a987ae47ca4d1c4d10b661164285499d8b2e3a4a4c7c0590855263607793de92f7014c36d86dd12f5262e4108813092525ee1f0978492e312b4b76496581f611cc28593c900dd257e1fd8d3292b7256c2fc85fb1d55256e73b85f71cd525669c6850692af014cbb7495588b611d46fc495182fe51824a3d2232622251600a8434927f0dec0de8374927b283c5084931843241f2497c5112066159a494c385070e2f7a493c125030524666118c75070232da482cc7d18620e0466148fd8dd21bac60348e98c9e4f42463c04d00f522a623392248b7322642dc48a18da208da42fc7f92729159627f85bc86fb0234045808906fa1b2c2be407daf3a01f20b3c2e90fdd01f645088a911b2159403e89a30c4a059c46388bb0da2052442f92c9039a1fc41de8381124d059e454816704f122a645088a900fa241431288fc9143059cbce88e911412436043808b27e123a646c807d0da2023404593150c9e45cc32488e90cc61b8c81192f700fa243430d893d070a2552486c93f070a255a483c54b0b9123a603e89db0c362752454c33100560074454813691c730ec24048a99f0a059e454816700fa238c48286252f3a23f2471c8a92f3a022c04492cf06320c741bd856491930ba4b3f48ab8dc64bda454c167114300acb0c87838dba441a0b3c6df115222840b380d9019e05240f781331152) (q (ReplayFast.packedGroup 6 0x3462b88d6a122cd5c2e322864b05b24e3ab7cc7d72d815bb65f888ceaa67104ca9945d58baa08142f656ab895e21928dec6970d3a46f2a29c08928a555aeab58bb4ad175a2c7ea81011f855a2e07980f5232d59ee23d96269f3f0a347cf52298e420ed2858c3df08f6035c94948a988aa22a2765d22908b648da4a3c101216100464a380111d950fb62b784e507d942c607f909e901f203c0a34fd9a1623f640c790728763036446c83b0946b4f8451a867289bf137c21c467389aa0afc34d8672a71b1b4c36a8d6a9e3f133c2578505271a026a530cf1f14c145560409154a07710fca7950358d9a146e28d8519006d3e0662a8ce30702325a40ec81d206a3e04259903aaccf19842654395810a0e52b2cc7230b514f8626a869b0a154d6608683c7062d12e627f869f0cc625d4a6e85330b0212e287fc5c903721702823d0ff26b124c61718930a00b49246cf401789a2005a79bc6970d323cda7fccff9033e069c8024ff9a08e3fe29c2c6550bbe09fc323534782ae4f8298fc7e30c8d43de14093849cd704042338e6a8b6b022c2da50e581024d1a55cc081263d2aae0de836f124d1cb6077872c95532aa45558ab89f4f43947d3828f21ed56fe2c28d0ca9430e841ba524fa48e493ca4a53f780c60124baa50f9809a10aa7e5c64f0d4923162ee84a70c991dc60af88c50ee118e636386390af91dc693a8109036e0dfc031804903e207bc1e3965927ee15f42bc96f1235612942c08f2504860b6c3b8905d1f961c2a3b8d25b021207bc8ab81f10e121954328864f0ee218ec31c90f911de11ec13186112496317287cc0490272593c370966729425a2c87c853f2cf543e68f790f911221a5c5b254a1ab7e52846ab568b8daa5a1e9ad8da2ab7f35e4adf8d6aacf75c44539565f982e286429f8c2eacb3144c28d8138918b04240db806302be5964b2f88c5011a129c07582db2cf6515c2bc967d0d8e1b2c02480372dea3f1410b567b82be018c0849659118a597c04681b701d659ec7c883a30b4d48e691c8699236d37766ee8ddf0c32375ab3dc15f2cb2018c08488c5011a01240db84a703d6164c1d69553223159ae5af8b632cd318645ac5667a3d63f548bc9139232e17e4430c28f10c12316b2f81b70af615f4363864d05be289c38f88c503d60ecab2fc0dd094a15ec2be91ab0d8e1932b2cc0630116417425296590afa1b2c289851b0a32012401b96f5040e351c4f056598b2215eab2ac7232d461c92b26c4072ccd590604182b910114fae8b493eb2db158e61e596a507a5588e35584c7020e510ab0cc2812da94d569aa936aaab7556c5398d0b0a863632a21c4c72886130ab07c0d701ce07bab06c4e7138157d64778517026d577e37485850e2d413e8279406ab07074c0b187db87021f6c9675337a0c24cdc3cf4c6dacc631b296bc6850bfd1e6642687f103aa560c96b472b8e561e6410f5583ab0616da557c585155d0d9627b8364a6f7058c9bd55d7836e3fc209fc033004604faae5c26d22e543fe34485fe955f058c87f4aa995562aa23e0c221045600da177c0fd05de1f040ef4aab955e2b241c88aaaab63113c0384ffd9ffa501aad6c51121952da61c3838516d12de65bc8b84a6f713dc9bd52cf87025c12557c38507022aba35ad0cb0d6a4b3a867c31d259d429685290a30d32433a852c69d0d2e42928e5d1c523261a6c8e5489991322372161c2c7058644a2916ca7f147e074c4f74acd9b8e48b457b4abbac9a0cd24f3c9e71576075456649d58fc6092c16e96d493a30e14448476f93a227521b2d70506ca505c3b7934ca6ef04849bb55958dce1b8c61847a3833e1e8a9dbc5d7276d4a0e0ea92829db7151476d423d858e08f2ac5c4dd0871268e07f89a2858b0b14048558181065cea07cc0f927794fe626a93f8933306a44cc516989ae45a2597c475165d55c635d9570a0bb018c82e4ec189a23b02abec66127d93ba60468ee8aaeb03bcb8554cf81b25d9aa11c03b2e550b5603382d4a42b00bc90a50178332405a9e6c65127994d2e32797308097018c0254e2b80c238aa8aac4dd22a9498e9319654a5bb193cb2f52438dae490a8f2c0f323c90e5607e8394a42b0074aba453da69614f28ebc59d2845195e32b94ce9f3b2fc426349bd937a09a25e2c6d10dae2f1278cc5731e313d8e02a92dc8f4703c43d14e09826e04ec02b911493c703cc8eb8096935311544d4446183621c447ce44539c12278c230845908a63d6a704ce09242a11b42328f62a42b48542398f569c13382490b55718d821b248075387826204ac2ed5283acd24e1c94145bb909e16eaa96c7d70699226644c952caadb0c3cab0c1e707a552be3308373295e554aaaec6e511813a4e2cd8e92aa6b1bc494e824f1fb5543e0ea8fdca9db122433384868e1f06e438754cd83a60d82a56c54511815286368935aa8cb2fc4278545bad020ad2a1ac6652c1d50562a69156a8271b4c7985411ab7a1fc29f9c7e12d82218492053f185ba09a2508c0fd142138267049224a7cb4b9c3f18374a7bf36dc0b18af88ceb19d479d50b3a16640ac0a98f48a7a73ab4075859d20993ab62cd8eaca4af025492b829aa76f1a142ff864d0caa08329d9c6d30daa33da9d2c49f2e9a146c09c8057009e23e29d0cd570a7e29d29acc64b0c8a0b64349534bac72291c29f8cf4a683) (ReplayFast.packedGroup 6 0x2e7c3c19602ada3547c5984951ada22542ba5c6531cdd5cfe17b830501d55cc693789bcae5f05cc17c53eb8d161c8a7e9c56327d53f461e396549d9f5cbc766cecd095e12b47e84ecda39e12cc7e94027804e3b3c25684b31d995cbe7ea91df09624742b92c2b922510806100965aae3719547374427adfe109ab88c2672dc2098ab7ec60904c95b86085807aa7e35e8c86f4d0f85a64fc2675cceb1a1d25461d083552d865d3caa78951061e07c2b6fc1ed0b915b760f680eaada35b0c4a6c59312995b0e1d0946106aa3bbcaa74b9f973e33d2b52c107016d006e00d97308b6b006c2da54538036514ab51c01b2e2140d600d90348a37006c28d52cb80364b2a7b1c01b1ec5595600d96548f83006c3e0538780364e1a9e9c01b27a5459e00d9166a683006c9a054af803652ba9ffc01b27fd3dbe00d8f6e9e4b006c792442180361082805c01b2015176e00d85daa193006c864430180360c02799c01b1e65014e00d805297bf006c5ef56a180365b72513c01b144d0a7e00d829ead37006cbcf504d80364132b2ec01b2dc153a600d94e8a0eb006c83a42f980360be2b2dc01b2d41595e00d96a4ac73006cb514f6780363d9aa47c01b291d58a600d965c9f9b006c7e642278036089a8d7c01b235d529600d94a4ac43006cb2b55ef803657baaa9c01b2aa5559600d9564a94f006ca53440b8036102a48ec01b12394fa600d93e8a6af006c9ab527d803649f2987c01b261d3e2600d8f888f5f006c3d75001803640027e2c01b1f8946ae00d91aa81d7006c0754037803600da922c01b2489582e32d95e2973f580c4748a472c1658845cf853d0d695886ac28b96ac174ebcb01d55d2b52582c5ff53d991b2164c8014d15868e3f2267ecd2719e633f49ec8d14ab57189468455738b264102ab3c01b2c513a4e6938ca725fe2cd218ac01b0cf2193c48f91070d723a4c7b496a1062a1a9aab0c59328e14ebe36f9106a24f073489340bd817a15ea45ec8bd275d55766848d050c4a342aa8ac01b0de645ac82653d989fe486a9e5c6df26894e762eb969aa717194cbac52db8702438a4b6c65312d9480e2cb947085f7006c4ce82faa2f7041c0cd51498036459c1d2971105f25582895c53f149543d601895aa99e312d4ba88cef8b464eda676ccf119de186467650eb80365c441879638a153175c342864ca07f18dc38540cd8de64f2a050c01b2d2a0604820849f0c9e0dc40668649235602842635037850254547854f0980363c2420f88f8a05b59e40838316886710cc1b896948867194c24f8eff0c92175c2194fe5a0825d0c3638fe4a00f13b42d35003803605ec81f812f2e613f9624f8eff2e3615ea67eccfd2c0634727e0c01b0a365b7c01b4ec98b261b1c36085770c7a26aa688c3470d9927461968325026d26fe2a689b4868f006c1a349b58b2617024d7c6852d9526ae2c98720934b006cb10499f8036088caf785dd2069266e78c8644932f0e9c346872293033444328896d8d0a12d45f885fe92c7193c9ce494daa961b0c7d885769267029426348f1a5b616f2139c685126d061e0d9819503dd0386206853080d3405c0cc8137027604743ec406786e2061a032c041052207fc04b938b04e500a600d812f2cb5009e87a8ec88037019400d835b11e2019400d8733134a5b0cb7589ab0c32267a00dc933003601a4014802708564f649eb40638aae121a013c065003601a4013813d06aa019c03180e09267559cab9406980d204cc478472d85921cb2034c069135d22be1eb83fe80d3009c00d8139129a22bc299893300ca0c444d580690c4a267a4a6d725118124ce49988f09293194c9f6493380ca019c031835504d122be4b18547115d024e9468fc080d301a4031809292371b6c328870a922b0864a31490b8226157c0b6406580ca24544d24065921624cc48d8064926714ccaae465f8cbe39ba48dc9af06b223c248ac06511e20d644d7890b0a66245481b891a922b14cc4a689150de63f94499899e922b019c03486110cc6245492789b4926718944d5491b923626d2495c23128c5246e03380690c22198c4a6924f122924468a485fb2405242e87595728d6f0e048bd92408b9b525c1dfc7d11f1d0a8e2e686b681c308c4133406580ca22ba06fc1a503b5019603288f081a35b44813406592da260406f80d100c601941df90d9054625b44dd89110aae5c942c98741132d037e068806300ca0efc151802712da006c09c89bb0a66253407080df12160ecc33a490b86fe24ac89589d1070e242c46b891a92570dfc49586e707021d044a489bf11af0c94afc43bf92da03440328063137624442c085c50aad0a8e48889ae81a324444d780df01a207bc0ca81c912da1b7c4a689150dce1c2c4cd92c7126621f41928c3706ee0dec3fc837f05460efc32788d69267526c499499b8a7e26024b6c0df01a225b409981ee92db55cc488894d00ca018c4dd854b135e01944cd81d5200e018c4dd853300ce4c1448a8345200524464a680e101be0344033806500c61e341d989110e0a266c48a88af03ee07549828675068a401a488c0e101be1e341d98911129925a6b7e902c92231e340348067215224444b6838725be1bc4b978968ae77105c9e6564983ce5922b98c6cb0a365cb6143837aae571b341b9938ea5970e84ab192caae4b1b9c48a57198622)))) (q (q (ReplayFast.packedGroup 6 0x2c124e2c04d138931d62768c74853f021c14f476d83fa1db2874c2e321d11e76257879c884300842104c2381fa308a68dc1a51a351d8607e8760892306ac2484f0992ba3c221bec37d2d3553a6bc28d9aa0eb01f483a511f89a2447a570c1a52e792b06ab194e8844f089cbe549eb958227ac0ea8ae095a72b5c29b8ad2b0470d542e782312b2e608602b9184b03f31c429f8a2ab03b0fc43618612b0370fe41fb8d2aaa0b24fca8257bf8d965efcb78581980ae10aabacc6f32eb1605ec0588ee97b31704b078bd8aeb3176cbac43b181b60ec2c0ac6f3136a164c2ac832511b204d4b8494bb0bb5406e19286df2035604e29985c914c160461f18482b01f0ea41d3930eabaf575c392438d871a120a28bc3550d96145cc06c5151349602e20492f8b01310fc2405239860609aa8ded1bd24713c8e0f58f22b00f324430d8c8aa997532c366469180fa152c9c386f30d225ab4ab35805874e5aba54cd42b1531600e3799034aed7034cbb546918a9601f43489566b003375430d8ddaaffb164cbfe57ff838a4feabfed16b126e1a44805518d8d920c9c194840b2b2d0a9e153918ca1d70d5487557fb8bb65c22bfcccd70c363372b7eca2112fa5bf253cd37b14f15e3ebc78a86afef4c3451050eb8de645ac87557f58dce52b2b7ed4ad18812baeb7e861f15d55fce6a9853f14e1306660c8537182d5bf6578861b15d9447632e911c9757547c5a5440388065bf45d544038a6e2ea200cc0191006100abf8cc490c36313abd3c61b2f4d57f631295fcafdf3664bf6c61b1b2557feaff8d86afd740740ab8f3aafd3307c3128c1aafcf30ecad341c7875a07cc0e357e58c362732bf1d5251b0d234ea3088d302e60a1407557e18dce5f7e3728c46a0b341641ba57dd937629f2434c11310d15f6e2438489087e10aa0bfc17f13ae15ec3658fbe93af05fc2be49cd939a275a341c6830d515f5e30d8a6c8d5f230435786e70dca55e4beb8c12afb3174c46057d7a9f6311a2e9c6e50ba558a603e82312c51306650d853f183135fe6bf85851b1128f6659853f14795f562a28a90a07b313430d8c52975f30fc30d8c3c94c740f45d749db93b6298aa25c31104d609a4a2582db07955f4e0e283ccafa310642049620af9f3f14be557cd8dee2982be5c33f025e5882340c31129d60f4c0db868107690c0606a80d301ae079c1da8300af9310fc241579f83ca5e7a51ac101146911862708460af8f0e7c46957c588821682b7ec537176956eeb7e848293b3196c4ec8229060e1f8cadd82b48ba71b9c615441d883a174aa62d4c5055d3026603861f18115f0e67c861f19f516be441924d11ba0e1c2d792ccaf7f164cbdf57c1ac121712bdfcaab0e495ef620792f5864e4be23f4d61d118114263f4850925e95986b308f4308c64762bddc8c12f7314cc95e57b787e622f2bdac6290c56375269fc3f51a7d5bbe37396eeaf6703541249624af63176c30757af8dca2ee2bd6c0d7062d5eaeb6a81150d1612a2bd4d64f02715cce05384c69fb7173c7ed83df2a7d174e32e97330256174abd3cd6f2b0a2a32bd2c233044a00dabd1c2e924b15e7e2ca85c48ba7174c36d807d0bd61b1c3608f62ae8f14dc6984a7dab2647b24f6c9ed039a074c53e54c5a98a0ac288ec41d223a5d1a24bc4970b4d5da6bb48d4eaf0b354429f8a6eaee70c1c83e4a6394f614dc531576f88125292bb5c1e102ea244a10ac2150c915d36289974caecf59bcb7a8488aeb34914366558981a65622baac64f0cee1a8ab84c6dd0a261b32b6fc41900921222b5bc98709055a7626d8482ac471964b1152f9826a4be2b42c5a7037e15f2b31d02502a63d0ab01c6110c1e13a4b5b534180fa19642e093410b9155fe02c957eabe716a42e25531adbe03aa9cac11903114d766c5854514e14be60968036a31711f42e45189a702462c9ca4c7fae0a1d0463f512ba05e21f43fc92510d320eea83cd2ff169d348615e8d209a3f5b145364cf785d25a1267ac1ed2411303608c8138980b0734a6143678cc608647b041d787225a742c2816306cd02ee1c8969d0b0a22541b090552b821f740eb80bb2481300e1b28d0a959719dc83c4a47836e4be40f845358dce1b44a9843658a6a2ffcb01836518d61b449ae96631a0114d629a8aca86cb580c5ff970918d6291c67a86d10a7e4b2418f83910dce1b443ea834f069a186c1b24a47a25633da27bc4f7259d14d6aae8783148e46cc5238c030a6a57cc68245358dce2e7c68f85352bc1300e5238b9f181a301460195f2948f55743c18a4717fe580c635853d23121604a384d039a0216146814a4797fe31acaae8b9f18b65d54b018c9f1a0a4c340999033172e291c18f8b3104365d62baad75517fd5d6683681550f955d5629e930cae6f02bc0cd57058a7e3c9a9aec883072249349ae92d90b025cdcb82575386c21f6c2c0973782be515ab31c6d126f556aead58d04aa930c7caa442c187220c7c371924f248e526c43a887310fa46240d287dd0fa61fe42709737069a4e5407e82c090bf0ba442f5603973e3432636c6870d1203aa62dcc6d18b62fa2654d5951181316e6368ca918b5272634389c909c617fa636cc6d0702598c6065031a0623d4c0a990baa85f074c0c9c09503253ae632d8eb8933719e43278f69285e1b14360899b06ed2ccea8f8b32973f) (q (ReplayFast.packedGroup 6 0x4d3c168848f03d648e419d82a7033606f41a392df0f1a1ccc36187bd076a28a467a8fc5261e128c1f8523986ae414c9a781eb186e0cfc9e882a9033606f4917956127f548961d7917d026615528f0d17d075e04cc2ac517dae1e45f28dbcd231eed45f636f93d722fa0ebc8db823122fa0ebca3191b6a3b73b8413551b78266108a8bed3cd12920ebc95e83af026614f49d791559ee633f6ad58cfc9ee7613c233846f1ee50ebe1aa83aea2a73bbca3050fb8cee4e72841ceef0b91293e5278a4509fe292279ec51525f12f7ec0e86350c2121a67a684511ea11116b90864c875f0ebc222983f061e04241e94445875e1e0c1d784451e7a015c434833f186e518c0a490fb180614bc691486982920ebc79e822320422f7c1348231043221a422286df0a2e4be42ee83df081a6114bd984b520e60c94300852f0c9a09b46918cf3ab562cd468e8cf3159e1b4ca635073a67a0f2a810c08d07c24be25efc30f049a088c1188f3d088a0ebc36f814925f200cc1ef902120e60c944a886f517bd41ce1188445075e3cf40a4822325f20f7cb308c02a0431b7c3088c6d0a5e348c601903f2f8d3cf64348445075e4f3479e833f186e09ac13381490d960c9c60182fd25f2092c76890289e7b088c79e98451e7a09a411193cd10d211141d797b30292145c97c90212053175c36f83f10c06182c8a98325271e193279ec223279a11141d786df049a0bf41879029011a2fc428b92f90bba128c0758509173e3cf4a868c030c825f1a814c30f05fa088c4348445075e1b7c0a4851725f217741f89029145259dc192895118b940a62ee83f1088603ac298855b03ca5f4c2e24869845248e2222c3af0dbe613496992df0e665bac3c690830e1608bc11186c30d8205a43bd886925f204b412682fd061e45545f8863b0946129c28480eb250a340452697c721b206241e391c9205245f48398445227945561f8844b0b1a4a547e085f11a02436452650278b3e2964ac992368bfb47b481391db23de47842fe907094b3296453f84fd14ad28a65f88a28a10714bc939502bb0b63c5a810cbf10a1255727b2ca930c4e2a227aed38926f93cf660186f52dcd3b465f8850899db4a541e94a5989f6140c52c43af8dbe0d541d78ced067e1b1436480492f513b1612a816a99db0ebc1aa825b2f2e0f4a396c6c307e10ebe36f9107075e0d541358f65075e0d543bd8231045e088c1149155208646dc5cf9083129202e452683cb25ce33b476797990e5a3b447a18f3f1e7a51047624ed19eba3b442598f72949b2934527861914953df67678ce88e5b4774912815720423df4396902aa44b3f5c8ed872d23dd477689d8157202146de7b2822f22aa420c2295155a0361122841c223075e0d5443485589ecb0ebc1aa826b28d2608c11790431eca5572821c429203700cc09c4f65845e51a42ac85d7075e0d5436f845304d2182cbd443af86aa0c0c17e83af21b6608419f8c370be61b24b3b918500463ce47b294849f273afc9e780ef1fa93d96a3485590a7a3e4c6014f3997e254f432643af862208c479c8d191e7215640a4824d04620bf418783551eca0f1c80d81e501d631b43088443075d406e29e855903e24a540d994611806348c94983df26753d9679c831106aa1dec118855913763d947bbd5ab14a13d962ac853d271208c46918bf11eca108c99d4f658bae08c477d9309098a181480d829c9e7309349c4822f04620d5436f94691292108c09c803308921c2c2848ce91d9e18d46838f219e4217e42fd91dc9e4344d42fb913e9427293c5268a530cca284a77cc24901d60f2c25193b726693b962118fcd261121a6a3498448bfb17f44344a29a67219323a5d8571e421d2c5148ef91eca3b4479c8ee51eee03cc15d9154945311748ed474ba36e3dcc8219225210648dc15d874b22a9284e5148a132eca294ac2dd13508ba44e2c2ccefd0c8d615e68091ecb0ab0b6414458538c8e19240468346b0a30d5c1e9584fa43611d47ae584d86ae5ba2c25c0572f51457e02b8428a2a7182499c43afa5260ebc94a4f219e42454c22e915eb093472481483452279611e1ef8d22ab7f00cc0118138a9971b7c19c94ca9a2f035407281f09a074a4c2294d019a063404adf8d16b08b09a4c21d2e70795610607b81de948f0f4c52383ca8be317c423a84671e7960d6c1a8d9eb07f04d403d583d91264824058583ba5ea2692ae2d5c51b1560e636483f0b06f163499c94dcb06b189c6ca4f459e8a474ac19c62115095716ae28da0a66b03a499a53fd838a4ff47865831867e01540fc4f459e8a115c8ed582f81ae112a2f8cf4308de474211ac5f1046a6082adad5b502b9406681590250d364062c16d6090b8d4b46a39848121fe4b42c15c54714d960a657681631b555a6e16e8722a3af5a6c379916b2a9a475c07558038b9e600a06dc0cf01b60c5ac13d69b0d9960961bd893f204528b629b8a2c8937126c2be57fd839a2b12bdfc411230d52a687f81ee99ff2e7c67f53d593d642ba572c58d0b892b1656281d515c927ae4f594a927aa3332bc2c44907d214c2b9ed4212ff90d9637b836484030e841005003915a400a9f0c10127c110860168420a23f03fc88f4ae181fe2b822c1c0f70b055a6e36297be80cf06f4033535985a24d629c6c6d127192fae1bf8bea8e6b017c39a4b0581e6) (ReplayFast.packedGroup 6 0x155c222849b0e1e0f2c361839d2412101c3f4861104a25f6a3f4c60118da01e4134444580c608bc11181490afe04a40de83550fd21112523d59f0af11fa61e593fd1f8111161ab857f02660d543998063045e088c19d814902523f142ab85db037a08a41e5925330125a8483980e52ce21112387c43f26a6561a2bfc1bd0292018c19d8223045e0d5436f8db10272047408c87e9224a1bd490f9035148e0dec321857f0e1e5c9a90fc59f1b621fa4031833b037a08bc09c8119224a29842ab8355243e2984bec512580c6088c1aa98510796291cc22929520ba0dea3f4c063045e36c409c8119037a0cec118835506ae1b7c39985570fd2291ca30912502320dec16b811d0bae5a54b2784db24111fa66d883550e6629842ab859f0fd2487e53e91eca413482403c930f08821202904c2690c1612128a9c481073646f27fdd5c523d91fa66d8806304620d543998a612bfa1fa26d8c14900c6088c1ab851725f210242988db106ae153c37a812d0292018c28b833b045e1b7c6884db1825a0524031822306aa4be41ab84090a2e06f411785db087e0fc45238db100c6088c97c83570812128c97791ae9d8b14cc6544db187a236c43878fc09b63454c1e84d719ad2501c6d54d458e8a35c4ad68db08d5b3514a638af2837b0524031835704b60bf418786ad02523f140de849b029a03ac21e848700c60d5c21e84a30266096c19d823106aa1b7c2ab873325be1b0c787928509de40fc1bd81951d8a3be486c8a6f0c3229b2504c6250c3e2a146b387411b51126e0b99124837b052403186ad1f8a0d5c099824d061e0bf412d823104520d543bd81bd22ae298425089bb141205d49fd80d1144628843128a1c82eb14640ba849b2ed512860f080eb087a121a0dec14900c61ab47e28133061e0bf41aa855725be1b0c0de8ffb25a603ac0a184a10af93fee0f09651038a58420dec35500c61ab4099855725be08c4399877b049a4a140de93fb1d763be4c248c2b0c3230a275dd5c5309230b20dec0630266155c114830f2dca0784b0881bd122522166d894071ae11ab6031830f04b60524111823106aa0d5c35695ef25f2045c08e81191d762214a30837f078e46bc271844109d215fc762920925be1b847fd52098aae2984bee48859d761ab41aa88850e66482461d488580c60a7475d81490d5a57bc08c811d0462088c11792f904b60d5c36f85570736221490f87bb1cb615fa90fd3a52fb522165308557231a12241f98884a31b11042eb8352a24b0e7ca304ebb80c6096c1ab848700c6052435695ef023a088c97c825b04620d5c75d870f0b3e55a49fe84332d393aee031822306aa052435692f90aae57bc08c811d0462045c187825b1d7651841bf83c7235e4494252857ea24b4b7c37087331d8a3fee77c90d914da1b4c30c935b15213be677c8d9d0c3254946cb4d9d9afe367277ccef90c32361a77ccd7f1b893b16ae290d914e13aee1aa80630446052435692f90aae4b7c36083570e6608c412d829d2412499c241925f130d22169c688851d763774855977726793aeea8d92c68d5b018c12d8149067608bc1ab86df006604e428b84090d5a455c2b3c56709091ab61ab8063045e00cc09c84090292145c12d833b0dbe153c340c4830acf10fc1f58c5c80c70d541ab86df186e0cfc0a486c50d920c9c03193f70ace0c44baf826325ce1a0433f903a8acf0d5419f86c5064e0524031835700f230dc2b386ad22ce5a8c1e98ced03323b8c929937c94fb54746d149ffa3ce47b48cc869d2b891ab61aa856704c61ab419f8063064e610c1aa8c3704c61b7c19f86c50d920c9c0a493f706ae01e477c81e107a51ab61aa8567186e291a2b3c355067e1b14193814900c60d5c03c8c3705fa0c0c14486ad06ae159c0998355067e018c36f86c50d920c9c0a493f713fe30dc17e83030512095496f918d0d961dec2ab8a61140219343319267266a0f3406881c914fa050c2be4a7d94c2502c61785d3207a3fec5d74a018f7620ee1f084808acf0d5461b833f064e0bf418182890d8a0524031835700f2159c356d37d2d45159e1aa814906ae018c03b833f230a5f44365853106ae0d5419f86c525be05240318077230a5f4418186df0d920c9c9fb89ff186e0bf41448079231a1b2c299838f07e2122cc2c84a70c6a167cbec8ddd1b3e584ca8e856706fe0f340e48a011d76487c89285e32679159e931935b112a1b4c356883b0ace36b24ffc43f1d89018e1aa826b06ae0d5419f814905fa27fc09997cb00c64892504c59f14f9018e36292df087e018a500d51d0cca373cafd8dc293ff0d5419f86c525be0d541ab89ff0aae608424449ff86aa0bf4912833f064e05241ab92f92fa25f224fbca9514425d9451849e593ea27944fb8a0113fe075c504537d8d921b14345872109ca19328f0d1e11eb534fe69f8d68a5a74b4cc28533d95de36b4646937b18954cee81291c5068a44e2969d3fb2c2148e62848f731a45489619f8267064e092a904d335252a58428f0d84708513dce29796b89eb73dcc23b846b08e23d6a8becaef1b5a32343c58d6a90d345f4434845708d247f28bed1f51e9611748f85155884645521d7c03308510d5e1aa8357075e04bc92d920900f50d5e8f096e506ad0ed60e2962a86af4784b7583af025e04a48f0917d244a1534211835720a6))) (q (ReplayFast.packedGroup 6 0x62409a8063075a1b1436582a701aa034c06b8289029a169443080b905b6564c4f288171fc2460c148910c85b704d405c8c370512018c1d681f305b626ec630870103e6300caad8fa92b722d343148b2685b730dc09a8063075a07cc97c8d490b4a14bc1aa824b0d26112c16d8c611d76472c250c9cd0ede187462d43558172018c61b83ad03e65c448148bf105b609541aa91031a025714250910908b644121aac3ad03e60d54250851713d6189c2f18d0123f1145e84e869d217112863b7862718b50d561d695c523923f6455442dba1b2598468042a780c60cfc61b832725f235241d682a7102e167cac991c8854f60fc19f8c37064e4be46a4806303e61dec2cf89bb21b2156cae288451df105d6225966d145105268ed971080c705d41aa814900c633d415390532406596a153c17506aa05240318cf521d6254434182310a2e57bc111857f0e361b8408e81192de21284ad482db0e3a17140e485c10a662804153917d141318646cd4a0194125fba471d4fd21950b6e16d85970d161c9a38dd1672d460e8c1d2859711c51a0e28b817506aa052403190eb0dbe351c36286c9064e459c9fb83a32449145e0a48063006a00cc011857f0271128618894eb0d06596a031c14902ea0d5cad4835500c6088c114851702665f3cab6855709424b2c8b396a324a62bea28bc063045e08c40a4817506ae56a41aa86df0a2e155c09c80330e3612243f4d3d708551c6e03c825b19da596c1e5451780c608a40ba8355045e145cc1e89510462088c36f83570292441cad492f908125d2c37987e90e36494c6af87bb09464bbcb2d47e99a7a0f2c12d848307ce3b3a28bc17500c608bc36f835506ae0524ad487e90a2e155cbd491670746175c4de830f2d46121c34584e90e41145e11181490dbe4be428b85dd06761b32250c4a12d8e5b0a250d56d09421c6c9298a012cb51286ab683cd07960bf412d84a09a93129cba64afb8d1628062518d5e91c71a2c91448618d92080cb1047e980f2096c67696a28f17600430f86251ba11ab66a494c715f5146e77c95c4898b31b43084175916205d2246c66525ed0dc6253970285b733d41e5956905fa079407542a79aea2bdc6da878b192d05d6246822302ea052416d802906aa4d3c0f59053029208bc67a89490a360a9c8d7819b09460dc42e291e31abd0b6e0ba848d044605242bf833b045e08c4114821906aa33d41ab86df0272046416d825b07960f4c38284c506f646bc4a4826d09b6218424084410fd259ac9c68d9f0d5a18646a094c715dd1fa626d87e922a64204c00486186ae11f42df93ed0c7618dc27744c582ea123411181490afe08c4117813900662644262817506aa123416d825b079605241e99335044615fc11883570e0a0dfc1178139023a0464019886111c64e3429985bf1b4615e46a28d9e90c31314a8d848d046205d411181490afe0d5416d825b07960f4c99a8357039208bc09c811d023200cc61d84810a6616fc2bc8a092102326457c8db70f1635da262c17506aa123416d825b07960f4c67a8149266a289c114822324a615fc11883570e0a094411781391eba13143084771ac264d6a262c35708fa17d41bf811d023200cc36f918d0bae1dc4b2785790dc21604262965f10c24e34b434861b03e4e8418f9392898b41a47ca906310c2416a16dc355091a08c40ba8223029215fc19d82291eba0b6c4a48357045e04e408c84db0e0a33d41bb91af0906138c2208a0085b712341178175044605242bf8139023208a41aa833b098a0f2c1e99253036e514416d82688fd353a4bf986192ed11316246817502920d5c26285c105fa5ffcab4963f26ad131624682fd045e05d411181490afe08c4114835519ea1fa426285bf2ffe0f32262c3570e0a3d7409c80330b8a079407589910906138c2628a019d9e34f24c8c94908551fa624681750fd20d5c0a48355049a0bf467a956903ca03ac22086870c2115fe1ab980b0a2e23ba246c17506ae0d5436f8d47186e1b2c36286c9064e1234c0b851b2f5201dc2bf835504d515fe1aa8c370afe1fa61e393fb038a17140ba457f86aa05d461b848d06ae1b7c6a386c90d960c9cc0b86c50a365ea403b82fd309633d41e681e501d615fc22092248aff120c1ab451ba0a64d3c0f593fb038a171224dc25b29d90e761f084828407127498441bd8936371a0bad3af00c608a4101833b045e088c2bf8175037a146c78741bd80c608a410182230afe00a40ba85dd073a0cec9f28355026606f411883570dbe1fa48ab92df30a2611422286c3032a1c2c23e899107e11fa653085570b3e176e3f48ef923d905d603182290406088c2bf8029073a06f419d822f06aa1b7c2ed81750a36291c0a183d130a24ff437a89950aed176e1aa835700c6088c2bf81bd073a08a410180290bb628041e59253266a48cc6afc5dd0c991fa62cf8ffa8bb70d542bf813300c608a4101822300520e740de823106ae14cc2ab92df30a261141e586c30d821b840e4847f08fa0dfc1f8848b0bb61fa46af8d972fc645fa6afcdc11abe3694bf1892e8fd31b4c3f481610c3236723f4c7e90c3237123f4c6191b4e35846bf892e8bb7176c36986d51ad1176eae281611b15126e6df86191b85111623f8268873b0524031857f1f8a04a41ab8133037a0cec118822f06aa1b7c39985db087e) (q (ReplayFast.packedGroup 6 0xfc41cc823506e31ce47b242358762367c31390a519b207345774149804a5ac407080cf24b608d419f822325f204b42958148846b0094b5886cb019e01d4b10832901c2496c0a4c5c506e25822012c14924e61b7c8838025064a018c61b822f01c205242a68139023244648a180e5108a08d22f9ca21143e186450e4149804a0c941538c37045e08c403186df029217cc09c95bf22be046488c837701ce06dc4dd9293220e14f47a28f768be71b7c883802511b230dc1118149045e491429892f907be08c48db8025186e08bc46c8223248a052497c823100c614c41ef8d232b562b3c2f28ca7282634722f8cb1717f60ba462a41498292156211ac3551379052636f9107004a30dc1188149046a3dda0a4c6df220e009461b82312aba17c4012832500c605247df96610766163416897b28be3009419282a7186e08bc118822301c2018c1bb85f10cea08d42f245f1825a23642df8fc11ddd1796ad58ca718160e1c69442358a5e17c20a4d661025a236461b822325f20c948a180630dbe0f9c721830d0dea182c16d835504d10096070814900c6036406781ef004a0374af94149829208d411898210be508d60a495bf046a457c9398c031eb608d60a480630dbe17941149185009e08d47368ee30e160c147c542358452461401182352d76018c2ac88450ef61124b3086b28bcb179444f88450dbe441c0318e6d2e61179636f93d70bc9228e48c965317d9179636f9107113e21143bd96eb00c605242f286b3875a284a2f2c89f2dd621143bd80630a6605241d688c50cea179400f80232b1a26922f2d185043229b436985e51116187435988310a46299244fc1490ab11ce63158629150d05260c4814901c2018c09688a30a62227c452873917b203840a485c8914b5ef47f748a38d96603244fc40d30750ec6314862b1b250526070854d025a04d4295852f02921b7c03183ad0e1639b41a391070ca249bc601826b067657bc36686f5076221a43b786291371052636f91070a5e052442ac2310be5052609681492bde0cec070854d180614ac09a86df068e1b3437a966107631b341f386050c06193414e82688293038419f854d026a0c9c0a49621180614ac2bf80632cc2110c13583552be5038603181f301c2033c46c83b12d6200942d2d3c501ba03640f985a510aa19d486c890f127624e44a54855914622d445f88a5113e075c4594739aa265d322f2c6d30c4e1ce469688550bc9218628d91c88e97472cae291c88e37035412542619942328c30c8ca4842b5ac47c1810b1dc5038607081898caa4fb2070c0e10aaa49cc07082150aaa062411789e710c204e408e81192d2a60c4118806303e646cc2cf82612232034c98d97dc84c346cc2aa81f315f6300a10ac189045e279c43080e10272047408c9695006660c4329822300c607cc2aa82610e06085488c93e501a6039c7df835525f64c6c223919f13761d2a10ac703045e04e408c8033042a2fa2130c063031208c411780e12086279c43098310aaa04e408c803303e6098488c80d301ce4c6c4dd8d031eed09860708063031208bc4f38861306204e408e81192d2a07cc38d82609427316c9d986751425218619296211f0a21824f3c0e12906279a5f4d19f046208bc8218063075a2fa4674cc5b238d2fa6381823108a65ac4ac48ecb0e02532428d4a01a13a38f485c90b5211e05847754215888e3dfc86680e90429279e0c4822f017208c411180e12086018c0f9855d236628043bd901b2c4200dc08c8be91fae42bc838818f13cd2fa68d9855d03e62bec88c80d301ce4c6c6814afb875a2bec8b9934b0cee448a57dd1e104b60944adc80d117ea18745fb4a0181c246cc2ae8189046208bc8218cfd00c607cc0c4823101c208bc3bd855d23c21c6e11880632d62096c128962d0e3527b606895b917d1279606895b913af2fd43148bfa92a323148e0845b238923164e6861d0edd03863c180e08a2f193c96e864481c30624111822f25f2177401992450462086403186df0a2e0c9436680e12d62034cac48fc105b5038601985dd248a038425389d71f82169c27484ed07e251344628f7304da49cc91c8cf281c300cc0f982db01ca0d5407086f113790386019814f2ab6156c4dd8f7701c2409a28bc033029e08c4111806303e60eb42bf85172d623e0c12d825101aa035c38d88450bba0a241018033029e1a4c6af90210b3e0eb475d895118b63404674920d1fc212cc8fc49518b3e07cc28d8621214a61244f68bf68e37556c2ad8683ab7203445fd867d97f218945fa457f80660dc228bc3ad0066053c2ee81f30dbe0cec6a486cd0b3e1b841308457102e564c85e8e9f26b627ca22bc6f10b3e146c86c4261875a556c2ad89bb102e09821aac0e501a60c5a16dc18522310a9e8d8934306ed062603181f30dbe0cfc61b86cb0d8a1b241d68189230a608402485f3054e193cb8592df180615748d9877b17e226ec40b91f71ea6115c8ff42a7831260842f991850092018c61b83ad03e61dec2aa919f1376205c8fb90bb13d609849d2981b149e482a130c59f2b26483a0c4c33f03125ef42f94189867e046c61b832725f235240c481350d921b1436580630dbe0a9c327970b094612742d190fb0ef6167c0e393ff05b6035433e983f0c8e083413042db84965c42153c33f023630dc19392f91a92) (ReplayFast.packedGroup 6 0x2902462c0630e0a30dc118938d04320c948a188c52c76359497f97f2918b4e3446297f70c4a243c54548c5940a189450146ad80c60c948a183550e0a30dc13681b706fe4bec11888c50d5a194c0e384c70b8e11fc3208d9f214a406485981531e6d1ab6382938d1b3e08645a686ad121f1e2c34c9258920f30dc11795bf027208c49e5864f2eaa136cbf348c5836e3b142e3414181c200943828189028122d6a5485c882834ebc0a042cf84b612220a0c075028208c41678a73116a22febf986252ed122d6afe97f6914b2a4c44fd775151d1ce68c99131238a3bac8e045f1ac76566c6b242cf828208c43bd806300ea16949c683ad0e720b3c12d82510be2359480e8155259917c61d680d1234232a42f84739804a01d40318141046216949c685330e7232a4128847d259222546d1878b0cc618446cf936b1b351ce60318141046201d42d283ad0a6632a49c688a51cda49bc6cf87391b461e2eb0992f68e73198c8e546b3a34245149058eeb23fd190e6b2965f070e4e821a9c78b1bb90b3ebf591c68283018c321881700ea009419f86c93042565c9c6918500ee1b2cadf90db04d6099c171967706aa0b3c0a0824b062e120c06b860906a615e42c08771102e08dc521464380c6009403a918500ee190c19f86c93042565c1d6877b0b4a19d2321ce6d24de09aa2d2c76f13721894a3b41c78ca6132a0bec1f3113d03860be80e10d6608bc11882290446086403180750dbe071c192823527ca30347df837706f6441c93980e72466018c1aa826d06fe56fc61d81f30a6616947f2864313d642946c946439e421b4c38387b90bfa257c85545fd9ade2cfc91e8cb28b4b56fc61d81f30b4a27ac32190a51ba916960f985a513e6146c85285fd212d190eae197e31c9a4d6a2fed05f1bb5169636992c90a3622549ad92d90bf9071e0be80e10d6601d436f9107045e04e408e8c0d00c608c4114822324e60eb40e385a5148e167c43041c78a661decadf83ad03e603940738355038e092c61d85810b4a28044f989eb0da64d6c31fc6eb0bfb1ba461545a58ede273430c947682fb2114070c6b3045e01d403180e1064a08d409c8fbf02fa155c53091ed2976564a0bec0e1064a01d4359822f181a05f41bd8063046a3efc07382a711b20d7c11181f30dbe16949f2855714c207cc4dd8c0d2b7e1bd461d93f70c7e190c2fe913a8b4b19dc2ab89bb04b61aa2070c73900c601d42d28817075a0382452c675067660c22d2c6b300c60eb40f980750e721dec4dd8a6104b60944adc80d117dd05f62d283250d6608bc03a813900c608d40be837706fe08a497d823103e6155c53088b5215e22944f548b594c2155c9c681f3116a367c85781cf158e4bfc54e41cf839e073466848b583e622d431293d4916b07cc8578fd720e2063c56248b38c322a4a341c6252f1d169603180750d6608c434185a5102e0eb40f9873914c242ec452d22d0c4a29ca341c8a50d66094412d8063075a08c40f980750e721dec5308682914b018c0f987390ef626ea2d2c8170b491ace03a8025067e60843599184913f1b4c4f58e3c8e971dec9ca859f038d1ce603a85568b4b0eb40f985a48d6701dc364959700c630dc1d686c503e61dec35989bb2b92205c530910b23ee42ec2f189ea8d671b140a4d2df0aad038653091c680eb009403a8223045e038424a895d01ba03642a58063029201e4340c1ef2d111256922981682931c1419d854b029212522d2c9eb214d159e85381552039125636f92f9248a10242b34165868e19dc62e40e180ea08bc11180e100fa4912070c02500ea0384111807d25f2102429840e180ea08bc111802500c61b7c2a78165025a14ac29780e100f211f4128849511b21c2c97c83470d9a2f7c37a4495825a12544ae9703094e4be224ac77b272a167c0e3807d0dbe4be4130c5dd098a3172070c1650a5e14ac012854f00ea088c36f80e111b20982070c02502ca14bc29580630a9e01d411186df01c2098634092f882cb0cec03a4149819e03640f7890680eb009419f80752c6e01f4be840e1875a25742d24075867e1b242979597031230dc19f8327026a04b403a814902ca083412a86a905ba03820b2c33f064e30dc36f82632cee45c432798528293009403a847d00f2018c2a5852f0a9e30dc19f83270d921b1436586df0e16052412a826102ca291c24a8f2b07e217ce03e92f8892b167c1d6860d0e960bfe3b797e51371098619386c90d96036407292f904960fc431a903a82930cfc012854f0a96018c03a847d00f230dc3bd86cb02d6098c1aa831702ca03a452385a7075a218475d89b90c3e273203ac0250a5e0cfc1938075019e035497c848304ce10fc1254075986e0cfc193807504ce09ac10682ff01c345cc125407580c6099c13582cf062d0096070802524b6172401296b100ea05248c28229004a5ac4069806300ea052411a918504a208c429980d72c5a0354085925b0dbe054498e8559108a4b7c22586c10dc204e4adf8495220e098440b85f312d22934305c45b08aa47d2130c44b0d26254462d93b3089609841a98ba70b024d6c50081cd15a108d61928c0d2231052601296b100c658b47c1807501a6033c085925b01c21b7c2a68149064a30dc88c837522860864111823125f204b4295852f030a09b478485dd220e267c2538cf30dea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94192914311b25f3c068944d0bba0a9c61b822f0462088c09980630dbe14cc2ab8555089e08d49f283e52c5a059405a87e51e1a09a4801847d002e06dc7c8401782ca3c34b1687e506fe0b3c00b851b1b423c748df869d24750b3e6af91950335005e16789950dc21c5c44a83eb1e3a005c82281a121a10fae41695bd1ae1005e16791bf2456459491d8101002d0f960708c3704460c9401288d92f9e177406881330aae08d49f28555054e08c436f88d706ee06541f283eb08fa115c72143eb91ae167c19281330aaa155c46c97cf186e08c41f5807911a6128c27743eb8dbe120c22b935287cb167cac99849143108d6430948082cb03a4a5140d181a223a4070832500c61b7c0b2814904690b3eae28d9d0c325f8a0b2c84501a303841928c37004a23641f280d12f9e04a411781330dbe155c16783e302c90b3e167850087cb0094070832501a2018c36f82350292018c19291432c5a287c46c97cf026610fc2ab8a6109020f841f196310b3e27fa11ad03f06e903460128133290603420a4d23305be528a068c6df27ae038401283250dbe018c0998c3711b25f3c11882a70aba46cc0a4867b0cee198c21180d106fe58b451396b11eb626ec528925114a503460708c3704460c949f28025026646cc2ae8063054e08c446c837701a2234c0ca83132b72275c4f64149a7ae108c49d895f07d20e6468c40e1804a018c28b8149004a08d407094e3004600cc01a8063289a193c2ee864530a6129c1f2914304520c1c13e903b0496098a1f2c0b5051203944d240e1846a052432785dd07ca19148a180e113b10f960118033006a193cc2996770d4d08d60a4944d0292018c012823507ca0fac42a843d094121564a8823507d600941f28035029221524a8c23507d600941f2814900c6110c2504861887e27ca42ac6450caa05d2250c023006600bc01a86451abe195414480d501ca1282396c5f90bee4502305c5d90e5a18322a9c6cb307108d60118033005e00d40a4802500c6177411a86451abe195414480d501ca03a4250c0b5134a169c7e04235829217742a9948109420e74253859f089e0f8442a80230066018c1d6860b04521954c2987e3120a146c9069213221a451c34b82350f51182e2cf8063075a011c482851b240248348fc92131fc217dc34b84b31a8512860128133233e05242ee8553290200941f0813310aa018c1d684a110c2182c8f8846723f9252e42a813300c61424430d3b31296222c41889508aa70f8442a80250aa6218424045538266300c2a988a88293009403181490a2f557cbe74149804a05241f2803507d625844b4851704520c1c1314969829200d44b0802512d213ac509843f24ce09a423e9272942713ac22589f382661554381496982920f7c42a8149006a258427586df12d210fc37a92671c860cec1314969829200d44b083e900461b7cb888d1906760e621f2c08d07ce5f3a0b4c6532d325af4be785dd1f0a080a0a4c94902920f940b492df0d8a1b048a1833f0446145a0b4c3e500c6052401289f302d2284c114884512d211fc9394a13add20f92218cc8719a60e046224169ab1a10c4ace86df07e21b340b497ce93e70f9401281332905279e06a80d70d251a8636586c907e22034be743e58312018c0128861026605241f289e713e601dc52686a1044608c4509842a943b0eb450e91a11fbe0a3c8c046a193e621841f28149008e1b7c19f8a430d961b1436486a12e152936031802510c20f9424089e69427177428b49f380c6009443083e5090e279e09991b32a82279c21188a887cb018c012886102660524509848700ee011c03c848107e6287c521823104a210ac1f28a6100c60eb44f982ff240e482ca028fde93e7018c0128133075a184c3bd86e101a223044f94a4380c600940998a61143a098c1068fa8943f0b4c18b4a1d875a272c903920b1fbe12bc59b4a1380c6009443081332366279c454892b084527ce8558c2092d3343c34997ad1379218601281330aad0526012808d2f9e0f8409980630dbe052419f8231132a2184939883a90c31dec1f085550aae1bc44f98860920b25a448249f38c6a569a430c4e7075a1a4c07282dd094e169c43083ad0ede273430c8eba907712044548c028293052441d89f294030bfc8e3483b804a023441d97ce93e7009404697cf02920f840998063233e22a44f3c3ad19d105263628025026605224d2c1f721cd225e37587152a5a225a4b4d00d0722372c62f4899913256ac6944899af6a60d2415d8350c5618a4624924f19ad1c4e44c852710564934b3987150e2630e46658585292a310a44ccd63113235742c28d789153545c454495fa36622a24a8c5dd219642aca03850f07e2129c67548a99152486c22d921692974ecc67c8cfb19fe3274b038bfc9133358c56a8cb51af22264610493b884633f249ccfcf1e7643f48e091c300825b3a070c3e729e501d603a80e11ad52466855878b1af1243e85588a2920f442c2f191f6918b32346e98cd91bae592c6e746ad95e232446d7937b189d0fe6bb68d7487eb09ac770826686f7129c28c83f0846b167c2f1851b23f10506106861081c30fd41fc8d4080eb0fdc1fc8d2e804b018c012807501c21c140a08325186e0a9c8a18219046208bc606938d046a0ddc1bd80e71f7e0dfc13689070d5a23145498a072f46) (q (ReplayFast.packedGroup 6 0x1224299801706720cf403183590dbe145c301826505c64e3411b8cc08a2f4e3428790cb09472b546108cb5180a299a250d62d0fc908c600b8339067a018c36f92790c0609941aa8230893b005c19c833d06520d6446c85d70dbe120c244843f0aae14ac97c8603260d12161a38c5c88af1954bcd44478fc610f6ab88a28880f07349aa437b96b20dec19fd4b719b10ca60c4801700c60d6419f8329002e0cfc1ac983487d71934b3b8264876b091c98343b1864a23642eb822920fa3f241408305127e31b21caca9714464154520437b9ba64bfc66c433f876256aa19dc5591eb50ca62f28d271a3a329caea8b34864f07341b042cf8da6530a153c9b9053b555c6c6424591b24be2118d023223105d699c86a282d30c34ac9414f999a41e46de414980f211fc45a40e1826a1252068d679062d01d646089b880db1634a4e844a804b3bf41228216802f1b7c8838075064a1b7c01288d92f9e005c068870500da1bd49a989951c86018c61b822327ca58bc11782312286101c0708375050a0ddc0cb8173054e0d7c241807904b603ac2668149238a3b3469e41499a7a207402e8ecd23be4cec8cb839521590386b168149016a0b3a068c075064a00941538063002e58bc46c97cf0b5608d4068829d07d605941da95f281a3009403a8129186e08bc46c83472f9e08d4036832500c6005c118914302661b7c1bf8375050a03449e893d7053a18ec21192df137a1b0c18b982f07e1034603a8c37046201b468c407580c60eb40368017004a01d419f8223046208bc094813301a24f443828653029e108c48281752f9e038c223808d019e0384b58816882eb009403a8133002e0344382833f04624f4432984230446450c03685dd02ea0dec01280750266005c0688705067e08c49e88653084601b411191430bba05d414e92730a66252a14ed6b124b65f020b4c675033221a47be40d1804a01d4036832902521bd4099833f04624e34031822f0dbe00bc9a98995133e05a4068888b110620c492688c5053a53a416ac6191b3d0a766cf86191109038645d88b90c3222da03ac33b0d8a4b7c012806d0d922034be7802300ea1944b144075804a01b4364880d2f9e008c19386cb002e01d41fa807901c2129c2be81952df6462c35040e1804a01b4364880d2f9e0c9c0118075080e04cc03186df2c8a4e3406889b90be226e49c68d9f1a8a0d4a068c8bf0d5d01d61fa97110e365ac2036c063004a005c06883252c5e04cc4228fef271a30dc117914311b25f3c11a806d01c2513403a843f0c220e74128824d06ee0dd40af8173032e121c241810f0a660f8416a84ef0b0208546dc8c390ee10856b008569107a4b0c2918d5480eb4e3429e8559084601d42f28e9280eb01d48e940e180c6005c422802501a204cc61b832522863fbcb1788d92f9e08d4036822f01c20854203829d087e0e7214ec77b087908563bd8559042a26ecc1696b0842b2a4c54486271eed0386b178235271a08641bf837706ea05cc0cb826d18da038403c810f05c649645a640e186fe0852036c02501a22364be78063002e0c94b178c37045e450c099884501c20a74a26806d087e5a32036d62f0c2209443bd85ab031a0e74036429d81c2034461b822f064a3fbc012914311b25f3c0998017108a018c36f829d07d20e6214ec77b08ae14f414e44578d0e1a248008407073a10f61bb843d02e601e46364407880e194c229c49d098510f62d583eb831a01b61bb819700d90e76b1695e9016a524214ec6632b5620ac44c42158ab20ddc0ca81730d0e5a22070c02500c604cc4228643195103460128329004a04cc4228063042a034419f8063002e16ac070825104b624141d6873881c3176401280d1026604a419f822f04463fbc8a188450dbe038414e820d073a300c7728452873b176438784850c0e0e7214ec269053a20ec2438ee481c300bc01280d10266450c00b88450ab203840f181e9098a31b4241820d073b0f846af40e1908a009406881330ab214cc8a1833f0ef6018c36f80e1041a0fac1ce8d5e80db3cec853901d00da3f3a1f5c55930221802070c3ad0bea0634134861105a6120c98983f307c2038440b8f3b238247148e1879d1f9d034601280d1065301f4be740d1908a0094031813301a2085621f853d0ab20852068d4f302d60b74331833b004a04cc0178329029e018c1d68017108a1a1ca319001271a034410a83e50ace22fc3c58a9687cb190c4dc4215875a24148e340d1804a005ca79868702d60b7401786c9064e0ca401181330676211480080d1042a1b7c23f8a250aa50dc665489b8842b1b241938329004605ac01281330676005c42294f305ba00bc343900101a2121c19d826b00c61b241938329004605ac0128133002e2114a7982dd005e1a1c80080d10bea14cc0c4814f075a0c5c083848307e60f840708817127103861d6890f0ce90346a31814f180615641b889bb042a083477288a8802f4ebc01280e111b25f3c11a8c37046204cc00b80d1046a167c2ed927314c108d60bd8519094e15f2068c02501c20c9409980170e0629848a180d100c6167c11a962d0fca46f47fd4235804a03841928133002e1c0c530806311b25f3c068944d186e08c415386df06ee0dd40ca870b0c7608d41f4843f0c06455449d825b13c908d6308860b04a2121c211401781c2) (ReplayFast.packedGroup 6 0x5c1ac8353042a018c16d801706b24e3401482f705aa0da666f8dd918a258145af42f7a71a0dea16dc029002e0d641a9821500c6005c1ac802904f30b6c341862504f20fe216dd38d04c20a9e30f97ee84f35bbcbf8426196ae373466a9605188d0856192806304520a0483e82f72a090526031801700520d6410a81490a2604d419288d9002e0d6436f812d0909091614e88c082930c9446c86df025a04d416d8347127e0a1c0a4423199c6315456694c2842b0c940148329002e0d64031833d129208c412282151b45091603b8c0d22323efc09c94bb271a0854251837b29fa149469e4231a1b64f94adf826509420ddc1ba8c0d050a015c18b8cb709050856a8d88bf118105269228c5c8163015c02781c680eb01d40ac81551db901d67808157201100be55b8a331e6231a2015c5d724be083430740298312252400b8359005604cc19c85d70652018c0178533005201e412b804708fe11f41c686110aae1b843318075120a23041f2407591b258bca488c6c805300bc4a4802b002e0d6403180290a6604cc9c68ca9137233046cf92ff16722d0c46d8b5880530ca40158029048e0524124801704a600bc299894906b204cc9c6812f06720cf403186df11b201d411a85572c5e0e741bb815f032e05cc087848318da03ac9a983e109de1b842c088c10162497461c40b1a71a08543b88db8805300bc2998949002e0d640158133271a04bc19c833d0652018c36f826505c6128401483f308564d4c23c86e10c22198c058823113722462118c90f0a3502c6afc80b1118230e4a7b8d54816302c49c6891881634b1c9288875105a149cade8d6c805300ac00b8359005e04cc36f83290672155c19e82650a6625240318483087e01d405883eb005222b42df827881630b8c0998339067a175c10b828304da4dc4937819b02be091430280b11372228caca92c710ea20b4a6540b1a71a08c4aca80b0848b183c3708905271a02c4118c707046e1f841b48c6881634b1c43a887d0fba1fe41b483bb18bd01d646c83b5005100be4a4802b002e0ce419e832906b2018c058823100f2097c12b8047025e04cc36f8075085611ec1f183e1006a00bc30882610d120a2487f8a61120a287203ac44f090210fc220807d0266175c36f8029042e0a0c075903f00ea43fc5304075875a46f44828074846304bc09997da829310fc4b0880b005102c64a4802b025e04cc00b83290162095cbed40b1865200ac46c8017067a0ce41da8029025e1b7c4a4813306b210fc2eb86130d86184434382352fb601e412f804704c205cc7df969106ee41742e38a611d2a29f47fb8b53246d01d6908910b228a241c3d4402b802e0ce419e85d706521b7c03a807904ae00ac058847f071e18443858bdf0c6e085c2f940b18652005c19e833900ea095c0158359129202c412f84f51dc6175c03c807700c608c448282a708f61844122814912ba5d34c058641042d05261d6890502920e52122c329002e01d412b847b0c22198c031890504890a9e2408441222a0eb40968371072a23bc15386c32f62198c1f2c3e51bae2d9c6ef8457abaa339a1f2c78b07631b4c6ca439583e636342cf955886e312042209115025a0a7447782a70d865ec43318245ab2a1b4497b8d970c4a330c4fb8f3115f108c61d684f5046211ec1b885f523fe482c7ef910b23424514268807f01ea01f40fe8fb9033a1312118d1150902168c11840b191b20ed4c059809048900ae00b807504ae097c194807900ee0ce419e85d706b2018c36f97a90272303437080b109ea3b8c1ca802b0a660e3c30884c50cc60ec42d2938d11824bdc6d143b1a71a0ddc7df837f297623046d185190e2a53f48bb4395a71a0ec41ca83e52c76359445f959a872b136c1ca43b189b644641bb8fbf24ea171c5308395a2a632a46cf40b18dbe005c2eb832900ea01dcbd486c3181a5a5409c802b0dc2095c12f80790672018c1ac80b107e611fc23d8611098a198c6068395075a24143a585ab09621aca1cac3771f7e49d42e38a6111821c4a058c6df002e0ca403a80770272095c12f8079067a0d6403180b10762115c2588395071e184432084f089634e341f28d65117e29cc7988adc872b454c1d68d93120a241a058c0b1038d0a9e06c868084630eb465489b91a6e47dc90384b11fbd01d60318231075a005c19c833d0bae0ca41ac86df0a2e04b409a877b09761024208852f0a5a261c366860307321b84132880b05c600dc10b8283270a0c5c9378075054e51742c0855313720e542918e2502ae37ca2a9c9050da2148e11b935b19850a9e1d69589054e0a769ae86252bfd01d617183ad00ea51742c088c1137240c41ca4075875a562403a88c1053912ee00b85d70672145c096806304620eb419e832906b21b7c24184890a66152c29596bf0c061b8438593d704ca19541aa8183148e01d40be88c11b1a29f46cf84bb1a6d145e28b95bf00ae264228dd2c710fa1fe492883bb198514662518d788a2f005c1ac832909061224299823100c632a44dc85171b450fae2eb92790b46180c1cc83ea8463005c19c833d06521b7c46c823100ae0ed4c0595bf0fd10ed62eb83b484630ca41188482893b1894bf9433fafe6367a118c329087e12741d88063002e0d6424485330a964e3411892af195234dc6d18517067e236c25145178652))) (q (ReplayFast.packedGroup 6 0x2e20c9c39d19c505f619e946281734e3496487f128560fc2036c1cd15e618645774051867a0144031835901c2518c03681f3076202e40c9817d1b3d064e5038a5b13e250bc540417d8582577205cc1f302f901b619e9463026a04b419c8063004a02e44ae8ec90b2626d42508fc10a9601b49838b9f04ae48e205cc6df004a1c2c19e9463026a04b419c835901c2018c05c88d9304a0d1c143863b25f2491424a81cf06e217048418dfa81730da444f81930c3202e466f419395de33646258dad0f0e323205cc6d30326073456e40b79b3e28246ca405180a25a949bc80b70172099406a8021049512a636196f0894716641d5448583923bbc82492cc886306dc392417d82fa2cb21f8d66916bd0fae38392e10ff250ac5a941cf864a236436f81ce86d32bdc64b8a9306d2338a1dad38d03260e7666c861919bd064e38392cd0ff250ac5918381162d05f65638caf02fa064a1b4cc550f0e36d2117c6470c9217742544223a0ce065c7b640e1831203820c8ca59149d038649580e0829f190435440e1a75e038409988bf004a1b7c1ce832511b2064407097cf065204cc4a486ae81c306441ce8c37045e088c19288d9029e009436f8369076a04b4070975909450ed645f8369873a0c940128191186e088c0a788d9045e1bdc36f8369025a0384bac8d1886e314bc03683f086d300941ce8191186e088c0a788d9045e0dc44a483250dbe56fc1b486ae873b0e7409983ea873b018c012839d048b1bcc34285d70769053e12280250de6018c34285d70dee053c1dac60f0d0a1bcc13990d30e45091612283b487cb312430f8c46876b174c46089db0c4a4922118d2cf0462490216bc3e518e10b56bfc86250c3e3352122c6f7029e00942428244853b517cc0342458dee053c12282d70049091609986f7029e0914289857f12ba009437985d725ea5c220c8d3af0862018c0128949032214cc099829d136a0ed446c832505aa609414380e109472e7cc1585470c3629ba1dac533136a33c41cec39518f22bacbc08cbd0da23cc41c08c28872b1894bf7429d853a064216bccf104890646218813300c61bdc16b814f129210c40128191048a1bcc2eb83392e110646678839513d606447c787f9073a526cbef88c0872b1b441ca8e7a85af10c416b97d905ab0c9446c80250dbe1bcc2eb82d5076a3cf436642d78862009403182d70943164c289857902865a7a16bd7d90de61a142eb82732b3216641d590d305ae185c93d90a8890b0dec12244578cf253fa218c02508575d841f5c3eb080f5da498143eb893a586a1f2c53f14590e765178c631916320ca1f8b1e872b1b943738625189d0dee379868500550dc62c994bb1f810da637982f78bae51fa0a7c6df220e0bdc0a743298bba1bcc3428e430c190bde0998a6105ee1eaa00dd6c702f6006c36642f78c4a0bda18fc6d125fd0bde09982db93b60b6c9868c3c85b750746a7419185b628ea0a7c14f00c60bdc18f832506fe0ddc0af83292ffa44440c88ada865327bca948a7e863f0c940a7837f06ee189417b806313d6057c8888f8f03221fe454c42f780c632fc031862505ed09162e9824485ef33345fa97f51475053e031814f05ee1b4418f86252ffa4b3218fc6d113d64b3217bc6d105ee4b34312922c85ef2a1c97f8a02829f018c0a742db99ae27ac6668bf5195a151446a84ff2871053e16d814f0cf90b6e51f86251475053e36892c910ea23540a78625199d0b561279750858307540e68ae684ff05541de42798da216ba130c431125226da118c26d02be4a22114c5852999085632786a2839f04b409a8f3d1a2105f652081cf158d05260ea88f0804b4ebc012402f8daa4bda012c92b004900a63699606804b00a41948063002e0d640a483ad042a09844dc827904521954099802502fa00bc1b4827f0461009632a890d045204b4012427f84fe0b5416d86d325920b0444a936b18a10b6e6e78a89080e2bba16aca3317ce323455b86d3180909fe66f8cd917f631a433286d32ec909e613c8dd31bbe1b4c16a4279937209e46eb845716cd09e616a86d3118a32345ac8cd910be226a130c215029200a400b835900c609841148655026609e2012c339026a03841a3938504fe009213cc27906a60b6cbfc861b150e322c6248aed039a5d4cc1487da85b72bc45468c91189e33740e697530fb6058c6d742798c3e09e431286d1188e0b0464442798c4a3352130c0290292018c00b835904f25fb4130427980c6005c1ac80290292187c130c9cd2a361b441a9826104f22a346488c4f19ba56f49669081063e1f5496242798da218941304215829200a4031801706b24e3413c82290caa085416d82f719360da667382c118b10bde4dc8655271a0bdc6718c550582325a17bd38d0e890b6e32a938d19be314464982c1a5921c1c3f887e12981085600b835900520d4c014951b04f20524031801706b20b0432a822906b2018c10a97f90c365e3c1fc907710fa1fe443a87dd191653046244215951a35bc6488c4f042a3372160c61f139a0b0213cc01706b24e340a4802900c609e44dc9615271a0b564dc836925921ba43ea889525ee4dac6718c55192e17e4b604279802e0d64014806304f20d4a160c2c12f1e0fe4bf897f9042a601a160c625150a33546b3853f2255085629f82c0829308540a481330052) (q (ReplayFast.packedGroup 6 0x75c5c446758c364d0410a97550a66198c5e9924f171d192630d8625093e1924b1a8b91015a2f5c77d85238fc2198c2914649893e4d2c5dc4163865a1f02056cb91170608c40b192ce814f194c1408f6d015a029c10180872aa62b0449f980f026a1264324429f850241f47b68203010e02b4aa98ac102ca0a7a321c2812a0917c67d685f08c2f0a1c56045f3802e181c2f9460b8c4a186c36986ad1bb5181eb8d813a8be70cdc32985f30c0e39bc2f08625066e18a45cf84570c165fbc097c6850bae04ba305c5e108ae194c312849f24924b5c2b446078c361894bb084f306f63662300d51f16b917ce19b86531cde189419b85f329ce2f5caaa8c568be722c42f095bd10ea22fc81745f18cc2127c9eb86bd0d7615dc2be8fa1037e5ccc79945e586fe0332279d3d70d721afc32983a1254a5284aa6954b0e4613cc32081ed098e130c4b583ce8bbf127cb1145178ff64f6a1f5c41107d5028624f8f0b206e1b1c0504497893e194c2898411061a5a540df849689370a04b6586892a090cde00b833687d7152c1f54337866e18a430d85172eaa193c04a8219248614cc2ef86ab0d4619ec24d45dfa9e2301a19bc3370c4a186c28b9755154a2dd44d388ff039616ba19bc5df012a086419b43bf8da2222495c949718590cde1df83368bbf186c31285df17225d545c745df8c4a22c45dd45db80aa48c409b4095802e02542ed44f1865613c204ad463012a1776aaa8c288bb7518c04a8bb68bb3122c136864a8a47226ca4a43c18dba144c7649826839f26bc0e740958782025413cc01704f2555427a42798c4a5bf204ac3c1012a193c30d82790a461764af18d328bb31b9c69d94ad14b9148e60995e3182909e629180170dee1b446088cab17420c6ca8f8b37060e12c411d93a72559025629183c104f2555429183c104f21b44444870725721ee42ec917304da2ab49438bdb2ee6025458545d98c3630aa04ac09528dd09e630d864f002e2dbc13c85d92bc62ee22ecc017177d09e634a9081170e09e455088f511ee072a2b3c01716dd0f061e081d1802e145a0e5c6d129860e1c11b81cb03a20e9c97582bf09c225fa1e0d7550782186c32785af0bb25dcc35186790ace314a2ecc3c10c36148c32786d1042a19e43558ce1139a537a2d7c64f002e3dc45e943c1aeaa186c291864f0da216bcbb985d90bb61a8c355866305c61b8c36890812592551429987f10b02171ca3981c9078228f22edc6290c362ccc60345d9802e2e3ca5f8b748b5f1c3430d8215139a198c1d345a58c9e3eda2bfd5ff2fc223022b4c61b0c4a5e34bf894e516b9159ea8f8b608abb005c5eb8bd30aa7193c56545278c4a4204292cb6529ca315a141c283042d148e00b88b128c6145c5db8c290da2146e4448519a5721cba28bc4f50c4a555461640e1819a12d4ba880e1074233ba27ac62517750e8e00b8bba858b0c3c17e82c501d5024604883a3079d0bee37982fa89e3177c98344ef8bae4e2a101c5dd040513161718bea8977005c91044b1802e5d02105c017041511861658460886703fc6474069809e01a2050c0a108663f92254c089295d128e0cf8f78894310244e2429f820e0a7a24ac65528f61c2c49686b927a512164ae963c887f0a04b9a94b287e30a0481b837928b2139cb9743eba22a4b421dac0f51e3d0ec60f58f2321cd0e9e36888aa86fb0a1c1be43a383ca5b721b4c36916ed0e7614394a486e345ac34286f325ae26ac4e043698e5e0cd4a458c1e82c7058c5e142ef857a0ee41774359812a2d0a19cc50909062e7a17dc5d727160bea194d0f5041d0bee2eb82f70d99006e00d8b4c85ef09cc1f690a885c31a14b6a42c1874e0a14170424b8cb61c7438f82fa826b1a3434580ea80c71bcc34282730e46018c91a412f8de624dc391860d038a5f12096c3a32d5d04a637986550d0a4b5c139872309ca0e942d040e1a842164cb4f81ed2a29018e34285d7088213949db9368804b10fc8c6401babee2d1a00bc0252b52005c0128063064a236436f80e1219204bc00d86df00c6005c01286f3064a236407090c90d9a04a4099851d00c60c9400b86df0651038649580e1002e0094379824b025a04d45308063064a1b7c2eb86850d9a3e842878d551b2a53ec69b4135802e1bcc09690db2b7e018c46c89ab0b266054a5d91d7006e57bc03c969f00ae0434add412d80c60c9446c8017026a04b4bfd424b80c60c9412580170dbe009437995bf05ed092e36f801700c623641928025026a04b4bac82873049088e9298722839f1a14bb182732b3209f42514063804a005c0318244802f252400b41bdac7e53b2028c0cf00f5005e02880170dbe441c49580e12b5202da0c9d01f21810626273872082fb5eac1f0811481730e040a4405180a20cf419c80b904460094bb0805102fa03841ac833d28c604cc530806314e6064c0de81d51b3e06f49c683ea82fb009402880b927b21b7c88380e106b20144099817d271a02e419c80630326073c2429812817306240288133067a0d6407080b914c2518c6ca8d3711b6355205cc051004a018c05c969f0b26065425495d681730094bb080b8839f238c6aa40b981c20d64028813300c605f40c98d9f271a0ed40e4981307e2238c97f8c73184101b612592e72d3501460c493af00c603841ac805102fa064c4528d9f00da) (ReplayFast.packedGroup 6 0x29605285e10c5256aa052c0bb0dee005c1ae82790ca602842f080d1093e4abc2638415010e080411485d72e7a3bfc8168263014a206c1064229802e08a2100c239040e1e9a068c279089e02ec37b801706ba16ac32980a112e65f642fa85d70402479c16281e303d231b40688efb24be47bc8cc8499123a28d406685a92cc90b162e482788403028413c97d904025654af042018ca60dec27780cd22d612d41b68201301d0296329849f0b22165426380a501d6411c3639697068d0a7e9cd942282ff0cdc363817e84031eb497440bb802e029e45880a1014e5ee42f080a70c4a25f431495ab014202ec0f0c54b257902ee3128bbb0c4a4b1c43a87c9105a4eec1b440a78c36189403e80a1014e0804bb090331e0a02ec33186771e66546c0f0830b06fe0e7c79492510aba2a446b9970519290806312935d0c521784ad580a70142080432a807d1cde0b1414f9634858b1bcc096812f2ea23ab424a824f22910a7e31297a6814f22c4312935d0c4a029c114829f0bae1bcc34284b52ea21c8c12383a124a6191c17b87090c06046c197429f8a4e2eea114c5e10ad1029e0508653014e39bc14f80a1014e08a43128bbb014e02842f094710b02194c73788bf0c4a0b141b192b70ad21494448943d06fe198c829938304a6183a053c62900fa02842f080a71e6a56acbdf80af0ca651b41d89680814f539c312935d014e080631287ea814f194c050807d06c6029c10081e103ce0f1409a87228403194c1b192b71cde189403e85e104021c8c34297ee814f194c1b18e6f077e4b2c7e881e103ce0fac32992b7014e0f2a1f5c653256e0d8c05696a2877f553c0398653079a4adc10041418282497a197c32f0d9906267928188874b166c347893686030464b37420187420e9418080a5015a08021d8c1e703c20c0c2e5827d01d61264722439187e243da1bed44d24be0a1c01b4337893e58c20bfc49f1f425d0c0bf90068603066c08c966f11f2062a16ac1172b450b1605081eb0ca64984ab994710b2e166416293830402405405283b0853f02bc33081eb2d0251b2114c1eb0b8a196424783110d464e0c8d580a523c5072e30b948e82c70ddc19695a28177196c18082812c8502b632981352f29029e99a8a27123a497a050c017015a0cdc36980bb02c6072c05096d3014d02860e58163014202ec31282292ea208ec5a594d30f8e1f4c118c5e52aed08a630d86250c01072e05084f482c702b405085e1017618945b797f1046226bc58a40bb8bc202842f98625015a186c03e83370dee58740b180bb04520c6c0e58281053e080c10c94970f8e1f4cb7982d506a61f04196849a85ab0a2c18d83872a0241b47b095c10f96068433182bf09c203f4b6589a710d9072e31295eb0c36189416a951f11ca239c0e542d5aa3e2a6a114c0bb02c61894050861b045102ee2f080a10be61894056807d066e2dbcbf8823101762c52118c62504360efa114c903154e24040e58bd683af446c2a5849682c70284056861b0c4a01f42f9833717222fe466e951f165602ee140829f0176126a050c33708ae028433b94ff066d0286056861b00fa17cc19b85e102c6075c0508231045217c416a837d1b8a5f549dd437d870e4aec30d89a70c4a271c0e542d595ea2b7ca588ae284532f4c5528bc11e2214cc9a08229178d08c6a8d8b6f07d630fca5689788143194c24f80a12c9a4abca21841501aa58b4aa9837d2a09075e2f980ad02c6186c31483371a4a301c2ef82e32851058e30d807d066e2fdc5c796932a3e2ca4140829f0c8602ee1018162815b02b40eb85f30a6a02ec122861b0c4a178416a8aeb19220e048938682817714d405681d70dce17cc31283370da602ec11885d707221464291858f27be13da2c7c381224e18943698a788a47186c3128c991282250c0e545198bae14641c091270a462a5228ccc992a4228c21c8c6d318ce33949bd839119923e8477f866304da393a118c5f30a6a02b40eb861b0c4a0cdc2f082d51922182c11885190fbd14d605681d70be60cdc22b80bb0a6a19dc2eb91730d523e8413682e30b1e1fbc63e85df870e22822c7d51f0b1e330c369937b1971163e1838b1a8a6b17cc19b86290bc20d9422b80bb015a075c30d86f705fe163c2ef85f10a6a19246d995831b89192630d86d326f64aec6d34535992a320429a8c848be34d0429993ba8bbf17c42ef458f88ae186c3698c6519c24dec663849f27ba32cca708eb91651075e0eb8b6e817702b40eb86250be60cdc55480bb15b5148e11885231f4102ee30d86250b1e192405d867722e61aa413682e30cea1fbc559467595922b5c29a8abe81772bd456f8ab5158602ec57146498c364d04baa853315ea552455a458f8c36127c9a58ad883af178431283370be6075c22b82452fe1075e31285f3155a075c5fc8c5717ca0e148938a2083af0cdc2f9861b0c5217841b28aad0da6075c24f8bef07d6192433b86a905c6163c61346498dee0bfc6298be3186a2abc5d743eba6825d541f58533296a30720ebc61b26964f7460e94e11d722c4a056c6250be60cdc54f8b6f0dce075c22b963517222e0c05697510fbe08ecb7c41d7866e17cc3128b6f153e2eec2f086490c3619d40eb867d0cee45cc354826d2ad60b8c3f79055170919f637b82ff17a62f045c08aaf178d075e5c98b7b1716)))) (q (q (ReplayFast.packedGroup 6 0x41c082912d16323c5c02d908d2272134c23280ed103e000c872930500df46c482b400380b6208c40f93631a36000c03746e588ca2c6489c400ba27244f4269846501da01fc005901100ba06bc4288769103e212428284ab095e44dc2d186b38abe1622005d139227a134c23280ed01ae0354067800b211a042475e8f17225a00ec038875110522c62249cf17007644e426984652ef9002e03f9139227a134c35987fb1a36002c3729137095e124a372c05b1e2e01e45f846b388ca44e407680d70e8e207c28284b3095e44cc89b87ad17e244ec23d8f1700763b4a232d13901ae113c359913b08ca11648998ff322691b1e02e90108d7f1ab489b46b3a272035c35984670f5a44ca359d13908b644d2357d05723624042356c18d031e415c08c93968d47263414786a18c8244a234fd3ab26091a2678b8687aaea1a0e0a893048d031bbca6e915d0e4519f635d8fa08cf7123c0fb467787761fd434f46758de21562254d27d0b6a5962101cf990502516481b973504061b141bc920509ce413493384a88cb719541409459206e5cd47d884e713ce499ca62436b86d631b232bc2dd0fc66162324ca1b142a13fc510464394ba2a5427f8a828c2f15cc59e460b8a5e59ba180c6d30601180e12794628be714a421441d783ae17ca300c0212e4517fe00b8bbc8be7005c5db45f18dee02ec1ae45398e62478a246d1ab010e478a1c9c6970a0d029e62a80a718910e163c89321022605b41b3c55f0b3d0d463299442869b233c2d192a086670864988421184224a1a198c31b070e56ca188c5390f320bae3e4882d06210a5617582951236341218ec65127a10c46a458334853719e4a834295852a341c2f08b9f1a1a23f414d8c6b06220cc4684831d043646ec8c4866329ad0c7614a8d070bc22e7c68688fd053631ac18883311a120c745984331870a1b5c246431d8bc22e7c686829b18d60c4432d947d17fe198c7b094950432225444d87dd0ff25302188c29b0bc2327c60182951a0e0cc4188821b06650c4614d8c6b063a4e043e387d306210cce79a8b3086230a542f08b9f1a1a23f41ad83112b1e53aca258bff02120dfc9799624853717845cf8d0d0536327c199864f17fe0e1c1a68b31043654aa1a6d77306ce51f2199c2950662341a14dc2951a0e0a6c68588e906631864684429b8662029a14ac29505350bae00b8b9685370a6c175955c852b0a6c6828295173e3434369866328d2327c9648895292a2ffa14dc3330bc217d431796b316620bac68483331a1651a464f8bff0bea0a6c2e785ed0cba005c1998d0b0de24afc95594ee85371fb43a8885726460ba400b8b970432525ca8087cd1a1a1df43c6923d053609741278259269a508c78a433397fe1b4400b94632da62e5a175c677052b0a54684934b17e2195c2f885d7002e2e5c6828bff18063f24b6842958be2342c14a86251a090a5600b8b9717fe0c6c14a88750f9224541994295adaa17c468585f3002e2e5c59888cf17fe2fc495086f31a1a17fc635828706365c1c136902f28c64f34a868219049e0944b50823b066604443e687c70efa1f4c14a834d06a20bac34c8393268e3d222ffc35f224517ceb5986952aba17c62ef8d050be234342eb8017172e51a4a408c9f17e217fc9a58bff0caa3424a818b308be3259c5cf45dfadda1cf2028c01d00a1172e06b80e705ed16be5698adc8803186420045919e823d1c2b18eec8b1f5f8c6cb4569802e0d722aed541040e005c0a74535840e005c11c439187420e4421f4527a0ce1b24785452584364532291d3f125251466259926d1dcd03ce079964089ef133c256888689eb114494b449d820221b49e3828b0956011a24dc36f245d125e994880509ba2514a194495807e01bc43780f72129123e0db81b92531114e4f089e728f21a4a03ac075206110364f48a6a875f11d422d8f4c803f007c1d743f185a24b021f5c44b0892035c76343bf8b1a4ce439043b1964e4b945a7439f941a281a1cec4ed28190da600f823886cb14cc95e8a60861b1eec1864337852245b2197d83314950c2e0e68ad686031b5436b8bac85ff3f3426342f78c9e3ccc35142c593d216f213ec65301ae1264a2141d797aa18645e8417fae8e34aa0a7c05504710506636860e814b5dbcb2e402b8056029405083070b96053c722402b814a194c05085e100563eb430d934129fe5a4c7b897550a66198c33d900b0b0250f481e8b6129ca16ba015c017014a02ec32980a10dee17840bf9499058a18a430d96931ee209f41b281d706ba0bdc2eb91730cee0504015931d041a1b0c133847d0fb10bde2cf83ad05fe36748e442c58ca61034229427da42a554c1ce950484f34f249de417f8dee298405d86f70bc2029422b96930c3609e44f081c9002e0d7405085572b2a05fc8b986772696538c3548f25123a0b8cb32939f198509e637b8a6101761bdc2f080a50c52115c30d801706ba1a5425580a1031a155caca91e7215e4b1c07f887d0ff205fc2eb91730cee4d2ca7186a923de3e8424c82e327d213542cf850723da209c41285b1108e1e54337819d03ba0b2c1dd417f84f205fc1d68a0084f3167c6ce91ec845302aca3540d1815e0c040cd40a5ae9612743298e6f014209e405289730452005c068422983c6391424c90012e7e09f42e540d1815e066c08c966f2ccd) (q (ReplayFast.packedGroup 6 0xe03381a9019e035c00180d5046e42349ab912d02de3c5c07c913b08ca44e41cc9575131a1d44147882922524cfc89f8641023e0fb626791368353033c06b800301aa08dc8469357225a05bc78b807f00b61604232913901da398c25584af096644dc89983e10c2e415c1f6913f09aa0afc34d83992aea1d1c40888510ce219bc0d492d4873305bc78b80f9073247721f6d139095e44dc31a83928733034c0a843939cca1c2a11bc16f1e2e00ec07c913b0006119489c85b31dae05643a4874d0ea21d543ca88290f46415c1c99133073212ac25782368733119489c80ed01a6026428284cf0d7d0e4e0b78f1701f244ec01d84651dae1d4441487490eaa44e42d9800301a61d8c27b86be82df03e489d800308ca44e407680d3020604247d7908d0b6605bc89984b3072606340c790570d5a408c89b855f099e145c4e1439382063ebc89c816f226612cc07c913b021242342d9810b225a119407687630eba20a434e850c82df05bc858913482df040c7d7807f02124234085912d01f244ec001913901da05bc8998393095612bc89b83e12e2a185c2af9057031e067c1cc816d0222044c9d490108733134403085b30f0a4c9ca0d88290eca1e3c4d182e703b90e4e89c84d10212423407c913b0006119488f882310424d244098755217e040c7d78109211a03b40698099073206340c7855f03f7408c82b416f821242340818faf227212cc88f882326923ed207cc003227203b407c913500c213440fd8faf02de042c084912d211a0e4c89984b300860fb4898869d09ea208c410934910261d5477383991e42157c76f43ed82124234085912d00fe119489c80ed057a068c34e93c6872705bc0fd8faf2272013423f8393095612bc89b83e10a5e10921c9c16f021644b40fd8faf227203e489a84d108ca03b41c990d520c21d74414869d0a0d0e4e0b7847f021644b40fd8faf01f244d4001846522720e4c5cf85e90d3a1aac68443938212423489c84d108ca03b406995892c1216ac2af850510424c844098755073245a400291370ae61ab49d590571ff205b20b7c1fb1f5e44e407c913509a2000c06b80d5019e3c5c087908d26ae44b408f81fb1e2e3ebc2328575000607ec7d79139096644cc06780d701aa03e489a810f211a4d5c8968465104605bc27f8b7112c61114684416fa27203e489a84d108ca2c62087cfaf1e2e00ec89c84d108ca03b40e48669021e1a7c3ab877f0f26205441182e32aea1d1c1c9913302de14143d184ab095e0e0e82b8237ae3a44da0b7c07f2272134403080ed1cc616ac94d855f073212bc89b857320ae063c0cf81d902de21441c18236873303b4069809922d21afa1c9d5750e8e09d64028ec083f7000c2328103020a3c5c846869f277e44e400180f9226a04148468107225a134423280ed01ae1d1c3a7875110221f0c41481fb0a1616ac43f91311e1a1c3438f913f1e4219ca0fdc107225a1a7489c40f981f2019e0338fae81f3399406b80030ad644cc232913901da12cc0fd912d021a042c78b80f9053e44fc13a87bb2b4a44dc38c89710d2a499a14fc4d5072509d689991390966023c001846501da39941cc8275226e133c28285ab0d0a562207cc82326c603e213ac1c707d907ee001856b226644e4259808f1cca035c23282e30d3a07ec23e8f17021e047c2df9277135a135489b913f0f7615bc1cc41fb8b1a437c68486050d51047e232913901da508c34e92808007000c89c913d0b624234084810d04d103ce232829f10c9000e89e8003226a019c7d7866d211a04240798493226d03ce0848f170076146489c84d308ca3e34086912d02123c5c03f80612272134c23280ed01a612cc320913322520ae40799351275a4e8c3b381ab2022469482b40f3851e0ae4030827523f607ec86a96a10aea03cc0d581af20ae047c808466d80fe018489c84d308ca03b40d2866d086620243348f1702161a74896466d8a3244e426984650cda3c5c085912d057244a4372882326921904b6c91368cdb069489c84d308ca03b406b86691046210c28284ab095e12cc89b91330d662702334c06b0392119406986688a3344e4269846501da14641edd13707b612bc4c54519a27e1abc896810b1e2e0434846806108ca44e406986890a3222044118669a6c61a1a28cc6af225a043484681a52272134c23280ed01ae19a4336851922661c3c41188430a0a162c255855f13811c3e23293492b151a26846807f227211940698d1b0e8e1a22357c07f00c244e4269846501da0afc9f0881f10a24394063c1af0d5d019e083810304d1000e89e800300ce44dc0638faf020e1c3a063d13d0006019c89b80c71e2e042c387d12d057e0ae4350913e818f44e4269870f225a0434063470f88ca1b944118575a6c6508a063c067226e031c89c84d308ca03b406b8e65211a03e43a3874d0ea220fc3ca88290a0a142c25584b30b4644cc2af858b0cda1eec3d6913f073244ec2ba96d7031e415a07cc06b08ca034c3434067a272134c23280d30dea208c410936310261d54033912d020e043408586891f5d019e2329139057a0ae4898912901f23ebc0339133284642c478b406793861d8c2af8563031a019c82b40f988ca040c0828f1701f24d0c98246f588ca44e40768505095e3ebc0838b192259000e89c913d09a611940058faf0206) (ReplayFast.packedGroup 6 0x41c896804b227a014c84681a5227216c426980030d921b1436580ed01aa399410982892e560db482b913101020ee497e4001809644f4029908d227216c4269846501da01fc03785051042207c41287550f2a031c57080990002010401d8d1b21aa3c5c12d912d05ca0272063c053211a002c069818d031e07ea037d139096644cc005913901ae12ac25789c1226d014e005804b227a3bbc82b81ab0006014c10480d301aa035c3d78faf00fe042478b803b021a44b489c804b227a134c23294231f261d2415e82bf05721d54898913f22520db4144864105165aac89b405381a6035406b87af1f5e01fc0848f17007604348969139009644f4269846521aa508c7c982930e920afc15c8755227e44a4b558641226d002e02580030d96157c2bc800b031a44e4025913d09a6000c06981251556060c8988373036244a40298faf0206041c0828f17225a4234ac085b107721e54341984080a7000c005818d024a034c0c183732252020c55591310586012c89e81b100a6048c78b4053a272012c89e84d308ca00ec75f400ba272012c89e800308ca03b40298faf00fe002c8468109021a3c5c896805b007601bc063901101f25c7c82b823701e6025c8988d210ea503e62ba877e81e7000c0ca8aaa818f04840a5406f809644f40d580c68017014c7d79139009644f4269800308ca03b42d881a5001644c49bb901100ce44cc2c488490f2e076c0aa80f92275019e25995e50ec5002e025913d034a44e42d881c900a63ebc00180ed01a6002c0ed8ae1077244b4085930502420532005c04b227a069489c85b100fe134c23280ed0f1e1e5c41f88290b16141438884af227e44dc32082c300162144030913480a744e4025913d09a6000c0768103020e041478b912d211a016c029937722620ee415e8ae10f1e43940374053a272012c89e8105211a16c408180ed20224c148cd879326c606a2025c00308ca44e407680f3211a068c0259133021e3c5c09f8495007e1d1c3a4874d28361d543ca805320ae019c3b1936503b63ebc2d58107253644b42af83b902da44c4089816e80cf0aac0334053809644cc23280f3021e04fc78b84950e8e1fec02980032272034c092818513120e62155c04b22661194079810f027e3c5c24a87470ff6014c84680032272034c0c786ad20ae44dc09281850abe270a087c05301e6423400180d302063ebc087818f20ae249c091c04913a1043e02591332272040c7d784b3021644b4029800301e642340d184650ec61d4c3ae941b10524fe489f810f26ee2aac76f90111216415a087c10b225a014c079908d22620f441dc8abc80a703cc029810f023f040c0cd410f80a6415c0c6804b2266000c079908d0346119489c80ed1e2e04fc24a803f1d621d1c3a693651f5e506c3ca810703b644b42d583b9253644c42af937702da044c8084053831a012c899913900a63c5c09f8eb100cd014e0c6804b2266000c079908d03461b243628465227203b40698e650216040c8968faf008612cc3b182370eb21d6c3ae87950f8620a49fc913f0a7244c41dc82bd03ba0bcc27c81230d8e223a025c04b023e44ea025c0531e2e040c7d7810b225a000c079908d0346119489c80ed01a616cc025818d031e1ab482b9137046e249c26783b506be0dcc000800726ea44a2025c10f00a63c5c0818faf000603cc84681a3227246d43cb88290556012c1ef83e1226a44dc257911e855744e408780f3211a000c0d191b50f221d542d980531e2e040c7d7810b225a03b41558099064a12bc1f091368347068c0d0913102df4ddc808404b82063ebc00186c50d96033c732804121aa046c025410f81e6423400186c90d8a034c732815502464042029c0f3211a44e4069806b027e109480881a100a644ec2d981a90e9a1d443ca88290f66043c89b86ad1e5e3eba087d139099e1bd2029c0f3211a109480881a100d604fc02d8003227203b42b5913509a2043c083912d02de4d8cb209129042611140428081226e415c0928052888b000c03580f3211a15ac89a810f020e44b402d84252022068489c84d101da04fc0b793632c8244a436580d3088a44c449e913f06da260c63a444580d603cc846856b226a043c083912d2272134409f805b18461d1c0d44425800604849d4413f81e6000c36486c501a63994091930481e7000c36486c501ae034c73281091e2e03cc899813f024647745b885bf0a5e103e3c68556827f03cc89980cf01ae03549ab912d01a61ebc7d781091e2e000c36286cb08ca44e473295750e8e4dbc09f84af226e0f8408d8057006e3d8c10990d523f644a2192c00301aa033c1458293051e4354894820900b2554c144413f88ca55d43a487550076000c36286cb01da03540678e65131a418404c828b051e43540c691290412016410582892aa6103c192813e81e7033c06b80d526ae44b406987af1f5e042478b80030d8a1b2c232913901da399425980f3131a0a2c14990d5023601547b1820b07aa178487740f381a6035406b87af1f5e042478b80cf26ae44b400186c90d8a1b2c732812323ba16fc94d811b01e60a2c149828f21aa44a41048f63249608d414440f3a27212cc07943998abe0e6211bc0030d921b1436580d51cca0a2c14782368733270c89b4237ae5644a20d4cf1702df11949df411f800603e600b811b0c15))) (q (ReplayFast.packedGroup 6 0x4474b6f86c3248a44cc2448701002e00c48c3801b021e435412d8207225a44a434e828f1f5e01a484693450ebd043e2f195ff073d02d689c851f00060004732852f0a5644cc087854f016a12ac0928f17071e44d40a5814d1dce3c8409f816f22e2098a0b7c0010a3e44e4295852f2266043c05a84ab024a3c5c1c79135029a3b9c001854f029604fc32c95a6829b0f5c40393490ffe208ca2790d504b644b4080869d09e904fe09f977f1511052e32e841d284a546209fc61b1165049609080031cca03ec01f886f0e921d443ff8829115e0ffc202913507aa0f6489b808d0f760a7c2f1913f21aa0e6c3028f62821f0494255810e824b44e429791330242147c00180012d623c5c01f886f0e921ffc45783ff226a0f64091cbf1226d0486000845108d244d41c78f16816b14bc89991390006000452a8a6b096613fc7d78a71009e40cc05a410f8a5e44cc89c851f000600040879135071e2fc478b913708d200fc43784ad07b20482087c52f226644e4228810e824343743a4410f80060004522855b032212cc7d7804f2f4202d2082c0030b3e564c89e4103a82e415a06cca6f00cb5f5c5394031827604dc08e85308007000c89c400b89ce44da001c00b0006423480b88930cc20e4a005c00b2266040c08280e700ca3c5c8ee87ad1f5e000c84681050366415c0dc913d226a019481581032022043c89b81b7226200c406c80f900ba03d403f81212262415c3208e2b22510196001908d020a06dc89881b9227a06cc82b80e70206404402e8031001644cc7d780f500fe0004026825b00f6005c86a844f08f644d4090806502761044a2b89c1226e043e2578fd280cb010407a818d2f0601943509136820b040c8088031001644cc7d78003211a0004087913b23ba3c5c92d844f08f6048c89882d1078e0ecc0f781052631048e89a807d01f2017407a807f035a048c89e9639227e3c8476c934909bd048e89a80f500fe16b40908ee907b5048689f8f210d2e1182087c0310206404402e8faf01ea000c84680011cca043c898812103de4c640c3818d0b7e415c385913d0226048a090ce650002000c846800b226600c4087852f0242414c02941218062000c846810320223994000800b226601bc78b810f226206b402e8faf01ea07c40c681950e16415c0898121227a048e2698491068244dc31d9128824303d403f80010ad644d4268834122520b342da8f25227e44dc165932d2565043e16883c71f161c2a082c07d2acd016e08b860a806344b400591331f5e0004732801700b609a4026962504c61a7423d913500c213440819011020a04dc09d80310232105c82b814f034e2c1477a9128820b000c846800b22661f9c89d847b226a1344030869d00fa005c7d7818d032a415c0d38b052252081c2509493020a43e42558871018d04162f397490aba0414382833e820b49249398d9e8207000c120908c818f03d44ac809880b7000422796248017119c7d784b30086031c081800b00b6023489b83d907fe005c28f963c80b70b8c78b805b0966010c07a8003211a398c07c8ef31f1a1d243a893630b561d54414876310ca141c0c6828b0d2a4f9c9ac819d22622f84b6692588017031c78b8faf1006002a081c0c71e2e44b47d7857509661d5c40a882310ca4fe4147913f225219047559136818f0124000807b1f5e12cc02180f5018e096c86a85e3020644fc34b829f10464d24400885b1352101431991350a7e11f489d41038006423403e800100f6031c07c8faf04b643542f1801700d612cc0218e651cc658e489e81031002513c20283d70a3e44d423e839b2ecd040e25980f51046141496485ad0eea057207cc4d509a644fcb1c913c818f005c7d784b307e603d4001908d000244b4131869d018e415c0d980f90a0e20843aa8763031a07c4afa926481f3135426884cf09a644fc89a9137227a0f9c30b86350995031e34e807d096603d4001908d0002031c73593f90a1a141c89b913f0b5613342698a27227a44c47928d1705b206344cc9128818f12cc02180f51046208440087550ec6026c0c6828b051e44a409d85350a3e178420240038002000c78b877b2022055489d838f00de012489a913322720f5c22884d1002e03fc0799057022603e47d7818f0966019c3b180c7094604142d8875d125e44b44148e6a81f31dec80880031e2e01240008155227601bc8999139071e44d41eb8451002e03fc07990570226020426881a100ba006408280f902064d82082c77b2022000c78b800102aa44ec037913322720e3c89a83d704b64354a2782750ff9006600084ab016a0a2c081825b26da006486a912907f60ff40ff872a820744b4131869d093a0a84b92401984b64db486a9129008a178c0ff801881f3020489682630d3a127428382bd0572208489891292642081c150944924a503ce08c8137027a06340cb851f1f5e031e259928a813b44d489f8f2123e61a5c718406f88fe0134b88825b2c49014e00b813a8097005c09e400b8ea2508a001c06b03921dec982400181a6014c0008faf02061a0c0008faf02063c5c02d8107225a012c89e8053211a069489c85b10016134c001846501da034c04e912900de0a2c9df82ef0e8e1d343a891310f2a20a424d81df1102415c17390e4813b016c0d284d32c824d8c9df406f80023ebc0818f1700b6) (q (ReplayFast.packedGroup 6 0x1dcc41b85490a3e014a018c0010022002c0188eef0286445400a4031806200442e3801a80630004008800b089a51542988015827604e402a8c36800344e400080190a3e44d4008913b08b2134400d85ab00060a542a48705082e20d440280650871000602b8001012644e40188faf007601ac00a83df002244ec00d85ab000611ccaba87511052012c25584af226e023427185a300c2259434a806f0d2e44fa037c3df0b56000458c912d05a603acbcf8a1f0f82099a030c00109a6135489e913f0b2a31b461d404b8006004489d84732aea1d44414874d0f2a03bc005801b0b56141426984d5099e44f489f9137131202343519057225a1e8c07c908c8063004489d80032272012c78b80fb08e609e4018404b80ae0004079401580ae002c00d85ab0006000408881170232404482b81a7002a3ebc05991390096051c3b98829006201ec78b4031801644e400080b3002244ec00d85ab01f611cc018404b8006113c23d8f1701f6053200ac1172022046482b8003002a113c23d8f17265e55d200ac1172022046482b81a70222004489d801b0b56000c0a39333251a1e4c3a687a3211a496c78b84772ae90046030806f0096004489980570a5e0f7c9da96a90cba3e72008d13900960184000801b0016004478b8015099e048a037c01b0002002c0598ff500c201bc2a5852f28c901be000800b01663fd4abe813a80c3000400d800b00223c5c2d59135009644e481584d101f60054899852f00c212ac282809d1045018600a913301f6002c00d85ab000600043d296a91f5e0f84aba91370ea212bc761404b8036152c00cc00b00a50056005801b0b56000c0a5886f2792221a008d6b10a96014a005c01b0b56000c000818d00163ebc0278199032e423482b8081033e0044899913901fe076c3c9936310de3c5c00a913b071e04840259135202201841eb84d10226006200ac01b00163ebc0cc968e8023002c7d78199211a065c82b819f031a006c2d58003227203fc0ed879326c6004400a8f1720564efa00ad139002244d4268800b1f5e0664846801b0b56000c0c680ff000201bc89d85c708b20054092401180163ebc02780010022024e0798f168023002c7d78199211a065c82b819f003616ac001818d227203fc0ed879326c600449df4031895612fc1f68504802311d489c400b803606342d580932266002c78b8011211a44e401880ef000655d408d874d227a1e5406f40318b9217142b5902a8023002c0499133031a006c0ca9057021e3c5c2d59139034e00ec077800308ea00c4aba84ab095e1d1c3a89137283620a4b8f855f13825834266913f0d2e142a005c0932266063400d8003000201bc89d80d92272040c846819524b6415c227847b226a01f426882412022069c0898011251e203c15b97831e42002c80041038036024c899800100de58ca00ac1a1233600543c740f388f601ea049c09301b303d489c404bad62152c025409381261dec8084093831a024c3ac87632271024e0c6801b0b56000c9468795282e466c82b8195211900c6aba80ef1fd5006e049913b01b200c489c81030b664234082913d0372006c00080f3090d036689c8103012644ec2d9908d020a44f400d84e901b22c3200ac805265210d400a8146829b12ac25f9137099e08fa08dc0ff000600ecaba87490e9a1d543ca809925661e8c2558382821f09048084105812644ec89c85ad0207000c53540f3adc607dc8ab83648097045c024804a81b349c4530409d9e2e000c9e14093a27200c4227801b00060004049908d01fe041489980d91e2e0e3c0249135002e0f5c03e813b2dea03cc0c6811b023a045c82b8ff92022043c89e814d03b20edc2ab86f70f1a02742cf91ab1e1e040a0a6c40f0709006607f80032336019c3cb8faf10520064282410f81fe16c424b878f2335036608780d88297000425584b301663eba087c003020a44cc437874d0f2a1d1c994908d01fe06347588faf032e415c0cf81db0b6244f49d594172021041684681052022005c02d4105806211e489a847f0b063c5a081c8172261036600d8052812744e4018844f0036000c00080d92266015c23f84791e2e44d40818243027207e489e81112022024ca19410380fa44e478b80fb226a000c0c68199032a3ebc82b803b2aea1d1c3a4941b0eaa026495984ab226e0f844c382270c16016c0889011034e125c0b6971722790366018844f0036000406c8f17071e44d400b83d709a204ec0c681991f5e010c2598763018e05343ab8ee71002100206cc003000221bc3a3932901b207c40da81b30206404206cc003031a06647588fae816b283c9e840318062006c8cf913a8063155400dc003227202d489d801b08e2292406c913500620f7c89c80b52276006c2d68737227900c60828f17227202d489d801b01b244d489991150062000c4378751105213dc091410580360004b5840d9816a44ec89c8459052a006e03e80b5227644e400180010036043c20b814b08f6041406c844102de16cc2d6908d227a06e40fb8b0d0de65a8a0b7ca7b15021894baa935c81b3000c06c4105a4e21c0c08281bd0619052e05a91390006295453584ff14e249cca1d80d8824b4eac808410fa27644e40019133222a12042d19137095a295c018c5b30b5a4234953913c803701f405a913b2272000c73287d90822) (ReplayFast.packedGroup 6 0x233cb6a82192a66168c13684b5053f0a7c30f8c34853f06d43da861f247a331a148c695173e05344c040259b0a09fc0128289173e09fc00b8bc51e263002012c91b1b0a0a446d68d850c3e00946d442998c3e36a2148c0bb0c32366c012c6f30d0a5d4425a8723004a0e841064289802e2eca13fc27f05121bbc37f8cb9002e2ecc37794d91a9629a437783111af50a2600b95b7173109feae9829484f30a3c14990e084eb09d414882931cf109d6729828f1ca9099e46190e9052243b2125c3cf0ed5090ead1813a8463428419e95d0840711bc14a41d783ae467434e91ea83af1a5c34c919682671b440fc412d825a0e9407540c59ab202ec6ae94690c32356a061c02b014216ac9d840c18c3a0a52041d591051102061d08391050252cca2c80a306f206fc09a407f84060a52007c4c103360464305400d84f221d40998081001a003c923861f0c56269c03f8083018226bc468973b291a02cc4fd40c18182020c03f964711d503060eb800f04f2020ca31821900fe00340408895070e525433186992c32438c13a408380fe003409981d7001e09e430f89a70c4a020444a88df135e5b2ca6a89d280ff003409981d7001e09e430f89a70c4a1fc4174961f07760dfc03f80cd13a501fe09981d704f21fc4007800d05d20eec1bf961f00fe020c7ff87b50c3e269c0da80cd0485003e00681d7002e23b400789232c8e254c466400f801a1894099400d922e09e444a813303ae0edc37b8231070e5254331800d0bea17e412596d50fc615a4000400d84f221d40eb8133248e1fc43ea800f001a031406080c30cde218c999936728120d2c13f8146849704cc13c87d50c3617e4abb8298846304cc11889a70c36099c125976113a5092eb23829f04965d84475429faec2090a125c24b28c5099e0998231134e186c00b89cf1776591ca3188e7049708641254231826609e43ea826713be005cba88bbb047608c2133c0810c9e3d3caf188eb0486099caa089d28533005c47d41d78266253c05d81d71341092e03f80830495075e099894f002e02ec14c81d7122d0a6647d9463043208b446581330da201fc041829884f31cec0994275802e232a133c07f010655ea125c781292d090e00b8908826704cc4d8423f8f763c8211bd06705020cb41bc83a9027104ce00b86d9096e1c2a040c017126a23cc04080831f4900ae05d802b2aa204cc65d41b1802e2e1a099d4ad147100ae0508237005606c411f8b0b184e2864099854503aa2dbcb3f8931248508fe0158237047e1e0c3128b4a847f1b9c050802b0dba04cc312940126ba3ecc5dd41b1805608dc0d8971b163906c611b81b11616309cade8a1910ea1514941861b258e18946188c2b2c1625f20d8c2370da21b9cade87070c361f549f9402b805608dc30d8625036205fc59b86551a66304469a80172bc63d3c5d08d392a9231ba0d8c6250c3608fc11b824318e2354c60b8b3b0c9e0e0400b81b11751090e11f86f70da20fec1218707117a1f8460c8537200a4904ae58d8884870fec16b88bc847f08fc1fd86f7048622f429b90051e9e3622121c23713f622f211fc2371aa2354c7a78b3a846f005c30d8625047e090cbaa82368487547c615423f8c4a186c5dd9755177108dea8f8c2c844f282c9438a2a84272aec5da4209854a0de208fd25b023e01ea0fcc7070fa207e4a4b978c806f00dcaaf81368407348cb138f5a83ff3cb494941fb9f12595205bc1f7016d0496092856483f35fc431283e483ef0e540f8c2a71b2107b61fc97712ef104fe09f8a8d150a18946cd41e58b3210c4b53414385a60fc200ac1190286065400a41df891e3e420edc2b903fe4ad20ecc31b26561cba0ebc6d11e2506d6a3192b9297906c636b839704e21c1c17182190fc22f7415740938b9e024a07ad2c9112a1fc444487d7070e54241de82ed01e906b63d8852483574e643cc41a987e640e20d3d04f0e5d068e1f185f28343069cb8f418f802e57d20c4c599049505be36d980281eb0c6ca4a88dd29e24ab427081a522e902f6101865a813b1bc432889c90139024e3788fdb0bdd018634286f328ce024a02bd4c70bb24222005c00b0b2609ca005d69f2842164c00581e9032a5bc42bd86c300ae0624030400b802e164c5d38e090b2605bc36185770f7603d400b8ba7001602f41ae813b0a96060eb30829482df005c1e0813a81eb26fc029406781ea019a05ed4210b2602f4b4f81e52cae07b4075868d0e4d053630f86231a1102f6b4f80e70b2625340f584a50179052e3db8d94827304d468a4125a7322132091c6d711150486b7f9510823b1bc4b94411b88c60a52087d6750bd903661d68295120a0362082c3c90ad1040e0f681e5025a45ac07540f9836e345cb7189bc81e7011c83f40df9f0641fa06cc3af23fa118c7a84093825a024a059c65106e24f32027c04f0232065c09b409d8b9e17ac3d695348127173c32882e1263a17b2042c035004608e2037d78d03ad01961c3905080c3400402bc59313560b7c3924055a2c617ec913404b81aa0b4c9f1403188d20a5200dc47505290066b42859e80230a4c15f869913c5000e04284cf095a49a2000c01b0022000480882410b9100060018011000204742988018800700048998011227611ac001400b8092005c09b40038062415c008913b0016006c2d58003282e))))) (q (q (q (ReplayFast.packedGroup 6 0x168439441298ca608a2056c12302ee0224bb086d1002e0d1c0948219015a0df434293d70db607e2056c1290112048c0bb817b013e04bcbd293cd0db64d4c1b9817c804b0204bb0870d004a342430f93cd015a30240d48d12825f02040159761024602a400b853504720cac14c81328253048c0bd808100565d84a318129025a2e7c0978133afc20384460412d805618ac6248dab1b7a35a469f90388253005c040802b2ec2048ca31808902ee0d1c37b837d0d0a03840f694b52f1902a6140865501520acc87b8305045604a4293808d046d04a6140865501520acc11590f7060a022409440a9810e028c0548237025305dc0b981388247020401582db013e591ca318225024604a4c2a822282530b84bec41238432040e040801705ae09c420140e18dee0384446861f1b79038637b853703d902f69218bba816714ec4ee4081810202cc03081cf2c8e07da059c0810166189400b8bbb175630b2059c91b080d0206059809f133a002c03086791ed2247c32780810e4208bc2cc9195095207a48bd86a68167028420387b7017a038408180172a822eec2e88651012a086436893cd0c3e02cc1f98b03174a015c55241038142025410c801700c21b445808b8d15462e8c92b82e305d2258c5dd40e181c2040c04a82190b9a028461440e18142025410c86d101c2426c60d40e180c2025410c80bd00161b44aa093cd016605f4136870711121ee40da85fd0c3e307a00ec02d003a5e7411c40bd813e02f47b4891f0cf2062439040bdac8e005c03086f7039e07b4bc69585027d027e05e809f002e1bcc07095411776187c0d240e1817a027c37980172ec25e3205ec0bd013f027c37980e1034a186c2ee4103a8c60864a16409f813e03863288362813f1bbc04f800b264a1bcc6cd86e1185e0a8c6ca40cdaa6602b6be1814d0c5635ba04fc0ad013e005c3778bb11cf902b606680ad01c21bbc61740e1817a1bbc04f8d5501c20c6c9fa40cd817a1bbc04f9325019a355407085211062048a070cd3707e60fec9e68d94819b1bbc99280bd0de6366c3708c2f0546052a05ec6ef0bfd02b636086c31f421c64820409f8dde2982048c17f1a6d020e194806c80e708fc46740639186099c7cf8fc280c30184328930100c3018405d8c2880c31b9c05d82e701760184af397ba80c302ec04880610106018c45880bd0d0a1a2c34680ad013e01cc066409f80c2020c04880bb00c622c405e8685015a1a34345870d089e0094b8d80e12ed2027a070c973019b43fca9840bd802e181c05e409f802e33c404f978d1ffa0a7205ec063116202f404a821901c2005c09940bd80c6024403980bb1162020c030865304fa0dec05685c921fe1704b2b83632cb102b600b870d089e0094299854b013e501c41987d129565e3204fc6f703d9018e00b80bb0122018c2a997e12bfe2edc7938c7880c70244041806100c602ec0f840918742033404f83a12ac6018400b80bb2fc20244ba792cb2a9e0c3c17e86c50d825d7407594a1254a02b4143818506d20252048c103013e0e84030801709e60254ae88259049e02f416081850122165ca5c410381760b9a04fc3a1087d020e041809f0dee5c6204fc0830dee258c68c40838d0a020c3798061013e1c8a041c12922d61bcc34289372c06229c081808307a6093c4b6809481070be41848082825301840948061019a027e1d0837b19e1020e2cc904c80c3020c1768581045a018400580170176579caff92c710ea21ec3e4884f0426089ca5592ed1545020e176800b010616740308017090a02ecaff812d2fb1020e176829f062a08b4030800b002e033c06a81e7061e0f3c38f80bb2bce0bbc38e87090caa57fc96388750f92206417980830ae205e49c7864d013e0d1a041c655002e15f431c851301061932179c48b1e32066c04794ab04262e8c7148bba85df0bb40f38017061e0f3c38f822d001639bc38586bb0c8a191c78c96492b9e494a14fc59d0b36002c14f849f0ca64f5c34694cf126603aa176c0bb00c2002c139857e85cf57fc460422d80c2002c1d0899b045a1a140fb422d874202ec030800b1336005c391829f0de65b1c04a978d07ca0864aff912e80c3518c11682e700c2002cbe6406180c25f62173d4630db60b9c9f7911485cf002c37b973b0ab50b962dc95de85bf069416cc72d12210b3683281a480ab01542fc85f722a10abe5da97af11821504531973b1735069600b8bb92aaa30aa07ed49511ba13841c3831b0ff21f443a183bb077a525c95680fd034a0aba0b7c245065a05ba049c257012503d62b294372855003600680f48597003498b42c3801a308a15cc00d08650ade0068734855f00348ba42ab801a4dca153c00d10a10a96006933085432e545ce429f8cfa4f5a14cd75b0e120bea13fc1651e1907962c28c26818b26747d68081a85207949ff40259b0a009404040bdaeba4052040d7611b01009601296471b0a009413f8081017a361431281cf053102f60158d7c81030204144971b2c8e57c405d80c518fe29da040c6950742558c1d08081135e02f213fcd8504fe360a012cd8504fe00946c142918ba24f34a9989c0804b36140128289168a0a44150829f0c4a1a1414c429fa8c608642e893cd0d0a54cc0be826d053d0a8631282a1198a30cc174861f1b525d4411d85e5105e55da150d4630ba2) (q (ReplayFast.packedGroup 6 0x378402c8e051bd203f615f933681771b7c6ff869d177604042fa823b0db61b742278129020a0094b0e80bb0c5a31246ea885b258e1efc439887d249a1f4c07e9577057a0bd205dc0bb0ed637c2082ce01089e37fc34e80030db61b6438486df0c62374c42b88051be2093c6f481052c2e11e415a8df912f65c346fe41298db21b7419f410d8d761b7438480250cae4c7a082cde90bc637da081c00304ea3844705828d1c1d02f6001826480cf17ec6cd40478db61b6436e86df14e6007e2f897688007000c36c86dd0206011c14a801f00ce13ac7f981291bed011e0338003003e54f401196e0803f041408180030db61aec35c86d90c26346418380bd1bf23a9c12d8047003d02f60018103052a116c05e8dfe820b040c08240678206019c082c25504a637c2033c10500061b6c36c870900ce05d468c4067820a019c00182950db61b6468c895b060e366c3148b56820b53d438486bb00062fc432241038206000c3848bf1021a04147ce410d8db61b7400184230219040e36e8003052a1b6423b84630ab23aa2033c003052a1b6c35d86b90dba1b7c1458067010a096ca7c824d2a7e1124081412988d61564700410d80060a5436c86dd0a7a15642378ea48207040ca0f8df8820711542318df680cf043403380bd84be3a5a033c10d00ce02f40018295020637fc091c4631d4d043603380bd0516000c14a804712aa040e00182950db21b744ab833a808f000c384804702062fc4082c9570985040e12f8e91000603fe22d8294817b000c14a86db0dba1c2470c80bd1c2a108c7ce84c71c2e0f8422e8429009a378205ec0030167119c14a4067811e000c14a86db0dba1c24033801f1f3a108c05e80cd016637da066c46f0187119c6ff40bd8db61b740018709011e019c00f8f9d08460a5436c825f1d1e11ac23385591d65007e14a86db0dba1c24753846708ea3a8400f8df880cf000c14a8463011e000c14a86db0dba1c2422a845b1d4637fc00fc423003e108402682fe8007000c04587090d760234325404b817a0412001c6dd0dbe04ec081804b04be030c22786d90dba1c2436f818d021a379c00191b11bc605547008119032e155c3058de1099616ac6fb84831bfe17140338993099e37f2001c04b04be094c0868deb00be040c6f382591bd2030c22786db0d761ae436c86dd0dbe1af46f2819b292603340cf81071bc6055470085570b5603fc6ff85c50b02048c309860f073a11e416991ab1bee03ac6fa85e31f560d141638c1b1866000c49741239cb637e4087c5fb034903fe07f8dfe821b040c025825904a6113c0868e351c6e033470e810f01f63922087c1fd0db2161c3a39323047a38fc1e18568821b040c02580c302b2054c07b818d04b2113c36c86dd0dbe03347178e1f0aae161c2d587490e9a1d543ca810d0232065c3058e071c4e1d8c716410d81ee063436c8e1b033e0774085c3b70ad1033636e86df23620b52061c6dd0db229cc01286df0db61b3c2f8976922de2a2a025c1030db2113c36d8e3b009606740668df101ee02f453993bf0e9a1e540618a6c817b1b7436f80bd0376045c12140cd8d761ae412a8001019a3a442fd86130349033636c86dd08fa604c74c404b8db2040c025810d020a042c12a80010246366c08780cc8247040c025810d020a1b6c35d87092cf231842e581f6821b1b6c36c813f06260bda025c1030db238ec22786dd009637c408280f714e64ef4012874d02a2565407087951c4606348cd8edb1181012e02586bb0d720954af68c60820b054405e4103820a040c08641158db61b6405b410f8bf617e474884eb1d39033606680ea82071ae435e80e7037206cc0fd8e9b0af203840f18102821b1aec38496790db2043436d86b901d6172c4e480b6820b1b6408241038db61b6453e802b0b1d02f605e8e2281c31b7436f813a80971aec35c80e90095033635d87092cf102f66f881531c7502ce23a8ea2815b542c3c4939081574b24383889501f9027e369851a81230a845da40818dae581c0064057835e0a92012c02500ae02ac04080912ec2027a048c05701565d8437b8090813f02846de861f1b750246a0e81ec80af518c10c809100ae040a048c0ab012255e44604091af6e4f3202bc057050e009404f85d12a8e3bfc112809480af1bdc040829b0ba2027c328979d0db602ac02b96d5022a1a2c08785eb07de0fccaa985d30d9a40d428797ab052246cc9638875105a14840664057a8c6086400b80ab0536015c04086f72366490c05e861f055d015e05585d3004a0a0437b80810ca217443689463043217aca9983f3118227ec04880570b5d02ae04f842b0d0a233c0558bf1254102ae17086510d0a202c030929d291a2274103834d083605bc20540a986565cb2012c0ab01025d8409180a9013e005c0568219003a4aa421586db0ba2194411980e1025200cc7b3812d07be12d401280b30c5602f2096d3cd085504a604f8123002e02a4056801d08561b6c2e8964f2f49038611a9553206902b6a31842a815702b4055823328c502ae055812302e605ec04097610da2027c0968b9f259221d407082730b42110413b40e180565f8407092c6815702b40118123010202a404f9447015610548af40ab825202ac01080610dee01242b48133025e1a141fa4133a31e13bc1fa412f8ca6132424c817302f6) (ReplayFast.packedGroup 6 0xf600f86bb0d725ab200fc007007a097401f801f007a001c00186db0db21c240258257008e3a2472f805908f61aac7598ea50d3a178c6e940599ce61aec35c86d91d52184c03340478dba1b642ab803d007e1b7c36e813b00b2011c2e2404b8a6600fc00380030db21b7438486df00960ad409d907f00f22984b1d81e3020616d42e0404b8a6600fc36c86dd0dbe04ec03480470b86298201fc03f000e1b7436f80df01c100fe92d8006803f00f401f81c900961b74012800700d61b6c36f85f1003e2a2c626815d0ef254ba02cc0070fce001c00186db0d761ae436c870908fa1aac1c680b68097420401e801f8db61b7436f801e807f00fc36e86df0276011e01e8007000614e4125403f8b8a1b6436e8557007a171401f80030db61c247448eb31c961aac34e81291b7900f636c86dd007a155c74c803f8db21b74530403d800e1b6c36e8e97007a0a54233845b1d1e5dec748403d889e000c73f8e97020200f42d580070db61b6434e803f08fa11fc7488e8f09a23bac2858001104609449a48e571dce178c2fa810d1ba500fe0018e7f1d2e1a7403e803d000e1b6438485c921fe3a642e081090b6a46ac1e58e8d20b23e041b59074800f001c01ec0032f2100ae34c83a6800f00f402f800700b2025c01586d90dba1b7c04d869d1ce2392495181171c5a21ac1a1834902a629cc50580471ef500f608a803d00be016405785f50096000cbc586db0dba1b7c09d8231031a066414580bd1c3100f6003869d012d001e001802b04d2028c36c86df1776000c02c978b015e025c01586db0dba00f415d876b076e0f3c17a80a706fe1efc18d936326ce161c0388007007e5e1ca4b86ed0f8e1f4c1a793c11c6a3904a49813b046203444c7403d80065e2c738876b1c6e000c1db83cf2f2600f4038874f0ea21f0c41482f5212622040658e771cea142c8d5871f0b56562201ec6db0dba1b7c01c803f007600f47348e0d1ca204f409d804f04625cdc26d40a380060164bc580af012e00ac02f80a3076e0f140618e67057a0bd43df9363284602ea061c2bb05ea1efc9b19367284601c400386dd0dbe04ec12081991c0e08f470940bb8dba1b7c05d8e0c817b00ec93f942281471b642b4805f800600ac1344059817a01646fb8097005637ac15d805f1bfe040405786dd0dbe524c09d818d0186380c0518e0509aa031c25584ad096637f46f08b3d0c2e56840cc855f1bca044408b8ed51571028e05e86dd0db2028c19f8e00814702bc6ff802b1bd6017c04b82bb00b237dc05e86dd0dbe04ec0618e03031a37c400186db0db21c241328557046216ac2df828b28b6028c6f38761091a37d2063cdf1017a025c0158deb057637fc08080af0a0e209c3e182f5076e1daa061c18d09a60ae46f381991bc212cc02180c6817b025c34e8dfe80b337fc04b869d012e026c02c80bd1bc2030c0158deb057637fc08080af0db61b7417887c51052033411080fb095612bc26d96a11bf903ee0018709017a02bc6ff80970202026c6f08059018600ac6f582bb05e21f1441480cd05625b6c9fc84cf1c0a19046fe40cd8db21b7c36d86dd281e2d045b184ab283a1432061c6db05160a3c29a8dec817b02f46ff897b1bfa133c04d8097005637ac15d8101015e1b6c36e869d2db60bc425587bf131e4d241ef8df90bf65c3205ec97b0136016436d87090dbe0a2c10040af8056000c132844f0db61b7405780bd1bee37fca7c83df08b637e205ec0c3015f11d405780cd1d4502ee0cc813a815f11d422781230db61b7401580032afe4ed204dc02b0179025e0018e871bde5e2c015809704ca1b7436c8a73004a1b7c50580031cfe1b6c10c85f12b2a5da430a4097812e1d243aa80030db61b7436f94930276063404d8e1100761d8c04c8e810956606204dc6dd0dbe04ec00195a10332045c71c81531c41025e00186db0dba1b7c7798e81012e161ca118e551c2239fc1189493027602bcc0c409780063bcc74086db0dba1c24227845d08463a0c4ab8f9c809700ac0018dff1ce23a1c72e978b19b65e22015c1150096000c015824f1cfd012e0258003005637bc74384750bea3954597874f04d62174096404b800600ac6f78e8708ea0a5407d85f50db21b7438486971d1618247418483090e1344299804b049e19ac72a8b2f007a1d1c3a486f9100a1d543cd8e8510ce25ec1ee8e11056a1904081821f043a026c04b8625216e0d62025c0031cfe00ae2fa80bb00561a6434e8eb70c123a9c23182950906000cbc586db020a00f42c386f90e923abc3aa83e112f6386483084ab130d00ae05d85f501fa113c02582bf0056093c09680032f1617d442b87ed100a1d4403885870012041473088670c123962015c04b057e17d405d80fd089e092474b802b1d3a215c3f68609100a1d447488b250012219a025c5f5017603f412382490dbe000cbc586db021609ac015885b0f7e0bc4145814e8057113c03e85f50d721b6436e87090c5a18c401280a1005627240c690010b56402c71d804b3026160450888911529042e22780032f161b64085812d8c6218b4094c6df0be1042e42d87bf02160bd2082ce5d049e3a5a07ec6db0dba0a54066846308ea3a9c75193b50c12108c4ab80591d6e12ac70c80fd1cb902ee36d86dd1bfe1a7405d8295019a116c6fb8df90846255c9da86090956))) (q (ReplayFast.packedGroup 6 0x62a015c5790055037e2bd802a81b715f401540cd893e00aa05ec4a70055028e0c0802a812f05ec015405789ba015a04ac00303bd004602080108117000c33d407180e2022c7dd828d1f8d022e13c8336810f0fdc14a4085890222a414a406d817a01b2038d0e11f460a3c879406f89f60a52031c9770055001e003862e80c3001c6174013977a001e0038061010a246c0098c28804b59f4015401d8a2600aa003c097007e025404280a300ca001c0308085002e025437b801d00c62dfc5dd8071004a09140374071810a005c58086d119ed018e04a8085000e1b4444492b9295500760308082800f018404a8065003a001c041401d80c2005c04286f70116021c470801d01b60d740314007812a021400b8bb7012a03340328085089e1b4444492c90fae2254003807101be0ba45ad869103ed037e04a80851b2501c6030808500e253c4a4a831b01021ea4956400780c2021404a86d1019a019496487f10a960e5c1bf8d9301be365cb0f800681bf559c4cb828528e9018604b8061012b5cec066406181be018404a80cc80c3033404b81e100c1025600b974b0bb60252030c0612b2a230404295fe81bf5c6c066c91b010a101a058d387016103162bb802a8177515c015408580ca0742007d2c90e0e09c43f887e10d6d002e8ea91cf0ac641aa001c9750aa20a54007800b0a12003c9e6803f12ea1544001800b017616342cb8737002e2fc404280cd215102ee001800b001e25d42a882950a1216343c682532ea1002e00185970b3225d42a880510016050c630400b801625d42a8878d0006163412b9750801725d42998551052a003c7c1878d04ba02ec2a6803f001600ac00b80c501be2bfc5a58b4916761884a7781a71625037eaa08b48818b189c30e8b4b0d5219fc0d240bb8176119c094845b025d02ee05d8455234e444c1498fe681773fb48d68293222d003e4ba8551001e153418e8422801f00fc06280d5001e0d4405d800f12ea154414a803f0ca6132c26193791da1003e06289750a9a154400185bf0b2e0a5400b800f01be14242c698050241003e4ba80030b7e005c007809a818b25d42a6855104de000c2df85970b32005c07580c50266003c9e841338ca64ba2062c9750a9a014a001c003279a000c3c689750dde5504392803f0b8a4d643f3860304ca17a404d400392ea5ad437787250a9a15443c68003133a25bcc1b80c508460ce4028900b0269000e377872512ea15442a6803f001604cc2e293590fce04e4ba28002827355fc13281a301e104ce4ba94dd0a9a005c09c85c503d258f4099413992ea1bbc2a881392e8a0efa09cc78d0dde1c9419c8135a4ea1712099c48f026904be88782931fc504b677885631eb104a622d91a2819b1bbc09080cd06da099491f92c08247142414a41218dde005c0804115843606b2086c6270529020e0d8955517dd000e00180828217000c213410580064c52081c00302410406001852281fb000c68840fb8006403a078c00304150386001972a81a3000c9fb40cd8006437a065c0030975031e001938e8187000cb2740bd8006083a05dc003097902de001930a8163000c36640af875a241416f40a7a9b630a2051d5ff2605028627480188137000c38540979236025c3148294812f30a4373829530562302038c003000e441c62440698ca217544ea40678c420a52032c003220d017e2a1829480b31b5caed404b80064f5a023c4fd052900fe0019644807b000c92a402b85125554612401f8a661ad2009c013014232f2009c01f002600ac2fa861f08ae5fba015c09504321bdc00b801f0bea1b44015909b00dd00aebb0801380260284368802b0026007c2fa86f706a6028400986e7002e2f3418d803d10ea491c29993411b825b14545403d802602849af8bcc803f004c050801f1b2d00ae04a8219002e426c5e64025802e2f3200fc1a5002e5d4400f86530caa0254102814e803f069496b84b5004a02845f8801f002e1b9c5db8d870636347a00fc00b003e168a009c017008e1bdc015864f00260b8c01f804b04763f2c331803d1ec1012e18d82e3070e511444b403f8142011c00b802b00260b8c2d28bc880271a541c380a10dce4154032961f0fe621dc3eb924700260b24abb8bb6802713841c386e70cde218c999936710b618b42a3803f035e051c009832328124ab201fc34b069e0c84a04402b8da254241c3802b0142005c01f40478bea0e1c37386f7002e011c032961f0cc61fcc3eb85f92aee0854037404785c6005c30f80a10a0200fe5768bbb2a422a1a01ec2190961007e20880b1031d001e5fa8007002e2dcc00f837f2a460dda00fcbf5063e2c42003cb11000e005c5b9400782f630cc0af818d05d21a543718921124a1b4431582952592220c45088c92102225441c837f07160e24299800704da0a1c14b80f1003e5fa43a085370a2215b4165401f82620292003d52306e9000e01f8003008e14cc36c86dd0dbe04ecb1e8481000e110401e981320022982003c003008e14cc01f86dd09021b7ca4986d914c2396c2e04003800e00fc00f847b29ea000c38486a5008e1b6436e833f29d2256c12b81d6808f007c00187090d4a007c00386db0d761ae436c804700963a6412b860f016d012e00f800708fa53d408a40478db21b742ac801f000e1b6c35d86b90db2346430782571d31) (q (ReplayFast.packedGroup 6 0x56c48f491df000a0d9cb8e816d20dd010e00884870906005c01c805b204900ee12090ac8073004c0c68011090e153c00b8f4302a642b40cc94932d6e3f5425580ef00763fac0ef40118026005c008803900f64094021870500f211fc2a7847d0f1a014c8e896f52b2247640c683d702220464837808f1faa02d402280ed04a200042fd80eb0bc202dc0a740ed802641bc1eb818d0f1a1c1488082630bc603ac2fa85f723d60b7434990d709ce05f401240eb800e216442b9321100a068421d8128808b0f5c12d8255220200042f180450bf60aac42b8006811f023c0098011002e00e4021854f210902661d689052389010e0098017009200e4021854d2dea017609d8119023d010e00980171f063f5401c801100f6155429791d1008614ac02496e1232e5ac407680d701a60144812805d215a1e342d3813523d24764949844b03fe2fc401986f1016206340a68ecf23be05f4075809909b20dbc3a982c3238901ee00b80390026045cb7a854f15d1015e06996b08073004485691e702aa1dec81240118026042400887052d61004600581f30332004c0848fd5002200e4021804100f64744880847f08f6094438191d9021e0002008c01300163f54b7b902500ba3e440db91c5037247a44f081092d06514c837819d03e6063404a80570002094412a9101232e5a2c0bf941900220af44cc89e30ea647ac8bc8695054e114c304864103e9015e009927300165bdc8128f91036e47141a282c713c20424b41945320de044c0dc91e90fce474408e910104b64c6cb45847d00ae476208ec345056e0f541eb975723b102f6035877b2cc5024600580bc8053589cbc2402380462efc0058013141602b40e68029000607cc08e812500261bf40018bb502ea02447238fdc82eb004c0018bb52a722f2c3698fdc824b002c0098003176a00a405681f3023a1bf4ab78a0b039a04cc809884d1c8e4b2208ec08302ea2eea041d5d3002500a60119761177d008e0098125004615349a080130016008c2a68125023a44740418bbb034a2edc0148b6e80470494011800b176a020c0e981772a822edc1678b6e82ef2ed45dd8fbd2ade16f442695bd176e54e40ba415f8016583c0dc812e824b057c01181250016004c2a685c9116a042403f4125804604920afc01300460474092c00b176a55bc5d0806f058a214c3fc800b0106542c5b740ad8016020a011c00b0106159c0118017176a02b42c09472815b0c9c5054023a99a16042c280bb02be02b200fcff317e24a4c01183e92522065c062400b80260d6c0058017003e04ea079c78d0025007e00992f10026007c0f2817701e6012c0e481ed22ae14cc0928d3883cb05dc07981eb1b1d05de07981eb03da05dc0f0d555184d05de00987330c7e007c0bb80f303d6012c0f391570a6607842c081f083c3004c0fc817701e61ccc00f81eb0096079c8ab853303ca07c48f486e903c10796009817701e607ac0f281f683f3004c399801f02ee03cc0f5804b03ce455c29986eb03e216042c281f7812e00aeace802a83e307242db917f10960dfc926948701ca47a40f0c4ff1a6503960728367012e0ddc36580da803f002c4588d530026007c0f6417783da55548678bda81e703cc8ad804b2ada244a079c3d30606004c0f8817700161ccc025801701e6078495183f483e30f341e982d100261e349bf41ed9162004c00b8bbb28d2069400b861912362eda0f0c017001656420efc0ef2b610776399801283af075c54380c11519075e086832e81f32cdc037804716a1002e009835b03ae0f4c00991570a9e0c3cb58801301f20d6ca34800b22ae153c1ab860107ea4f4432885da83af004c1ad94690016455c2a79415252a0746225925b030503e6009946906b6002ca0a830322b603e4719419797e24a4c0968033032d002e009835b0015062e00d80b301fe3d5a096c1a7025a0744101818b1ded074690c856320f504b600d80b30259069e0d3801b01663d7a005c04b00264b7c09883630e661e348ab854f00160f341e996e10552066c3de843d0305002e00981d10f1a455c2a7941524b6002a0d3d21d04063dd2005c1a706ce004c2a7818317e20654005803083a3004c1ad801322ae153c399956d118e073eb1381828377067c0dd41c5812e0dda00fc01f22ad06c60d88a748377006c8ec41b5832a07ca0d9cd87184e363c0148d8a8363161453541af9fe2068ca1881c081032c3c0408b54835b49cc00941a9838a04ba0d3c01d032a079c05d80db01cb0394792412986ce47a2072c0e525c5033606684c6801f1b5c0074127824e04a20d1c1c127d60d9a018c52b032a05f4062400b801600c42c8419f823603fc7a1416b8d921b1430784eb02d5017e02f8148832f06ccb89418fa04a479c0ab81551e86496c856418b9ed6158c7ba41898e421c94331837f0ced02f6aaf80a9812e007406d80a9026202f4a52417d82fa477a0c2c09701bd018608c97128027005c0309555002506060c090c502363c1a0c0c0ff00363c0a0bfcfd5232e0a4c880417da3d2158c837417b9eaa046c9004179802e027c505417580ce06920b7c1a5018230a20aec5590cea4b7a0acc1b90381053600e80c4800f113c003414b889e10da0a3c459052904fe23682948273117c14a413588aa0a52099c503052904be2af85a88253157c28e40eb8abe) (ReplayFast.packedGroup 6 0x14cc0398bb50d6207646134053802e028418085330bea01e400b805300e501e603c92e081bf000404e8032817f02d42eb81408103004405d4053976a0204aaa805281032ed436a80bf01be02045a840df81be52246e440dfa8564d7c3f840bf9882571c58740ab8d1e13a407b4069800601a2039c0bf01423532034c1a301d90026056800902720c2a01acbf10f5a00be09680de80031dec05681dd034a03cc00b8001177e555461840018002550400b802f185a2eec01a866300d201ca01ac31b070e54ec7b08333112d00be01781290002550401a80671b1500be0009541006a06b429980a1005e02ac6a68d8b184e0bac44a9426815700040d680a12a8202ac52f8c171aa60754a1a40ab8002550400b813b015629c209dc02f0276488c50c413b8dae581a017c017000206b405086e92a822eec2b38ba90cca0e1c017405d836602b2000c13b015a054400b8035000255545da400180ba054400b8001060257320a8c01716de000401a8c272446305a09dca1902f229b2000c001027606b405081dd03ad04ee0008a6d0002005c5058eb929a227f2000c1ad0142077401a8001024a0742000c1dd035a028409d83eb00020574059815082bb06b405080fe82a306b429791cc8277005c0d680a121e226cc059800080bb03cc02e40cd8016194c06641298266000202ec05d025203046cb405d802e03cc5df80f314ea02b401a81ad0142005c0798c311aae363c18d940300ba56cc362837f02da071409d412983ba0692055cc2d06622eea006ca71001a286203cc301015613fc094864300f2282c0068648825313fc1808ba11a7204a49118c0e8253003405640ab977636846168301015602b201ac017035a011409d8035025205740d680bf006a05440c180bf15c9054601a81ad000207a40ae80bf0316112c22380e92c4a054404d4035835a02fc0ae83eb1f06011400b907f03d20004059803482bb06b402280bf02b900d603581ad017e03fc01a4129835a011405f815d039d018e0b281a8806b47344638f3e805b04a40034005800a2de40314021806a00b401081ca833b13a461d86670a2a14c2005c00b035d004ea8780128007000c00941218242004a0a1c143002502be00580ae8333002c13f419780165a0a01bc00b006d025600580950025027604e801281b3002c06c408b8026002c045419580161a04009418f8bbe004a0c6c00b2771061e005845282ff002c1d8417d891e004a0bbc00b048905d6005835482cb002c0b24171801609820b6c00b120905a6c1b801282c7002cb0741598016061a0abc4b900250556a93801282a3002c7c5414f801613120a5c00b0edd051600589cc827f002c4e5413dae52004a09cc00b13d104a6005962c824b002c4f0411da9b2004a08bd5af0025044e005955e8223550c009410f8016446207bd4dd002503bea40801281db4a6400940eb92ea004a072c6fd002503269588012818b4b0400940bf8aa2004a05ed2bf002502de37d8012816b1bc400940a38dde004a050c54f002502660058cb0812f002c1d6409380160c5a047c00b075501f600581ee80f7002c0f94079801628da03bc00b171d018e0058b9280bb4b7c009405b80162ca2029c00b17e501162a680128087002c632403b9e36368201ccd970b0a361a019d159002500c602082930f424d9c3cd87bf043e04343cf402baaaa1ad450b4025802609740494015ab6a16f2008c00b0369001e005827a800b002c5b48b6a800300440098001000a1c143c68007012e0052008c01300161e3404c40018026000400287050f1a001c01540018026002c00880050e0a1e3400380170002282c78685a7238a06740df81c320de4094089881706be05c43bf93332aaa0512008c0130016001400880770e0a1e340038001002e05948e28817006204dc09e8097003a009403140318066028cab2402589ca036a008c01300160014382878d000e06b42a780170002004413f91c5102e04ecac4809701ca058a008c013000a004424187050f1a001c0d68017002a009430540158026002c00080050e0a07cc20690ac8023004c00287050f1a001c96f86c30de21eec0628013000a1e3438280a0800b00148f3801102724762008c011002a0fac7a14015802200148f3813f2c4e4742008c013000a1c0a004c00b0819001e00081b102510016009800500121ccc00340098026005ca49873308920012003c01317e21534000858d306e05a48f44005a3b2005c0cf813500924744297805d0c1500060088f43000200145f881ba800b004c00290ad0002001c0c780090a9a16fc00a817d01bd00260058005215a0004003818f0aaa07cc4f0852b006206540ac80da800f00ec002c001002e0044b31811703064ea45f891b102a205f407380bb29264a4a000c00b0026005c0088f430e0a000400289e1048240940ab91e70a9e524c3998c3a800b00447a180bd2159000600b80110906121c00090ad00b6598a000c00b0026476400285f723d617ec00082dd0bea1c1400884870a9e014c03e878d13c2114caa0850100723af4812400580260044243854f00a647642418f4300861784209800710ae1fb44028751000a052c00481df2b623f5407b90172159001600987050022121c2a780530086178400387ed0ea221649908483082606348ec878d1e86032405f84dd09ae)))) (q (q (ReplayFast.packedGroup 6 0x6c00e80a9003e03ec5f8962708924ce42c6812d06e6357a010c1a50076186401c401f803a14bc019401d80fe006e00a800f0016028405e80eb0a625ce4362840929da03740738165039601840874015802a05343dd801b0142121a00dc015029a1eec00d40158022005405081bc802b163400a401b8022005600280288023024400540058022001400a804501420494225852f0245005600780430a610016007925b01420014298400f8d8614ac05e400b8036000c007807b0146005c00a800b2e76040400e81810116518a00ec01b00060024007c0ad0016006cbb0865f01d60074b9d8003001e31dc00f8c4100ce027461f401f968e362c174891525b5003e056800b00365d8432f841d01d614cc00e973b0146003c69a8133003e285458481d505d250ac0c485bb0fed007ebb08d35003e28ac4fc816704da019c1708d32803f0c6c0ea8c6f070224543e5400f815a002c00d97610cbe03ac299801d2e76028c037801f001e06ac510400f804228ac0078a04804305241c08c7a803f1b5c00f80131456003c4fe401f8dae004c4fa842d27320ba439f884d02ad007600d801700165cecbb0800314163ef400e865f083a02b4bb0801701d614cc0018bb503aa007c5bb8b6d01ea2bf200fc0eb0a66005c5be8017000602e45da401d802e008c54f400b8036020c00b800b16fa02b400d80172ec2002c00e8b73021a2dda00ec01b002e000cbb0800b14163ef45da838100bd005607480e7011e045a005c01b003e002c25a801b01560482005c01f00365d84051816901d614cc00a800b003a048c0358051016e00bc295812b02625ac407e818d06320cd43e7877703ae01cc0ad834502dd007600d801d002e028c081401d80365d8400180a3003a00f4088841f004203c403682650286024c0ba8107019900a600481808043006c00180a31f06231c06980cc803b006c0b481231f06071a005c01b01d6007c0b48003002e028c297852b1f0e3cb4300812301a25ac402480d501a6527c0ca800b0c7a036a00ac01b003e05a400180a307e6048c00a8057001500561f9801b014603ac00f816902460074b5880d51f06071c045808d00d614cc01f80c70042005409a8070802b000cbb08b4f02fe280c07c80148043021c59b821b01663e9a00fc0830035006600e8bf1029a13a45f880188037025c00f85ab003605b40928b0d00b60084008863f0b56049422581c9010216140d2917f2402051c1724021803e005c0b680ad14ea01645df401b8036028400f80210ef603940ce85812e76025c056816d034a00a431f8717112a014cade8a6c80a7028403a81d5016e42d42fd908e805302b4b9d8d970da6576c53a40218036028400f809702da555a00dc01f0b56006cac496b1004202a400d80d9002e041439b401b8052006c0b68017004202a400f809700a6023405b80010c2201cc05b804d118e035406b810b28521582029c0530301006e01080a9002e025c08080d702da14bcb58801a80530084054801700520414224402980520082029c0530b6205ea029d1fd02363d42014c0970a5e05b40394021817a02d4014807f011a02dcb5880d501ae140434980ae803f00840b88025004205c4022801f004205c402280788043008402980632a82005c6138bb5013e361a010c021004a018caa097551b0e03040d24063815a363c61395d90042005c5da8c771b16018cb6487150cc6063c01f8d872a6e2d1a031cd8b1b1e309c05681a52d92592a010d73b01ca069402d80251b0e309c6c786d32bb2008497b405b8142007e002801f0a61014e02280110b8206740428043800a01e2012c0450b9100860569555002e0e1c33286631776550432786a505c60eeca088bb6803f1b0c05e4007803e34c2002c4090022001461d8e5b02aa0492002c4090a5a106420b83f300220224045808d016e0254084801702b20094029812b000a055401b8007004202bc0328186800b16040dc836700c604bc064811d0136559427680e30d8a1aa410b826d0caa00440e4805b000a0b6403b8be300860d8464a4005828a052c08a800480ef0b641088bcf16ea059c03b405b8022072409f82d916c2016c58188411641009605d80db037213945868f2500fa032408e94a70d8a0a0a000c0250001027604e8000816f095c00040a9816e0002046c25f0001022e12e80008113261403cc01124b601fa029c07b02be0552019c4830245007e2c28d388023037c05a801100f604f408e8053000202d4019801100f604740b185bf003e048c12b842e802300fc008407380e602cc09a91fc80e747d407f91f08037006c05982031ea1006e8fa801b1e9500be8a580ff229d00460008033016a004408e85bf00e600bc0f481e3027a175c63680bf00f2183412b824917e240043268185088604b409380e0805f02240468051005d01e62eb8017016a31b405f860d041a041479c4073802202d408e813d01be014e0258422805b00d409140118096014c01981250aaa0044045817700e6033c05440118002014c01985552eaa175c0928197002e037c05a8011020218342b08257024614a4b8080ca8023004401980530aaa39bc0928b0d005a175c1bc8637026203bc948803480e705f40e0827280a700fc0258033002e037c05083010a660724baa80532ea21a14139823b018a16041bf8161002e) (q (ReplayFast.packedGroup 4 0x1e0c000801b0072043401d401b801202d409e808d01160ab407280b700961e0c2fa8005003603e405991f92352053c7f4401ba32246e48908ab122c1003600480b501ca005c09e801106ce1e0c02585f50362282c0c88eb5015a003453a4015801202d429780bc801f002405a813d0226003c0584009800a009400a808d0036002400a801d01163e0c00f844b000a008c84590a3218a3e6c05b80208047005400e808b1f06007c225800500160d7c07f8f97210e427c4a3804105261a7405b90910eda0aec0fe81db23ca4a7c84c90c30c82431a010d095057607f40188b06803f007400a80d72d610076050800f0a621024b9c801d0016006c00b949f2ac9007600a808d0a02003c050853101d605940cc8015016e59ec91982cd014203ac0b292332e96006c0cc800f2e7200542988017293e02ec05b967b2e7606940038055007613fc02e401b802a002c089801b009a007405080a5011602dc278401d802a006cb3d801100961e0c46380b701a6035c29781c101d6279c0d2906500aa001c023803a8037002c0898011001e005429880a901425ac4024811f0232034c00d806906de03f200dc00f0a62028400a96b101a6004406b81c1016e0fac3c189e7059a00540078531014200443c181130092047c08c808b1ede008200ac00b002a) (ReplayFast.packedGroup 3 0x400b8137009200240728017000202d405e8f2d0a5e04f40198bf101561cdc0968018800304ac00480b5017a005c005800f000205ac05b832b027a04c42978037088600ca000c009016a04f4008800b000200140b9800f06de01a2002c0010012039400580b5027a00440258e6f017a0014825819b023e14bc01980350382034c1d482091225000600480e5016a04f400880bd000a0d9c000904b023e14bc0164001801202d409e801106ce039400580172362003c1b78373002a013c0068001034e002407280b5027a00cc5f8801100961e0c00280070076009c40e804702a6064a000c009016a039409e801106ce))) (q (ReplayFast.packedGroup 2 0x782004c005015a000400b800317521b540098bb4800f028c0d5400581d614cc00080170056282a000c001001202d405e80170a5e0014a4f80490066001400480e5002e00047968bf125261cdc0a680e700c1001600480b5000a175c0614005801202d405e80e5002e00042978137009200140ff8032800b) (q (ReplayFast.packedGroup 1 0xc0038005070e2ea443c8afe800700140018bbe800f0e8c002c03f2aaa026c9358651014d000e0758533000a002400180010d6a0262001c003000e) (ReplayFast.packedGroup 0 0x32803f002e02b40028b6f0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38547 : (runProg 6 (evenMask 217) (s38547,get4 s38547 0) p38547).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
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
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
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
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h52 h54 h61 h64 h74 h76 h84 h91 h94 h104 h107 h110 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38547 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,Z7182,(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z4777 u76 76),Z7779,(R u1 Z823 1)⟩,⟨Z1735,(R Z5446 u91 91),Z1735,Z1735⟩,⟨Z2652,Z6014,Z2652,Z2652⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,Z7385,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1058 117),(R Z4887 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5561,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2858,Z6502,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z344 7),Z4301,(R (R Z7526 u28 28) u104 104),(R u7 Z344 7)⟩,⟨Z1217,Z5202,Z1217,Z1217⟩,⟨Z2046,(R (R Z5672 u43 43) u107 107),Z2046,Z2046⟩,⟨(R Z3120 u128 128),Z6784,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z644,(R (R Z4554 u43 43) u107 107),Z7656,Z644⟩,⟨Z1554,Z5335,Z1554,Z1554⟩,⟨Z2401,(R (R Z5793 u43 43) u107 107),Z2401,Z2401⟩,⟨Z3446,Z6911,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3690,(R Z7250 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z891 84),(R (R Z4810 u76 76) u91 91),(R Z7818 u104 104),(R u84 Z891 84)⟩,⟨Z1757,(R Z5471 u91 91),Z1757,Z1757⟩,⟨(R u52 Z2672 52),Z6190,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z286,(R Z3988 u76 76),Z7438,Z286⟩,⟨Z1108,Z4945,Z1108,Z1108⟩,⟨Z1908,Z5592,Z1908,Z1908⟩,⟨Z2908,Z6602,Z2908,Z2908⟩⟩,⟨⟨(R u65 Z427 65),(R Z4345 u91 91),(R Z7558 u104 104),(R u65 Z427 65)⟩,⟨(R u57 Z1250 57),Z5230,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2157 u46 46),Z5699,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6814,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4599 u43 43) u107 107),Z7701,(R u7 Z710 7)⟩,⟨Z1583,(R (R Z5364 u43 43) u107 107),Z1583,Z1583⟩,⟨(R Z2449 u107 107),(R (R Z5815 u43 43) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3500,Z6950,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3752,Z7282,(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R Z4836 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1797,(R Z5491 u91 91),Z1797,Z1797⟩,⟨(R u117 Z2761 117),Z6318,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4064 u91 91),(R Z7463 u104 104),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z4985,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1969,(R (R Z5623 u43 43) u107 107),Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6718,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R u74 Z492 74) u76 76),Z4409,Z7598,(R (R u74 Z492 74) u76 76)⟩,⟨Z1353,Z5274,Z1353,Z1353⟩,⟨Z2259,Z5741,Z2259,Z2259⟩,⟨Z3337,(R Z6842 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),Z4648,(R Z7734 u28 28),(R u71 Z748 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5392,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z5842,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3548,Z6981,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,Z7337,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),(R Z4861 u76 76),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1827,Z5514,Z1827,Z1827⟩,⟨(R u126 Z2818 126),Z6398,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4232,Z7505,(R u71 Z328 71)⟩,⟨Z1177,Z5036,Z1177,Z1177⟩,⟨(R u7 Z1997 7),Z5646,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,Z6758,Z3018,Z3018⟩⟩,⟨⟨Z602,Z4475,(R Z7624 u104 104),Z602⟩,⟨Z1461,Z5306,Z1461,Z1461⟩,⟨Z2308,Z5769,Z2308,Z2308⟩,⟨Z3384,Z6863,Z3384,Z3384⟩⟩,⟨⟨Z787,Z4728,(R Z7755 u28 28),Z787⟩,⟨(R u65 Z1692 65),(R Z5425 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z5954,Z2560,Z2560⟩,⟨Z3596,Z7006,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7193,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4783 u76 76),Z7784,(R u65 Z845 65)⟩,⟨Z1740,(R Z5451 u91 91),Z1740,Z1740⟩,⟨Z2658,Z6041,Z2658,Z2658⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,Z7405,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1070,(R Z4892 u76 76),Z1070,Z1070⟩,⟨(R (R Z1870 u104 104) u116 116),Z5572,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u117 Z2864 117),Z6518,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u71 Z365 71),Z4311,(R Z7534 u104 104),(R u71 Z365 71)⟩,⟨Z1222,(R Z5211 u91 91),Z1222,Z1222⟩,⟨Z2054,(R (R Z5677 u43 43) u107 107),Z2054,Z2054⟩,⟨(R u126 Z3204 126),Z6794,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z650,Z4567,(R Z7673 u104 104),Z650⟩,⟨Z1562,Z5344,Z1562,Z1562⟩,⟨(R Z2423 u43 43),(R (R Z5797 u43 43) u107 107),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3452,Z6920,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,(R Z7254 u28 28),(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R Z4814 u76 76),Z7827,(R u84 Z901 84)⟩,⟨Z1762,(R (R (R Z5475 u43 43) u91 91) u107 107),Z1762,Z1762⟩,⟨(R u52 Z2680 52),Z6209,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z290,(R Z4004 u76 76),(R Z7445 u28 28),Z290⟩,⟨Z1118,(R Z4952 u91 91),Z1118,Z1118⟩,⟨Z1919,Z5597,Z1919,Z1919⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6638,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u74 Z472 74),(R Z4364 u91 91),(R Z7568 u28 28),(R u74 Z472 74)⟩,⟨(R u121 Z1271 121),Z5242,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z5707,Z2164,Z2164⟩,⟨(R Z3263 u125 125),Z6820,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4604 u43 43) u107 107),Z7709,(R u7 Z719 7)⟩,⟨Z1595,(R (R Z5373 u43 43) u107 107),Z1595,Z1595⟩,⟨(R Z2453 u107 107),Z5823,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3506,Z6955,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3757,Z7301,(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z950 84),(R Z4842 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1815 u107 107),(R Z5496 u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6330 u104 104),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),Z4116,(R Z7474 u104 104),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),Z4990,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1975 u110 110),Z5629,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2962 121),Z6723,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4418,Z7604,(R Z519 u43 43)⟩,⟨Z1361,(R (R Z5279 u43 43) u107 107),Z1361,Z1361⟩,⟨(R Z2264 u43 43),Z5752,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3352,(R Z6847 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z758,Z4664,(R Z7738 u28 28),Z758⟩,⟨Z1649,Z5403,Z1649,Z1649⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z5851,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3564,Z6986,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3829,Z7349,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z4868 u43 43) u76 76) u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1831,Z5519,Z1831,Z1831⟩,⟨Z2832,Z6418,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z332 71),Z4248,Z7509,(R u71 Z332 71)⟩,⟨Z1197,Z5041,Z1197,Z1197⟩,⟨(R u71 Z2021 71),(R (R Z5654 u43 43) u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3029 57),Z6766,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z618,Z4494,Z7634,Z618⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5313 u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5776,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3390,Z6868,Z3390,Z3390⟩⟩,⟨⟨Z799,(R (R (R Z4742 u43 43) u76 76) u107 107),(R (R Z7760 u28 28) u104 104),Z799⟩,⟨(R u65 Z1700 65),(R Z5431 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z5974,Z2605,Z2605⟩,⟨Z3610,Z7013,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R Z7217 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),(R (R Z4800 u76 76) u91 91),Z7793,(R u65 Z853 65)⟩,⟨Z1749,(R (R (R Z5455 u43 43) u91 91) u107 107),Z1749,Z1749⟩,⟨(R Z2662 u116 116),Z6058,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z263,Z3880,Z7416,Z263⟩,⟨Z1082,(R Z4897 u76 76),Z1082,Z1082⟩,⟨Z1893,Z5578,Z1893,Z1893⟩,⟨Z2869,(R Z6542 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z387,(R Z4322 u91 91),Z7540,Z387⟩,⟨(R u84 Z1226 84),(R Z5216 u91 91),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2089 57),Z5682,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3231,Z6803,Z3231,Z3231⟩⟩,⟨⟨(R (R (R Z675 u10 10) u30 30) u46 46),Z4583,(R Z7679 u104 104),(R (R (R Z675 u10 10) u30 30) u46 46)⟩,⟨Z1566,Z5349,Z1566,Z1566⟩,⟨Z2429,(R (R Z5802 u43 43) u107 107),Z2429,Z2429⟩,⟨Z3470,Z6924,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,Z7261,(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z4823 u76 76),(R Z7836 u104 104),(R u84 Z905 84)⟩,⟨Z1771,(R (R (R Z5480 u43 43) u91 91) u107 107),Z1771,Z1771⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6245,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨Z294,(R (R (R Z4016 u43 43) u76 76) u107 107),(R Z7450 u28 28),Z294⟩,⟨(R Z1126 u94 94),Z4966,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1931,(R (R Z5608 u43 43) u107 107),Z1931,Z1931⟩,⟨(R u57 Z2941 57),Z6662,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u74 Z484 74),Z4376,(R Z7588 u28 28),(R u74 Z484 74)⟩,⟨Z1288,(R (R Z5249 u43 43) u107 107),Z1288,Z1288⟩,⟨(R Z2183 u110 110),(R (R Z5718 u43 43) u107 107),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3321,Z6826,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4615 u43 43) u107 107),Z7719,(R u7 Z725 7)⟩,⟨Z1603,Z5380,Z1603,Z1603⟩,⟨Z2463,Z5830,Z2463,Z2463⟩,⟨Z3522,Z6965,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R Z7310 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z999 84),(R Z4847 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1819,(R Z5501 u91 91),Z1819,Z1819⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6350,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4207,Z7487,(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),Z5001,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1984 7),Z5636,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6727,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4436 u43 43) u107 107),(R Z7613 u104 104),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1365 u28 28),Z5295,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,(R (R Z5756 u43 43) u107 107),Z2285,Z2285⟩,⟨Z3359,(R Z6851 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z772,Z4688,(R (R Z7743 u28 28) u104 104),Z772⟩,⟨(R Z1657 u128 128),Z5410,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5856,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3570,(R Z6993 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3854,(R Z7358 u28 28),(R Z164 u20 20)⟩,⟨Z1028,(R (R (R Z4873 u43 43) u76 76) u107 107),Z1028,Z1028⟩,⟨(R u52 Z1835 52),(R (R Z5542 u43 43) u107 107),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2849 u53 53),(R Z6430 u104 104),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4278 u43 43) u107 107),Z7514,(R u7 Z336 7)⟩,⟨(R Z1205 u20 20),Z5048,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2031,Z5660,Z2031,Z2031⟩,⟨(R u121 Z3046 121),Z6771,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z625,(R (R Z4520 u43 43) u107 107),(R Z7638 u104 104),Z625⟩,⟨Z1487,(R Z5319 u91 91),Z1487,Z1487⟩,⟨Z2334,Z5781,Z2334,Z2334⟩,⟨Z3428,Z6873,Z3428,Z3428⟩⟩,⟨⟨(R Z806 u76 76),(R Z4749 u76 76),Z7769,(R Z806 u76 76)⟩,⟨Z1706,(R Z5435 u91 91),Z1706,Z1706⟩,⟨Z2611,(R Z5990 u28 28),Z2611,Z2611⟩,⟨Z3615,Z7023,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,(R Z7238 u28 28),(R u1 Z18 1)⟩,⟨Z864,(R (R (R (R Z4804 u43 43) u76 76) u91 91) u107 107),(R Z7803 u104 104),Z864⟩,⟨Z1753,(R Z5466 u91 91),Z1753,Z1753⟩,⟨(R u52 Z2667 52),(R Z6082 u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨Z269,Z3885,Z7427,Z269⟩,⟨(R (R Z1101 u30 30) u54 54),Z4931,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u117 Z1900 117),Z5585,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u52 Z2885 52),(R Z6554 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R (R (R Z4336 u43 43) u91 91) u107 107),(R Z7552 u104 104),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1235,(R Z5221 u91 91),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5693,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3254,Z6809,Z3254,Z3254⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4592 u43 43) u107 107),(R Z7693 u28 28),(R u74 Z689 74)⟩,⟨Z1578,Z5355,Z1578,Z1578⟩,⟨Z2437,(R (R Z5808 u43 43) u107 107),Z2437,Z2437⟩,⟨Z3488,Z6940,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z7272,Z35⟩,⟨Z915,(R (R (R Z4829 u43 43) u76 76) u107 107),(R Z7845 u104 104),Z915⟩,⟨(R Z1790 u43 43),(R Z5486 u91 91),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u117 Z2751 117),Z6306,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z298,(R Z4032 u76 76),(R Z7456 u104 104),Z298⟩,⟨(R u7 Z1132 7),Z4978,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5617 u43 43) u107 107),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z6690,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R u74 Z488 74) u76 76),Z4392,(R (R Z7592 u28 28) u104 104),(R (R u74 Z488 74) u76 76)⟩,⟨(R u74 Z1317 74),Z5266,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2255,(R (R Z5724 u43 43) u107 107),Z2255,Z2255⟩,⟨Z3327,Z6835,Z3327,Z3327⟩⟩,⟨⟨(R u71 Z740 71),Z4628,(R Z7724 u104 104),(R u71 Z740 71)⟩,⟨Z1614,(R (R Z5385 u43 43) u107 107),Z1614,Z1614⟩,⟨(R (R Z2478 u46 46) u64 64),Z5837,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3534,Z6974,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3794,Z7326,(R u65 Z71 65)⟩,⟨(R u84 Z1007 84),(R Z4856 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1823,(R Z5508 u91 91),Z1823,Z1823⟩,⟨(R u126 Z2812 126),Z6374,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4220 u43 43) u107 107),Z7501,(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),(R (R Z5024 u43 43) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1992 7),Z5641,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6752,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z564,Z4460,Z7619,Z564⟩,⟨(R u84 Z1435 84),Z5301,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5762,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3376,Z6857,Z3376,Z3376⟩⟩,⟨⟨Z779,Z4704,(R (R Z7749 u28 28) u104 104),Z779⟩,⟨(R u1 Z1666 1),(R Z5418 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),Z5866,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3579,(R Z6998 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3861,Z7371,(R u84 Z186 84)⟩,⟨(R Z1048 u53 53),(R Z4880 u76 76),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1846,(R (R Z5553 u43 43) u107 107),Z1846,Z1846⟩,⟨(R u117 Z2853 117),Z6450,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u7 Z340 7),Z4288,Z7518,(R u7 Z340 7)⟩,⟨Z1210,Z5055,Z1210,Z1210⟩,⟨Z2038,Z5667,Z2038,Z2038⟩,⟨(R (R Z3094 u28 28) u64 64),Z6775,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z632,Z4532,(R (R Z7647 u28 28) u104 104),Z632⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5326 u91 91),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5788,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3439,Z6901,Z3439,Z3439⟩⟩,⟨⟨(R Z810 u76 76),(R Z4773 u76 76),Z7773,(R Z810 u76 76)⟩,⟨Z1726,(R Z5440 u91 91),Z1726,Z1726⟩,⟨(R u52 Z2620 52),Z6002,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3619,Z7175,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,Z7185,(R u1 Z4 1)⟩,⟨(R u1 Z830 1),(R Z4778 u76 76),Z7781,(R u1 Z830 1)⟩,⟨Z1736,(R Z5447 u91 91),Z1736,Z1736⟩,⟨Z2655,Z6018,Z2655,Z2655⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,(R Z7388 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1062 117),(R Z4888 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5566,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2859,Z6506,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z361 71),Z4303,(R Z7528 u28 28),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),Z5203,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2047,(R (R Z5673 u43 43) u107 107),Z2047,Z2047⟩,⟨(R Z3121 u116 116),Z6786,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z646,(R (R Z4556 u43 43) u107 107),Z7657,Z646⟩,⟨Z1555,Z5337,Z1555,Z1555⟩,⟨Z2403,(R (R Z5794 u43 43) u107 107),Z2403,Z2403⟩,⟨Z3447,(R Z6912 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3691,(R Z7251 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z892 84),(R (R Z4811 u76 76) u91 91),Z7820,(R u84 Z892 84)⟩,⟨Z1759,(R Z5472 u91 91),Z1759,Z1759⟩,⟨(R u52 Z2674 52),(R Z6194 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z287,(R (R Z3992 u76 76) u91 91),(R Z7439 u104 104),Z287⟩,⟨Z1109,Z4946,Z1109,Z1109⟩,⟨(R u117 Z1909 117),Z5593,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z6610 u104 104),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4347 u91 91),Z7561,(R u65 Z428 65)⟩,⟨(R u57 Z1251 57),Z5233,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2159 u10 10) u46 46),Z5700,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6815,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4600 u43 43) u107 107),Z7705,(R u7 Z713 7)⟩,⟨Z1588,Z5367,Z1588,Z1588⟩,⟨(R Z2450 u107 107),(R (R Z5816 u43 43) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3501,Z6952,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3753,(R Z7283 u104 104),(R u1 Z42 1)⟩,⟨Z943,(R Z4837 u76 76),Z943,Z943⟩,⟨Z1803,(R Z5492 u91 91),Z1803,Z1803⟩,⟨(R u117 Z2764 117),Z6325,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4088 u43 43) u107 107),Z7468,(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z4986,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z5624 u43 43) u107 107),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2956 121),Z6719,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,Z4411,Z7599,Z493⟩,⟨Z1355,Z5275,Z1355,Z1355⟩,⟨Z2260,Z5744,Z2260,Z2260⟩,⟨Z3339,(R (R Z6843 u28 28) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z749 71),Z4651,(R Z7735 u28 28),(R u71 Z749 71)⟩,⟨Z1637,Z5394,Z1637,Z1637⟩,⟨(R (R Z2503 u110 110) u128 128),Z5845,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3550,(R Z6982 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,Z7339,(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4862 u76 76),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u52 Z1828 52),Z5515,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2825,(R Z6409 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z329 71),Z4236,Z7506,(R u71 Z329 71)⟩,⟨Z1182,Z5037,Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z5650,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3019 57),(R Z6759 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z609,(R (R Z4478 u43 43) u107 107),(R Z7626 u104 104),Z609⟩,⟨Z1464,Z5310,Z1464,Z1464⟩,⟨Z2310,Z5772,Z2310,Z2310⟩,⟨Z3385,(R Z6864 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z788,Z4732,(R Z7756 u28 28),Z788⟩,⟨(R u65 Z1694 65),(R Z5426 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u52 Z2576 52),Z5962,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3606,Z7009,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3647,Z7196,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4790 u43 43) u76 76) u107 107),(R Z7787 u104 104),(R u65 Z847 65)⟩,⟨Z1741,(R Z5452 u91 91),Z1741,Z1741⟩,⟨Z2659,Z6046,Z2659,Z2659⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R Z7406 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z4893 u76 76),Z1076,Z1076⟩,⟨Z1871,Z5574,Z1871,Z1871⟩,⟨(R u117 Z2865 117),Z6530,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4314 u91 91),Z7535,(R u71 Z366 71)⟩,⟨Z1223,(R (R (R Z5213 u43 43) u91 91) u107 107),Z1223,Z1223⟩,⟨Z2055,(R (R Z5678 u43 43) u107 107),Z2055,Z2055⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z6797,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z651,Z4568,Z7674,Z651⟩,⟨Z1563,Z5345,Z1563,Z1563⟩,⟨Z2425,(R (R Z5799 u43 43) u107 107),Z2425,Z2425⟩,⟨Z3454,Z6921,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7256 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R (R (R Z4817 u43 43) u76 76) u107 107),Z7831,(R u84 Z902 84)⟩,⟨Z1763,(R (R (R Z5476 u43 43) u91 91) u107 107),Z1763,Z1763⟩,⟨(R u52 Z2683 52),Z6210,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z291,(R Z4008 u76 76),(R Z7447 u28 28),Z291⟩,⟨Z1121,(R Z4953 u91 91),Z1121,Z1121⟩,⟨Z1924,(R (R Z5599 u43 43) u107 107),Z1924,Z1924⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6650,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u74 Z473 74),(R Z4366 u91 91),Z7572,(R u74 Z473 74)⟩,⟨(R u121 Z1279 121),Z5244,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u74 Z2166 74),(R (R Z5708 u43 43) u107 107),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3317,Z6821,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4610 u43 43) u107 107),Z7712,(R u7 Z720 7)⟩,⟨(R Z1600 u91 91),Z5375,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2454,Z5825,Z2454,Z2454⟩,⟨Z3517,Z6956,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,Z7304,(R u65 Z64 65)⟩,⟨(R Z969 u91 91),(R Z4843 u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1816 u107 107),(R Z5497 u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6334,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z316 7),Z4191,Z7476,(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R (R Z4993 u43 43) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5630,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2963 121),Z6724,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4420,Z7605,(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1362 u28 28),(R (R Z5282 u43 43) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2279,(R (R Z5753 u43 43) u107 107),Z2279,Z2279⟩,⟨Z3353,Z6848,Z3353,Z3353⟩⟩,⟨⟨Z761,Z4668,(R Z7740 u28 28),Z761⟩,⟨(R (R Z1654 u94 94) u128 128),Z5405,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2507,Z5852,Z2507,Z2507⟩,⟨Z3566,(R Z6987 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3830,(R Z7354 u28 28),Z141⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z4869 u43 43) u76 76) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u52 Z1832 52),(R (R Z5523 u43 43) u107 107),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2833,Z6422,Z2833,Z2833⟩⟩,⟨⟨(R u71 Z333 71),Z4251,Z7511,(R u71 Z333 71)⟩,⟨Z1198,Z5042,Z1198,Z1198⟩,⟨(R u71 Z2022 71),Z5655,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z6767,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z620,Z4507,Z7635,Z620⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5314 u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5777,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3422,(R Z6869 u104 104),Z3422,Z3422⟩⟩,⟨⟨Z800,(R Z4745 u76 76),(R (R Z7762 u28 28) u104 104),Z800⟩,⟨(R u65 Z1701 65),(R Z5432 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2607 u116 116),Z5978,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3611,Z7016,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7221,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R (R Z4801 u76 76) u91 91),Z7795,(R u65 Z854 65)⟩,⟨Z1750,(R Z5459 u91 91),Z1750,Z1750⟩,⟨(R Z2663 u116 116),Z6066,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z266,Z3881,Z7417,Z266⟩,⟨Z1088,(R Z4901 u76 76),Z1088,Z1088⟩,⟨(R Z1894 u53 53),Z5579,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2876,(R Z6545 u28 28),Z2876,Z2876⟩⟩,⟨⟨(R u1 Z398 1),(R Z4332 u91 91),(R Z7541 u104 104),(R u1 Z398 1)⟩,⟨(R u84 Z1227 84),(R Z5217 u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 Z2115 121),Z5688,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6806,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z678 u10 10) u30 30) u46 46),Z4584,(R Z7688 u28 28),(R (R (R Z678 u10 10) u30 30) u46 46)⟩,⟨Z1572,Z5351,Z1572,Z1572⟩,⟨Z2430,(R (R Z5804 u43 43) u107 107),Z2430,Z2430⟩,⟨Z3471,Z6926,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3715,Z7262,(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R Z4824 u76 76),Z7837,(R u84 Z906 84)⟩,⟨Z1777,(R Z5482 u91 91),Z1777,Z1777⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6270,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨Z295,(R Z4020 u76 76),(R Z7452 u28 28),Z295⟩,⟨(R Z1127 u94 94),(R (R Z4970 u43 43) u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1937,Z5612,Z1937,Z1937⟩,⟨(R u57 Z2945 57),(R Z6674 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u74 Z485 74),(R (R Z4386 u43 43) u107 107),(R Z7589 u28 28),(R u74 Z485 74)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5253,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2242,(R (R Z5720 u43 43) u107 107),Z2242,Z2242⟩,⟨Z3322,Z6832,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4616 u43 43) u107 107),Z7720,(R u71 Z733 71)⟩,⟨(R Z1604 u91 91),(R (R Z5382 u43 43) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨Z2472,Z5831,Z2472,Z2472⟩,⟨Z3524,Z6971,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,Z7314,(R u65 Z68 65)⟩,⟨(R u84 Z1001 84),(R Z4848 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1820,(R Z5502 u91 91),Z1820,Z1820⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6354,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4211,Z7489,(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),(R (R Z5012 u43 43) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1986 7),Z5637,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6728,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z551,Z4447,Z7614,Z551⟩,⟨(R Z1366 u28 28),Z5296,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2289 u107 107),(R (R Z5758 u43 43) u107 107),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3372,Z6852,Z3372,Z3372⟩⟩,⟨⟨Z774,Z4691,(R Z7744 u28 28),Z774⟩,⟨(R (R Z1658 u94 94) u128 128),Z5411,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u121 Z2541 121),Z5860,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,(R Z6995 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3858,(R Z7359 u28 28),(R Z166 u20 20)⟩,⟨Z1044,(R (R (R Z4874 u43 43) u76 76) u107 107),Z1044,Z1044⟩,⟨Z1836,Z5549,Z1836,Z1836⟩,⟨Z2850,Z6434,Z2850,Z2850⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4279 u43 43) u107 107),Z7515,(R u7 Z337 7)⟩,⟨Z1206,Z5049,Z1206,Z1206⟩,⟨Z2032,Z5661,Z2032,Z2032⟩,⟨(R u121 Z3055 121),Z6772,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z628,Z4524,Z7639,Z628⟩,⟨Z1490,(R Z5321 u91 91),Z1490,Z1490⟩,⟨Z2336,Z5782,Z2336,Z2336⟩,⟨Z3430,(R Z6874 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R Z807 u76 76),(R Z4750 u76 76),Z7770,(R Z807 u76 76)⟩,⟨Z1712,(R Z5436 u91 91),Z1712,Z1712⟩,⟨(R Z2612 u116 116),Z5993,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3616,Z7024,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,Z7242,(R u65 Z19 65)⟩,⟨Z882,(R (R Z4806 u76 76) u91 91),(R Z7808 u104 104),Z882⟩,⟨Z1754,(R Z5467 u91 91),Z1754,Z1754⟩,⟨(R u52 Z2668 52),Z6170,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z270,Z3886,Z7428,Z270⟩,⟨(R (R Z1102 u30 30) u54 54),Z4934,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1902,Z5586,Z1902,Z1902⟩,⟨Z2888,(R Z6558 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4338 u91 91),Z7553,(R u74 (R u65 Z421 65) 74)⟩,⟨(R u57 Z1239 57),Z5222,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5695,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3255,Z6810,Z3255,Z3255⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4594 u43 43) u107 107),(R Z7694 u28 28),(R (R Z702 u94 94) u110 110)⟩,⟨Z1579,Z5358,Z1579,Z1579⟩,⟨Z2441,(R (R Z5809 u43 43) u107 107),Z2441,Z2441⟩,⟨Z3489,(R Z6941 u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R Z7278 u104 104),(R u1 Z36 1)⟩,⟨Z917,(R Z4832 u76 76),(R Z7847 u104 104),Z917⟩,⟨(R Z1791 u43 43),(R Z5487 u91 91),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u117 Z2755 117),(R Z6310 u28 28),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4040 u76 76),Z7457,(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),Z4979,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5618 u43 43) u107 107),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z6705,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R u74 Z489 74) u76 76),Z4396,(R Z7593 u28 28),(R (R u74 Z489 74) u76 76)⟩,⟨(R u74 Z1322 74),(R (R Z5268 u43 43) u107 107),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2256,Z5737,Z2256,Z2256⟩,⟨Z3331,(R Z6839 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u71 Z742 71),Z4640,Z7727,(R u71 Z742 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5387 u43 43) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2479 u64 64),Z5838,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3545,Z6975,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3795,Z7328,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4857 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u52 Z1824 52),Z5509,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u126 Z2813 126),Z6377,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4223,(R Z7502 u28 28),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),(R (R Z5026 u43 43) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1993 7),Z5642,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4464,Z7620,(R (R Z570 u10 10) u28 28)⟩,⟨(R u84 Z1438 84),Z5302,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2293 u76 76) u107 107),Z5763,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3378,(R Z6858 u104 104),Z3378,Z3378⟩⟩,⟨⟨Z780,Z4708,(R Z7750 u28 28),Z780⟩,⟨(R u1 Z1672 1),(R (R (R Z5422 u43 43) u91 91) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),Z5867,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3589,Z7001,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3863,(R Z7372 u104 104),(R Z189 u76 76)⟩,⟨(R Z1049 u53 53),(R Z4883 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1848,(R (R Z5556 u43 43) u107 107),Z1848,Z1848⟩,⟨(R u117 Z2854 117),Z6469,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u7 Z341 7),Z4291,Z7519,(R u7 Z341 7)⟩,⟨Z1212,Z5056,Z1212,Z1212⟩,⟨Z2041,Z5669,Z2041,Z2041⟩,⟨Z3107,Z6776,Z3107,Z3107⟩⟩,⟨⟨Z635,Z4536,(R Z7648 u28 28),Z635⟩,⟨(R (R Z1498 u94 94) u125 125),Z5327,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5789 u43 43) u107 107),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3441,Z6905,Z3441,Z3441⟩⟩,⟨⟨Z811,(R Z4774 u76 76),Z7776,Z811⟩,⟨Z1729,(R Z5441 u91 91),Z1729,Z1729⟩,⟨(R u52 Z2623 52),Z6005,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3620,Z7176,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,Z7189,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z4781 u76 76),(R Z7782 u104 104),(R u65 Z840 65)⟩,⟨Z1738,(R Z5448 u91 91),Z1738,Z1738⟩,⟨Z2656,Z6026,Z2656,Z2656⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,Z7399,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4889 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1868 u116 116),Z5567,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u117 Z2862 117),Z6510,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4304,Z7532,(R u71 Z362 71)⟩,⟨(R u84 Z1220 84),(R Z5208 u91 91),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2052,(R (R Z5674 u43 43) u107 107),Z2052,Z2052⟩,⟨(R (R Z3123 u116 116) u128 128),Z6787,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z647,Z4560,Z7661,Z647⟩,⟨Z1557,Z5339,Z1557,Z1557⟩,⟨Z2404,(R (R Z5795 u43 43) u107 107),Z2404,Z2404⟩,⟨Z3449,Z6918,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3692,(R (R Z7252 u28 28) u104 104),(R u65 Z24 65)⟩,⟨(R u84 Z894 84),(R (R Z4812 u76 76) u91 91),(R Z7823 u104 104),(R u84 Z894 84)⟩,⟨Z1760,(R (R (R Z5473 u43 43) u91 91) u107 107),Z1760,Z1760⟩,⟨(R u52 Z2677 52),Z6197,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z288,(R Z3996 u76 76),Z7443,Z288⟩,⟨Z1112,Z4947,Z1112,Z1112⟩,⟨(R u117 Z1911 117),Z5595,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6614,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4348 u91 91),Z7565,(R u65 Z430 65)⟩,⟨(R u121 Z1268 121),Z5234,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2161 u10 10) u46 46),Z5701,(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6817,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4602 u43 43) u107 107),Z7706,(R u7 Z714 7)⟩,⟨Z1589,Z5368,Z1589,Z1589⟩,⟨Z2451,Z5817,Z2451,Z2451⟩,⟨Z3503,Z6953,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3754,Z7291,(R u1 Z45 1)⟩,⟨(R u84 Z944 84),(R Z4838 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1813 u107 107),(R Z5493 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6326,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),Z4100,(R Z7469 u104 104),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),Z4988,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5626,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2957 121),(R Z6721 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,Z4412,Z7601,Z514⟩,⟨Z1358,(R (R Z5277 u43 43) u107 107),Z1358,Z1358⟩,⟨Z2261,Z5745,Z2261,Z2261⟩,⟨Z3341,(R Z6844 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z751 71),Z4652,(R (R Z7736 u28 28) u104 104),(R u71 Z751 71)⟩,⟨Z1638,Z5395,Z1638,Z1638⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z5846,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3551,Z6983,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R Z7343 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4863 u76 76),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1829,Z5516,Z1829,Z1829⟩,⟨Z2830,(R Z6410 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u71 Z330 71),Z4241,(R Z7507 u104 104),(R u71 Z330 71)⟩,⟨Z1184,Z5039,Z1184,Z1184⟩,⟨(R u71 Z2018 71),Z5651,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3020 57),Z6760,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z611,(R (R Z4480 u43 43) u107 107),Z7631,Z611⟩,⟨(R (R Z1469 u30 30) u61 61),Z5311,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2313,Z5773,Z2313,Z2313⟩,⟨Z3386,Z6865,Z3386,Z3386⟩⟩,⟨⟨Z794,(R Z4734 u76 76),(R Z7758 u28 28),Z794⟩,⟨(R u65 Z1695 65),(R Z5428 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2585 u54 54),Z5966,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3608,Z7010,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z7203,(R u1 Z12 1)⟩,⟨(R u65 Z849 65),(R Z4797 u76 76),(R Z7788 u104 104),(R u65 Z849 65)⟩,⟨Z1743,(R Z5453 u91 91),Z1743,Z1743⟩,⟨(R Z2660 u116 116),Z6050,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R Z7413 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z4895 u76 76),Z1077,Z1077⟩,⟨Z1873,Z5575,Z1873,Z1873⟩,⟨(R u117 Z2866 117),(R Z6534 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4316 u91 91),Z7536,(R u71 Z368 71)⟩,⟨Z1224,(R Z5214 u91 91),Z1224,Z1224⟩,⟨Z2056,(R (R Z5679 u43 43) u107 107),Z2056,Z2056⟩,⟨Z3211,Z6799,Z3211,Z3211⟩⟩,⟨⟨Z652,Z4572,Z7675,Z652⟩,⟨Z1564,Z5346,Z1564,Z1564⟩,⟨(R Z2426 u43 43),(R (R Z5800 u43 43) u107 107),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3458,(R Z6922 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,Z7258,(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R Z4819 u76 76),(R Z7833 u104 104),(R u84 Z903 84)⟩,⟨Z1764,(R (R (R Z5478 u43 43) u91 91) u107 107),Z1764,Z1764⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z6214 u104 104),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨Z292,(R Z4012 u76 76),(R (R Z7448 u28 28) u104 104),Z292⟩,⟨(R Z1123 u94 94),(R (R (R Z4957 u43 43) u91 91) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1925,Z5602,Z1925,Z1925⟩,⟨(R u57 Z2936 57),(R Z6653 u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u74 Z476 74),(R Z4368 u91 91),(R Z7578 u28 28),(R u74 Z476 74)⟩,⟨(R u121 Z1280 121),Z5245,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u74 Z2171 74),Z5714,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3318,Z6822,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4612 u43 43) u107 107),(R Z7713 u104 104),(R u7 Z722 7)⟩,⟨(R Z1601 u91 91),Z5376,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2459,Z5826,Z2459,Z2459⟩,⟨Z3519,Z6959,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,Z7308,(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R Z4844 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1817 u107 107),(R Z5498 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6337,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4195 u91 91),Z7478,(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z4995,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1977,Z5632,Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u125 125),Z6725,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4434 u43 43) u107 107),Z7606,(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1363 u28 28),(R (R Z5283 u43 43) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R (R Z5754 u43 43) u107 107),Z2280,Z2280⟩,⟨Z3355,Z6849,Z3355,Z3355⟩⟩,⟨⟨Z770,Z4676,(R Z7741 u28 28),Z770⟩,⟨(R (R Z1655 u94 94) u128 128),Z5407,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2509 57),Z5854,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,Z6988,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3833,(R Z7356 u28 28),(R Z162 u20 20)⟩,⟨Z1023,(R (R (R Z4870 u43 43) u76 76) u107 107),Z1023,Z1023⟩,⟨Z1833,Z5531,Z1833,Z1833⟩,⟨Z2834,Z6425,Z2834,Z2834⟩⟩,⟨⟨Z334,(R Z4255 u91 91),(R Z7512 u28 28),Z334⟩,⟨Z1202,Z5044,Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z5657,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R Z6769 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,Z4510,Z7636,Z621⟩,⟨Z1484,(R Z5316 u91 91),Z1484,Z1484⟩,⟨(R Z2321 u61 61),Z5778,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3425,Z6870,Z3425,Z3425⟩⟩,⟨⟨Z804,(R Z4746 u76 76),(R Z7763 u28 28),Z804⟩,⟨(R u65 Z1703 65),(R Z5433 u91 91),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2608 u116 116),Z5982,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,(R Z7017 u104 104),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3665,Z7227,(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R (R Z4802 u76 76) u91 91),(R Z7798 u104 104),(R u65 Z856 65)⟩,⟨Z1751,(R Z5463 u91 91),Z1751,Z1751⟩,⟨(R Z2664 u116 116),Z6070,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z267,Z3882,(R Z7418 u104 104),Z267⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4902 u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1897 u53 53),Z5580,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2878,(R Z6546 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4334 u43 43) u91 91) u107 107),Z7546,(R u1 Z405 1)⟩,⟨Z1228,(R Z5219 u91 91),Z1228,Z1228⟩,⟨(R u121 Z2117 121),Z5691,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6807,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u74 Z679 74),Z4588,(R Z7691 u28 28),(R u74 Z679 74)⟩,⟨Z1574,Z5352,Z1574,Z1574⟩,⟨Z2431,(R (R Z5805 u43 43) u107 107),Z2431,Z2431⟩,⟨Z3472,Z6928,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,Z7266,(R u65 Z33 65)⟩,⟨Z908,(R Z4825 u76 76),Z7839,Z908⟩,⟨(R Z1787 u43 43),(R Z5483 u91 91),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u117 Z2748 117),Z6294,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z296,(R Z4024 u76 76),Z7454,Z296⟩,⟨(R Z1128 u94 94),Z4974,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5615,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z6677 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4387 u43 43) u107 107),(R Z7590 u28 28),(R u74 Z486 74)⟩,⟨(R (R (R Z1311 u10 10) u28 28) u30 30),Z5256,(R (R (R Z1311 u10 10) u28 28) u30 30),(R (R (R Z1311 u10 10) u28 28) u30 30)⟩,⟨Z2253,(R (R Z5722 u43 43) u107 107),Z2253,Z2253⟩,⟨Z3325,Z6833,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4618 u43 43) u107 107),Z7722,(R u71 Z736 71)⟩,⟨(R Z1605 u91 91),(R (R Z5383 u43 43) u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5835,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3530,(R Z6972 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3780,Z7320,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1002 84),(R (R (R Z4850 u43 43) u76 76) u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u52 Z1821 52),(R Z5506 u91 91),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6358,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R Z7491 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5019,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z5638,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6749,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z553,Z4448,Z7615,Z553⟩,⟨(R u84 Z1431 84),Z5297,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z5759 u43 43) u107 107),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3373,Z6853,Z3373,Z3373⟩⟩,⟨⟨Z777,Z4692,(R Z7745 u28 28),Z777⟩,⟨Z1659,Z5415,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z5861,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,(R (R Z6996 u28 28) u104 104),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3859,Z7364,(R u84 Z179 84)⟩,⟨(R Z1046 u53 53),(R (R (R Z4875 u43 43) u76 76) u107 107),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u52 Z1837 52),Z5550,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2851 u53 53),Z6438,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z338 7),Z4285,Z7516,(R u7 Z338 7)⟩,⟨(R Z1207 u20 20),Z5050,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2033,(R (R Z5663 u43 43) u107 107),Z2033,Z2033⟩,⟨(R (R Z3069 u91 91) u107 107),Z6773,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z629,Z4528,Z7642,Z629⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5322 u91 91),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2339,Z5786,Z2339,Z2339⟩,⟨Z3433,(R Z6875 u104 104),Z3433,Z3433⟩⟩,⟨⟨Z808,(R (R Z4769 u76 76) u91 91),(R Z7771 u104 104),Z808⟩,⟨Z1723,(R Z5437 u91 91),Z1723,Z1723⟩,⟨Z2613,Z5994,Z2613,Z2613⟩,⟨Z3617,Z7026,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7248 u28 28),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),(R (R Z4807 u76 76) u91 91),(R Z7809 u104 104),(R Z885 u20 20)⟩,⟨Z1755,(R Z5468 u91 91),Z1755,Z1755⟩,⟨(R u52 Z2669 52),Z6174,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨Z271,Z3966,Z7435,Z271⟩,⟨Z1103,Z4935,Z1103,Z1103⟩,⟨(R u117 Z1903 117),Z5588,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u52 Z2897 52),(R Z6566 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4340 u91 91),Z7554,(R u74 (R u65 Z422 65) 74)⟩,⟨(R u57 Z1242 57),(R (R Z5226 u43 43) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u107 107),Z5696,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3256,Z6811,Z3256,Z3256⟩⟩,⟨⟨Z705,(R (R Z4596 u43 43) u107 107),(R Z7696 u28 28),Z705⟩,⟨Z1581,Z5360,Z1581,Z1581⟩,⟨Z2443,(R (R Z5810 u43 43) u107 107),Z2443,Z2443⟩,⟨Z3491,Z6947,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,Z7279,(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R Z4833 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1792,(R Z5488 u91 91),Z1792,Z1792⟩,⟨(R u117 Z2757 117),Z6313,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4044 u76 76),Z7458,(R u7 Z305 7)⟩,⟨(R u7 Z1137 7),(R (R Z4982 u43 43) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,(R (R Z5619 u43 43) u107 107),Z1956,Z1956⟩,⟨(R u121 Z2952 121),Z6714,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u74 Z490 74) u76 76),Z4400,(R Z7594 u28 28),(R (R u74 Z490 74) u76 76)⟩,⟨(R u74 Z1328 74),Z5270,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2257,Z5738,Z2257,Z2257⟩,⟨Z3333,(R Z6840 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4644,Z7729,(R u71 Z745 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5388 u43 43) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5840,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3546,Z6976,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3799,Z7332,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4858 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1825,Z5511,Z1825,Z1825⟩,⟨(R u126 Z2815 126),(R Z6382 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4227,Z7503,(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R (R Z5027 u43 43) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1995 7),Z5644,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6755,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4468,Z7622,(R (R Z572 u10 10) u28 28)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5304,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2294 u76 76),Z5766,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3380,Z6859,Z3380,Z3380⟩⟩,⟨⟨Z782,Z4724,(R Z7753 u28 28),Z782⟩,⟨(R u1 Z1674 1),(R Z5423 u91 91),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5868,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3591,Z7003,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3864,Z7377,Z194⟩,⟨(R u117 Z1053 117),(R Z4884 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1853,(R (R Z5558 u43 43) u107 107),Z1853,Z1853⟩,⟨(R u117 Z2855 117),Z6470,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u7 Z342 7),Z4292,(R Z7522 u28 28),(R u7 Z342 7)⟩,⟨(R u84 Z1213 84),(R Z5193 u91 91),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2042,Z5670,Z2042,Z2042⟩,⟨(R (R Z3118 u116 116) u128 128),Z6780,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z637,Z4544,(R Z7649 u28 28),Z637⟩,⟨(R Z1499 u125 125),(R (R Z5331 u43 43) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z5790 u43 43) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3443,(R Z6907 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4775 u43 43) u76 76) u107 107),(R Z7777 u104 104),(R u1 Z814 1)⟩,⟨Z1730,(R Z5444 u91 91),Z1730,Z1730⟩,⟨Z2632,Z6006,Z2632,Z2632⟩,⟨Z3632,(R Z7178 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R Z7192 u28 28),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z4782 u76 76),Z7783,(R u65 Z843 65)⟩,⟨Z1739,(R Z5449 u91 91),Z1739,Z1739⟩,⟨Z2657,Z6034,Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,Z7404,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u117 Z1067 117),(R Z4891 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5571,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u117 Z2863 117),(R Z6514 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4308,Z7533,(R u71 Z363 71)⟩,⟨(R u84 Z1221 84),(R Z5209 u91 91),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2053,(R (R Z5675 u43 43) u107 107),Z2053,Z2053⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z6788 u104 104),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z649,Z4564,Z7667,Z649⟩,⟨Z1560,(R (R Z5343 u43 43) u107 107),Z1560,Z1560⟩,⟨Z2415,(R (R Z5796 u43 43) u107 107),Z2415,Z2415⟩,⟨Z3451,Z6919,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3694,(R Z7253 u28 28),(R u65 Z25 65)⟩,⟨Z899,(R Z4813 u76 76),(R Z7826 u104 104),Z899⟩,⟨Z1761,(R (R (R Z5474 u43 43) u91 91) u107 107),Z1761,Z1761⟩,⟨(R u52 Z2678 52),Z6202,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z289,(R Z4000 u76 76),(R Z7444 u28 28),Z289⟩,⟨Z1114,Z4949,Z1114,Z1114⟩,⟨(R u117 Z1914 117),Z5596,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6634 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4360 u91 91),Z7567,(R u65 Z431 65)⟩,⟨(R u121 Z1270 121),Z5241,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2162 u10 10) u46 46),Z5705,(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6818,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4603 u43 43) u107 107),(R Z7707 u104 104),(R u7 Z716 7)⟩,⟨Z1594,Z5370,Z1594,Z1594⟩,⟨(R Z2452 u107 107),Z5818,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3505,(R Z6954 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,Z7294,(R u65 Z62 65)⟩,⟨(R u84 Z947 84),(R (R (R Z4840 u43 43) u76 76) u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1814,(R Z5494 u91 91),Z1814,Z1814⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6329 u104 104),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),Z4112,Z7473,(R u7 Z314 7)⟩,⟨(R u7 Z1146 7),Z4989,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5627,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2961 121),Z6722,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4416,Z7602,(R Z515 u43 43)⟩,⟨Z1360,(R (R Z5278 u43 43) u107 107),Z1360,Z1360⟩,⟨Z2262,Z5750,Z2262,Z2262⟩,⟨Z3351,(R Z6845 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z754,Z4653,(R Z7737 u28 28),Z754⟩,⟨Z1640,Z5398,Z1640,Z1640⟩,⟨(R (R Z2505 u104 104) u128 128),Z5850,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3563,Z6985,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,Z7347,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4866 u76 76),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u52 Z1830 52),Z5518,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2831,Z6414,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z331 71),Z4243,Z7508,(R u71 Z331 71)⟩,⟨Z1191,Z5040,Z1191,Z1191⟩,⟨(R u71 Z2019 71),Z5652,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6761,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z615,Z4491,(R Z7633 u28 28),Z615⟩,⟨(R (R Z1470 u30 30) u61 61),Z5312,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5774,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3388,Z6866,Z3388,Z3388⟩⟩,⟨⟨Z798,(R Z4739 u76 76),(R (R Z7759 u28 28) u104 104),Z798⟩,⟨(R u65 Z1698 65),(R Z5429 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z5970,Z2596,Z2596⟩,⟨Z3609,(R Z7011 u104 104),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,Z7209,(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R (R Z4799 u76 76) u91 91),Z7791,(R u65 Z851 65)⟩,⟨Z1746,(R Z5454 u91 91),Z1746,Z1746⟩,⟨(R Z2661 u116 116),Z6054,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z247,Z3879,Z7414,Z247⟩,⟨Z1079,(R Z4896 u76 76),Z1079,Z1079⟩,⟨Z1876,Z5576,Z1876,Z1876⟩,⟨Z2868,(R Z6538 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R Z386 u104 104),(R Z4320 u91 91),Z7539,(R Z386 u104 104)⟩,⟨(R u84 Z1225 84),(R Z5215 u91 91),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2083,Z5681,Z2083,Z2083⟩,⟨Z3230,Z6800,Z3230,Z3230⟩⟩,⟨⟨Z654,Z4580,Z7677,Z654⟩,⟨Z1565,Z5347,Z1565,Z1565⟩,⟨(R Z2427 u43 43),(R (R Z5801 u43 43) u107 107),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3469,Z6923,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,Z7259,(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z4820 u76 76),(R Z7834 u104 104),(R u84 Z904 84)⟩,⟨Z1768,(R (R (R Z5479 u43 43) u91 91) u107 107),Z1768,Z1768⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6218,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨Z293,(R (R (R Z4014 u43 43) u76 76) u107 107),(R Z7449 u28 28),Z293⟩,⟨(R Z1124 u94 94),(R Z4965 u91 91),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1928,Z5606,Z1928,Z1928⟩,⟨(R u57 Z2940 57),(R Z6654 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u74 Z483 74),Z4372,Z7582,(R u74 Z483 74)⟩,⟨(R Z1282 u91 91),Z5246,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u74 Z2177 74),Z5715,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3319,Z6823,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4614 u43 43) u107 107),(R Z7718 u104 104),(R u7 Z723 7)⟩,⟨(R Z1602 u91 91),Z5377,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2461,Z5829,Z2461,Z2461⟩,⟨Z3521,(R Z6961 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3762,Z7309,(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z998 84),(R Z4846 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1818,(R Z5500 u91 91),Z1818,Z1818⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6338,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4203,(R Z7482 u104 104),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5000,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1981 7),Z5635,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2965,(R Z6726 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4435 u43 43) u107 107),(R Z7607 u104 104),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1364 u28 28),Z5292,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R (R Z5755 u43 43) u107 107),Z2282,Z2282⟩,⟨Z3357,Z6850,Z3357,Z3357⟩⟩,⟨⟨Z771,Z4683,(R Z7742 u28 28),Z771⟩,⟨(R (R Z1656 u94 94) u128 128),Z5409,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2535 121),Z5855,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3569,(R Z6992 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z163,Z3837,(R (R Z7357 u28 28) u104 104),Z163⟩,⟨Z1025,(R (R (R Z4871 u43 43) u76 76) u107 107),Z1025,Z1025⟩,⟨(R u52 Z1834 52),(R (R Z5533 u43 43) u107 107),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2848 u53 53),Z6426,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4256 u91 91),Z7513,(R u7 Z335 7)⟩,⟨(R Z1203 u20 20),Z5045,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2024 u104 104),Z5658,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3045 121),Z6770,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z623,Z4516,Z7637,Z623⟩,⟨Z1485,(R (R (R Z5318 u43 43) u91 91) u107 107),Z1485,Z1485⟩,⟨Z2332,Z5780,Z2332,Z2332⟩,⟨Z3427,Z6871,Z3427,Z3427⟩⟩,⟨⟨(R Z805 u76 76),(R Z4748 u76 76),(R Z7765 u28 28),(R Z805 u76 76)⟩,⟨(R u65 Z1704 65),(R (R (R Z5434 u43 43) u91 91) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2610 u116 116),Z5986,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3614,(R Z7022 u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3670,Z7232,(R u1 Z17 1)⟩,⟨Z859,(R (R Z4803 u76 76) u91 91),Z7799,Z859⟩,⟨Z1752,(R (R (R Z5464 u43 43) u91 91) u107 107),Z1752,Z1752⟩,⟨Z2665,Z6074,Z2665,Z2665⟩⟩,⟨⟨Z268,Z3883,Z7420,Z268⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4903 u76 76),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1899,Z5584,Z1899,Z1899⟩,⟨(R u52 Z2884 52),(R (R Z6550 u28 28) u104 104),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z4335 u43 43) u91 91) u107 107),(R Z7547 u104 104),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1232,(R Z5220 u91 91),Z1232,Z1232⟩,⟨(R u121 Z2119 121),Z5692,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6808 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u74 Z683 74),(R (R Z4590 u43 43) u107 107),(R (R Z7692 u28 28) u104 104),(R u74 Z683 74)⟩,⟨Z1577,(R (R Z5354 u43 43) u107 107),Z1577,Z1577⟩,⟨Z2435,(R (R Z5806 u43 43) u107 107),Z2435,Z2435⟩,⟨Z3475,Z6939,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3732,(R Z7267 u104 104),(R u65 Z34 65)⟩,⟨Z910,(R Z4827 u76 76),(R Z7843 u104 104),Z910⟩,⟨Z1788,(R Z5485 u91 91),Z1788,Z1788⟩,⟨(R u117 Z2749 117),Z6298,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z297,(R Z4028 u76 76),Z7455,Z297⟩,⟨Z1129,Z4977,Z1129,Z1129⟩,⟨(R (R Z1948 u46 46) u54 54),Z5616,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6686 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R u74 Z487 74) u76 76),(R (R Z4388 u43 43) u107 107),(R Z7591 u28 28),(R (R u74 Z487 74) u76 76)⟩,⟨(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R Z5259 u43 43) u107 107),(R (R (R Z1314 u10 10) u28 28) u30 30),(R (R (R Z1314 u10 10) u28 28) u30 30)⟩,⟨Z2254,(R (R Z5723 u43 43) u107 107),Z2254,Z2254⟩,⟨Z3326,(R Z6834 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4620 u43 43) u107 107),(R Z7723 u104 104),(R u71 Z739 71)⟩,⟨Z1606,(R (R Z5384 u43 43) u107 107),Z1606,Z1606⟩,⟨(R (R Z2477 u46 46) u64 64),Z5836,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3531,Z6973,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3793,(R Z7322 u28 28),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z1004 84),(R Z4852 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1822,(R Z5507 u91 91),Z1822,Z1822⟩,⟨(R u126 Z2809 126),(R Z6362 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4218 u43 43) u107 107),Z7495,(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),(R (R Z5022 u43 43) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z5640,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6751,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z555,Z4452,(R Z7618 u104 104),Z555⟩,⟨Z1433,Z5298,Z1433,Z1433⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5760 u43 43) u107 107),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3375,Z6856,Z3375,Z3375⟩⟩,⟨⟨Z778,Z4700,(R Z7748 u28 28),Z778⟩,⟨(R u1 Z1663 1),Z5416,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5862,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,(R Z6997 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3860,Z7367,(R u84 Z183 84)⟩,⟨(R Z1047 u53 53),(R Z4877 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u52 Z1838 52),(R (R Z5552 u43 43) u107 107),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u117 Z2852 117),Z6446,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u7 Z339 7),Z4287,(R Z7517 u104 104),(R u7 Z339 7)⟩,⟨(R u84 Z1209 84),Z5054,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2036,Z5666,Z2036,Z2036⟩,⟨Z3071,(R Z6774 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z631,Z4531,(R Z7646 u28 28),Z631⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5324 u91 91),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5787,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3437,Z6878,Z3437,Z3437⟩⟩,⟨⟨(R Z809 u76 76),(R Z4770 u76 76),Z7772,(R Z809 u76 76)⟩,⟨Z1724,(R Z5438 u91 91),Z1724,Z1724⟩,⟨(R u52 Z2619 52),Z5998,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3618,Z7031,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7249 u28 28),(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R (R Z4808 u76 76) u91 91),Z7816,(R Z887 u20 20)⟩,⟨Z1756,(R Z5470 u91 91),Z1756,Z1756⟩,⟨(R u52 Z2671 52),Z6178,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z284,(R Z3976 u76 76),Z7437,Z284⟩,⟨Z1105,(R (R Z4943 u43 43) u107 107),Z1105,Z1105⟩,⟨(R u117 Z1905 117),(R (R Z5589 u43 43) u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6589,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4344 u91 91),Z7556,(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5229,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2136,Z5697,Z2136,Z2136⟩,⟨Z3257,Z6812,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4598 u43 43) u107 107),Z7699,(R u7 Z707 7)⟩,⟨Z1582,Z5361,Z1582,Z1582⟩,⟨(R Z2448 u107 107),(R (R Z5814 u43 43) u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3498,(R Z6949 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,Z7280,(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z4835 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1794,(R Z5489 u91 91),Z1794,Z1794⟩,⟨(R u117 Z2758 117),Z6314,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4048 u76 76),Z7462,(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z4983,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,(R (R Z5622 u43 43) u107 107),Z1957,Z1957⟩,⟨(R u121 Z2953 121),Z6715,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4404,(R Z7596 u28 28),(R u74 Z491 74)⟩,⟨(R Z1336 u94 94),Z5272,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2258,Z5740,Z2258,Z2258⟩,⟨Z3335,(R Z6841 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z746 71),Z4646,Z7731,(R u71 Z746 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5389 u43 43) u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2487,Z5841,Z2487,Z2487⟩,⟨Z3547,Z6978,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3800,Z7334,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1013 84),(R (R (R Z4859 u43 43) u76 76) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u52 Z1826 52),(R (R Z5512 u43 43) u107 107),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u126 Z2816 126),Z6386,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4231,Z7504,(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5031,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1996 7),Z5645,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6757,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z599,Z4472,(R Z7623 u104 104),Z599⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨Z2295,Z5768,Z2295,Z2295⟩,⟨Z3382,Z6860,Z3382,Z3382⟩⟩,⟨⟨Z783,Z4727,(R (R Z7754 u28 28) u104 104),Z783⟩,⟨(R u65 Z1689 65),(R Z5424 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5872,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3593,Z7005,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,(R Z7383 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1056 117),(R Z4886 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1859,Z5560,Z1859,Z1859⟩,⟨Z2856,(R Z6494 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z343 7),Z4293,(R Z7525 u28 28),(R u7 Z343 7)⟩,⟨(R u84 Z1215 84),(R (R Z5199 u43 43) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2044,Z5671,Z2044,Z2044⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z6783 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z641,Z4548,Z7654,Z641⟩,⟨Z1553,Z5334,Z1553,Z1553⟩,⟨(R Z2347 u125 125),(R (R Z5791 u43 43) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3445,Z6909,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R Z4776 u76 76),Z7778,(R u1 Z817 1)⟩,⟨Z1734,(R (R (R Z5445 u43 43) u91 91) u107 107),Z1734,Z1734⟩,⟨Z2651,(R Z6010 u104 104),Z2651,Z2651⟩,⟨Z3633,Z7179,Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38547 ok38547)
