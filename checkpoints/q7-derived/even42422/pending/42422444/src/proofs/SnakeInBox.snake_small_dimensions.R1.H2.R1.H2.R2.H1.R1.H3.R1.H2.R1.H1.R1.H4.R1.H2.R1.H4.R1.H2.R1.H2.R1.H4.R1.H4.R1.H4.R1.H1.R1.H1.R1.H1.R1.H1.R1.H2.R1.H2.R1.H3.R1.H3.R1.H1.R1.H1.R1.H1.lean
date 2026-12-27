import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28281 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8043645207327418089526) (lf 155653) (lf 155653)) (node (lf 532525) (lf 138003608223786) (lf 532525) (lf 532525)) (node (lf 16711950553) (lf 104465953243198) (lf 16711950553) (lf 16711950553)) (lf 3195149)) (node (node (lf 1433745) (lf 136354072559706) (lf 1433745) (lf 1433745)) (node (lf 34638576148527) (lf 1103503968992739416) (lf 34638576148527) (lf 34638576148527)) (lf 15504023779) (lf 3309887)) (node (node (lf 102815008792731) (lf 1130534357749841932) (lf 102815008792731) (lf 102815008792731)) (node (lf 57729259987013) (lf 1071933684510670860) (lf 57729259987013) (lf 57729259987013)) (lf 61030076801067) (lf 3441023)) (node (node (lf 15235080355) (lf 16443179040) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 8560289131788860375062) (lf 130306155323533) (lf 130306155323533)) (lf 1728691) (lf 125357211287616))) (node (node (node (lf 1409359877) (lf 8043645209526441345082) (lf 1409359877) (lf 1409359877)) (node (lf 1499191) (lf 134705745166440) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 1071971072872398928) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3277079)) (node (node (lf 5570224147) (lf 134699301470216) (lf 5570224147) (lf 5570224147)) (node (lf 860289795624386718) (lf 101164197134344) (lf 860289795624386718) (lf 860289795624386718)) (lf 128108474425509) (lf 3293511)) (node (node (lf 15944730714125) (lf 1130517865612050452) (lf 15944730714125) (lf 15944730714125)) (node (lf 57730333745161) (lf 1044936278552674324) (lf 57730333745161) (lf 57730333745161)) (lf 15906676941) (lf 8412535038512355262492)) (node (node (lf 1324114368627269666) (lf 1130494776941264932) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 14027448523) (lf 114361557975072) (lf 14027448523) (lf 14027448523)) (lf 9445854497302812360888) (lf 2031736))) (node (node (node (lf 11074183301) (lf 109964048269376) (lf 11074183301) (lf 11074183301)) (node (lf 135801968320663) (lf 1103496271069052996) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 8781623061066245931070) (lf 778319) (lf 778319)) (lf 3162407)) (node (node (lf 1237015) (lf 1130514566271811592) (lf 1237015) (lf 1237015)) (node (lf 13624713411) (lf 666609712812425228) (lf 13624713411) (lf 13624713411)) (lf 13208364209916567371846) (lf 3391845)) (node (node (lf 2214846487) (lf 138001058545686) (lf 2214846487) (lf 2214846487)) (node (lf 58829979623499) (lf 855766396733489174) (lf 58829979623499) (lf 58829979623499)) (lf 61030076833839) (lf 8633977032190565351452)) (node (node (lf 10994520702001000833058) (lf 1103512761596231716) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 123709085556937) (lf 972891874627551264) (lf 123709085556937) (lf 123709085556937)) (lf 1153058959936815292) (lf 9150404810258172526636))) (node (node (node (lf 112710479126669) (lf 136352864600136) (lf 112710479126669) (lf 112710479126669)) (node (lf 1126004373065261234) (lf 138004279394374) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510223393) (lf 1071978764487606342) (lf 6510223393) (lf 6510223393)) (lf 3309873)) (node (node (lf 14564139145) (lf 1130493675819008012) (lf 14564139145) (lf 14564139145)) (node (lf 125907840344261) (lf 7674539165976971395084) (lf 125907840344261) (lf 125907840344261)) (lf 8121032807) (lf 3424627)) (node (node (lf 35736342749213) (lf 1130494776270176282) (lf 35736342749213) (lf 35736342749213)) (node (lf 1053962173398212802) (lf 7674701301061115166742) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 811059) (lf 128654404042796)) (node (node (lf 1433647) (lf 1130522264866586662) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 999900283486847014) (lf 14698569875) (lf 14698569875)) (lf 3285391) (lf 126455380754476)))) (node (node (node (node (lf 548883) (lf 8486403093894271664182) (lf 548883) (lf 548883)) (node (lf 483379) (lf 138004682096682) (lf 483379) (lf 483379)) (node (lf 6376087627) (lf 1071961177267748926) (lf 6376087627) (lf 6376087627)) (lf 3326221)) (node (node (lf 1695919) (lf 128658162139236) (lf 1695919) (lf 1695919)) (node (lf 4228309023) (lf 1130534362850115672) (lf 4228309023) (lf 4228309023)) (lf 15772475619) (lf 3440961)) (node (node (lf 120409073885339) (lf 137998641659924) (lf 120409073885339) (lf 120409073885339)) (node (lf 44535120453641) (lf 7010438369321756573716) (lf 44535120453641) (lf 44535120453641)) (lf 1630363545429098538) (lf 1277980)) (node (node (lf 6778363941) (lf 138001863180320) (lf 6778363941) (lf 6778363941)) (node (lf 1062963875027648652) (lf 972862187813208090) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16712130791) (lf 125357748158536))) (node (node (node (lf 2483134469) (lf 112162668904506) (lf 2483134469) (lf 2483134469)) (node (lf 105015777091763) (lf 1103489673596534846) (lf 105015777091763) (lf 105015777091763)) (node (lf 745501) (lf 1071978769453793374) (lf 745501) (lf 745501)) (lf 3195163)) (node (node (lf 14161191059) (lf 1103473177297993736) (lf 14161191059) (lf 14161191059)) (node (lf 141300197744825) (lf 1071957875511640072) (lf 141300197744825) (lf 141300197744825)) (lf 130307497435301) (lf 3195211)) (node (node (lf 1946329101) (lf 1103509461987557396) (lf 1946329101) (lf 1946329101)) (node (lf 114912455598217) (lf 972858889278636052) (lf 114912455598217) (lf 114912455598217)) (lf 1957999) (lf 8043618171436002656284)) (node (node (lf 127005338427555) (lf 1103486373316771876) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040714443) (lf 104458302767136) (lf 16040714443) (lf 16040714443)) (lf 2056427) (lf 125359358771296))) (node (node (node (lf 17716813828) (lf 123158187999296) (lf 17716813828) (lf 17716813828)) (node (lf 9076653868811560468630) (lf 1103509465208782916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269373646) (lf 1044942872669372484) (lf 123160269373646) (lf 123160269373646)) (lf 3309863)) (node (node (lf 12282224791) (lf 1130522262853320712) (lf 12282224791) (lf 12282224791)) (node (lf 15235375299) (lf 828743704692031500) (lf 15235375299) (lf 15235375299)) (lf 135805726957799) (lf 3359079)) (node (node (lf 4228112411) (lf 137998776188950) (lf 4228112411) (lf 4228112411)) (node (lf 12175328513094859710530) (lf 828753600967917590) (lf 12175328513094859710530) (lf 12175328513094859710530)) (lf 131407411994799) (lf 125354795368476)) (node (node (lf 1417261) (lf 138001058676774) (lf 1417261) (lf 1417261)) (node (lf 1008921229322191048) (lf 1071975465952673824) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 25636356158) (lf 8412553061706957799468))) (node (node (node (lf 112711552835717) (lf 8634112164368642523208) (lf 112711552835717) (lf 112711552835717)) (node (lf 1126004372998078618) (lf 1130517869235929162) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490641) (lf 8191327260602071187536) (lf 141302345490641) (lf 141302345490641)) (lf 3473717)) (node (node (lf 972878684649324680) (lf 134702523580428) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 1026932878649893058) (lf 828753600296828940) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 66527500738633) (lf 3375481)) (node (node (lf 10625756967207516225564) (lf 1130511268944838682) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 44535388921869) (lf 8781532967083465801750) (lf 44535388921869) (lf 44535388921869)) (lf 2007267) (lf 112162400469046)) (node (node (lf 909359) (lf 1103512761730449446) (lf 909359) (lf 909359)) (node (lf 5973270551) (lf 107764488110122) (lf 5973270551) (lf 5973270551)) (lf 3416479) (lf 8634058105779951190060)))) (node (node (node (node (lf 1335429) (lf 123157516910646) (lf 1335429) (lf 1335429)) (node (lf 12282388643) (lf 16443179078) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 114361557975110) (lf 52232909905947) (lf 52232909905947)) (lf 3260687)) (node (node (lf 14026940553) (lf 9150621013826612281444) (lf 14026940553) (lf 14026940553)) (node (lf 106115691405471) (lf 1103512766159634536) (lf 106115691405471) (lf 106115691405471)) (lf 15772442787) (lf 3195205)) (node (node (lf 981871590655615122) (lf 1130494775867523092) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 48933703852101) (lf 81368558338068) (lf 48933703852101) (lf 48933703852101)) (lf 9224444023324234498250) (lf 7084324429206577840156)) (node (node (lf 125905692565637) (lf 138002265882656) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 1044919782925189146) (lf 6376005711) (lf 6376005711)) (lf 2039929) (lf 119860458373196))) (node (node (node (lf 4630814725) (lf 128655343566906) (lf 4630814725) (lf 4630814725)) (node (lf 135802505339063) (lf 1130514569895690302) (lf 135802505339063) (lf 135802505339063)) (node (lf 1567305452923486236) (lf 972881979022819390) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3178785)) (node (node (lf 12013756563) (lf 138001058430984) (lf 12013756563) (lf 12013756563)) (node (lf 140750441922748) (lf 936823494653034504) (lf 140750441922748) (lf 140750441922748)) (lf 9003074083391570215076) (lf 3244369)) (node (node (lf 103914386137229) (lf 134700240994326) (lf 103914386137229) (lf 103914386137229)) (node (lf 128107668971721) (lf 8781587009179482718228) (lf 128107668971721) (lf 128107668971721)) (lf 7449960495) (lf 105563585773596)) (node (node (lf 126455515504802) (lf 1103492970386636836) (lf 126455515504802) (lf 126455515504802)) (node (lf 53331750412361) (lf 972885277557686304) (lf 53331750412361) (lf 53331750412361)) (lf 2056429) (lf 136354743648356))) (node (node (node (lf 13490069641) (lf 8265123235300205346880) (lf 13490069641) (lf 13490069641)) (node (lf 136352328261814) (lf 134703730999366) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269275294) (lf 1044946171204288582) (lf 123160269275294) (lf 123160269275294)) (lf 3244331)) (node (node (lf 12416376981) (lf 1130531058946473992) (lf 12416376981) (lf 12416376981)) (node (lf 11953832472922519257092) (lf 7453151215494289850380) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 135805726941351) (lf 3441003)) (node (node (lf 6375858207) (lf 1130522263792844822) (lf 6375858207) (lf 6375858207)) (node (lf 129206375243971) (lf 855785094336987158) (lf 129206375243971) (lf 129206375243971)) (lf 131407344681134) (lf 102266124582956)) (node (node (lf 3020201997) (lf 1130511269750145062) (lf 3020201997) (lf 3020201997)) (node (lf 1008921229322158224) (lf 8560172045895129923620) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17248821441) (lf 8486367059599694495788))) (node (node (node (lf 918828891648401540) (lf 125358016593996) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12953559213) (lf 1103509465611436106) (lf 12953559213) (lf 12953559213)) (node (lf 140752589668560) (lf 8781695132953935151192) (lf 140752589668560) (lf 140752589668560)) (lf 3424567)) (node (node (lf 32437539397651) (lf 1103492968776024076) (lf 32437539397651) (lf 32437539397651)) (node (lf 1026932878448541828) (lf 936849886958714892) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 128108608659657) (lf 3473785)) (node (node (lf 2617548835) (lf 1130522264061280282) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 1071939182068809750) (lf 44535388872717) (lf 44535388872717)) (lf 2023651) (lf 128655075131446)) (node (node (lf 4228243495) (lf 138001460477994) (lf 4228243495) (lf 4228243495)) (node (lf 1540282755513466902) (lf 114354578571306) (lf 1540282755513466902) (lf 1540282755513466902)) (lf 3383707) (lf 102266795671606)))) (node (node (node (node (lf 1597603) (lf 136351656640566) (lf 1597603) (lf 1597603)) (node (lf 20669939748) (lf 138002669437008) (lf 20669939748) (lf 20669939748)) (node (lf 122610245001371) (lf 1044946176573243466) (lf 122610245001371) (lf 122610245001371)) (lf 3227925)) (node (node (lf 1812111379) (lf 1130484879457419272) (lf 1812111379) (lf 1812111379)) (node (lf 864796144299327662) (lf 828743704423596040) (lf 864796144299327662) (lf 864796144299327662)) (lf 1603338648727339044) (lf 3162439)) (node (node (lf 1286173) (lf 1130507970007253012) (lf 1286173) (lf 1286173)) (node (lf 57729259970569) (lf 1071938082556952596) (lf 57729259970569) (lf 57729259970569)) (lf 1126030764498763978) (lf 6863008536317934354460)) (node (node (lf 125355399856260) (lf 138003608223776) (lf 125355399856260) (lf 125355399856260)) (node (lf 7449731147) (lf 101166210138144) (lf 7449731147) (lf 7449731147)) (lf 206716307046488) (lf 1835104))) (node (node (node (lf 13221568645) (lf 8634085135074296856634) (lf 13221568645) (lf 13221568645)) (node (lf 105015642841239) (lf 1103509464806129726) (lf 105015642841239) (lf 105015642841239)) (node (lf 794719) (lf 7969930293024530235454) (lf 794719) (lf 794719)) (lf 3326241)) (node (node (lf 1243008891726479364) (lf 1130511267736879112) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4765294659) (lf 8560226073697495678984) (lf 4765294659) (lf 4765294659)) (lf 61029942616103) (lf 3178845)) (node (node (lf 846763051944411276) (lf 1103473178237517846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1044949476249731208) (lf 7010456384819777716246) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 909391) (lf 7527172387765978988572)) (node (node (lf 58827831877675) (lf 1103500666968145956) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396644407632502292552) (lf 118753161953312) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 2105533) (lf 7084369473998944649260))) (node (node (node (lf 1206988891270258692) (lf 8633995070778330677320) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1414164371814629418) (lf 134704670638150) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018385) (lf 1044949469739221062) (lf 53332690018385) (lf 53332690018385)) (lf 3178801)) (node (node (lf 14564139159) (lf 1130484879725854732) (lf 14564139159) (lf 14564139159)) (node (lf 11953940561512800755716) (lf 8559955859918876213260) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1108016365720846502) (lf 3457393)) (node (node (lf 12819095703) (lf 1130531059885998102) (lf 12819095703) (lf 12819095703)) (node (lf 981897982156300482) (lf 1044936278686892054) (lf 981897982156300482) (lf 981897982156300482)) (lf 909417) (lf 1409068)) (node (node (lf 129754989961380) (lf 1130514568285077542) (lf 129754989961380) (lf 129754989961380)) (node (lf 680003) (lf 101166210400294) (lf 680003) (lf 680003)) (lf 3195139) (lf 8486421102795223040044))) (node (node (node (lf 647199) (lf 8634112166567665778764) (lf 647199) (lf 647199)) (node (lf 35738356244535) (lf 1130525566220091472) (lf 35738356244535) (lf 35738356244535)) (lf 7181475939) (lf 3522875)) (node (node (lf 10404224882845128286226) (lf 1103500665357533196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12027736546106405347394) (lf 8560172032700990390284) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 136355080093924) (lf 3416479)) (node (node (lf 11208532131) (lf 137999715434528) (lf 11208532131) (lf 11208532131)) (node (lf 112713566560397) (lf 8560226081394077073430) (lf 112713566560397) (lf 112713566560397)) (lf 2056403) (lf 125356808634426)) (node (node (lf 16040452263) (lf 16844898346) (lf 16040452263) (lf 16040452263)) (node (lf 8120901705) (lf 972891874627551274) (lf 8120901705) (lf 8120901705)) (lf 3260681) (lf 9150422830154240180278))))) (node (node (node (node (node (lf 286725) (lf 8633941017687197483062) (lf 286725) (lf 286725)) (node (lf 167130062766124) (lf 134705744511018) (lf 167130062766124) (lf 167130062766124)) (node (lf 16711885001) (lf 936853188446388286) (lf 16711885001) (lf 16711885001)) (lf 3244301)) (node (node (lf 1695889) (lf 125359358771296) (lf 1695889) (lf 1695889)) (node (lf 4228341815) (lf 1103509466550960216) (lf 4228341815) (lf 4228341815)) (lf 15772459235) (lf 3350935)) (node (node (lf 120407194837147) (lf 1103464382010146836) (lf 120407194837147) (lf 120407194837147)) (node (lf 40136939708425) (lf 7969930265536739541004) (lf 40136939708425) (lf 40136939708425)) (lf 61030076604459) (lf 3539327)) (node (node (lf 1017911383462019235) (lf 16845832224) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1062963875027697860) (lf 8781650060673777647638) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 9224480056518695862450) (lf 126456722931776))) (node (node (node (lf 2483101701) (lf 8633941019886220738618) (lf 2483101701) (lf 2483101701)) (node (lf 34638307581975) (lf 138004280049768) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020317460381850) (lf 1044953873154637912) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3293463)) (node (node (lf 10134659219) (lf 137997836353544) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 936849886690279432) (lf 1581121) (lf 1581121)) (lf 125909316706469) (lf 3342663)) (node (node (lf 1946378261) (lf 1103500665894404116) (lf 1946378261) (lf 1946378261)) (node (lf 99135754527523827993837576) (lf 882786895523250196) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906676909) (lf 7084387479601361141788)) (node (node (lf 1324114369164197927) (lf 134701180600356) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 14966989007) (lf 118759604551712) (lf 14966989007) (lf 14966989007)) (lf 9445854497302812229816) (lf 125358956118106))) (node (node (node (lf 13221666949) (lf 112163071557696) (lf 13221666949) (lf 13221666949)) (node (lf 9076653869361651925158) (lf 1130517868833275972) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778271) (lf 8781695118660283990078) (lf 778271) (lf 778271)) (lf 3211559)) (node (node (lf 3691175955) (lf 1103496267042521096) (lf 3691175955) (lf 3691175955)) (node (lf 14161584323) (lf 6051198665889813790732) (lf 14161584323) (lf 14161584323)) (lf 13208364209916567371814) (lf 3424613)) (node (node (lf 4228128799) (lf 1103486372377247766) (lf 4228128799) (lf 4228128799)) (node (lf 58829979639883) (lf 936831191234117654) (lf 58829979639883) (lf 58829979639883)) (lf 7449960527) (lf 112160655638556)) (node (node (lf 10994736874783114616866) (lf 1130534359360454692) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 114912724066449) (lf 999913472794427424) (lf 114912724066449) (lf 114912724066449)) (lf 7449862207) (lf 7084387488397454164012))) (node (node (node (lf 112711552868493) (lf 8486511190180933402696) (lf 112711552868493) (lf 112711552868493)) (node (lf 9224227824150620029082) (lf 134706147213382) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332287299617) (lf 1071984262045827142) (lf 53332287299617) (lf 53332287299617)) (lf 3375413)) (node (node (lf 101165137297544) (lf 1130494775330652172) (lf 101165137297544) (lf 101165137297544)) (node (lf 112713432342661) (lf 7969687071156861091852) (lf 112713432342661) (lf 112713432342661)) (lf 7047274569) (lf 3473779)) (node (node (lf 53330676293661) (lf 137999044395034) (lf 53330676293661) (lf 53330676293661)) (node (lf 1679437) (lf 8560145016600784257046) (lf 1679437) (lf 1679437)) (lf 203416228479026) (lf 136350985551916)) (node (node (lf 385067) (lf 1103503965637296166) (lf 385067) (lf 385067)) (node (lf 119860928987282) (lf 1044936279760633894) (lf 119860928987282) (lf 119860928987282)) (lf 3293443) (lf 128654404042796)))) (node (node (node (node (lf 548899) (lf 8633977046484216512566) (lf 548899) (lf 548899)) (node (lf 417827) (lf 134702926594110) (lf 417827) (lf 417827)) (node (lf 6376087579) (lf 972885284000301124) (lf 6376087579) (lf 6376087579)) (lf 3162383)) (node (node (lf 113261375897744) (lf 136354743648356) (lf 113261375897744) (lf 113261375897744)) (node (lf 96111964126363120197550110) (lf 1103509466953613406) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15504007363) (lf 3522881)) (node (node (lf 120409073901723) (lf 1103472078591655956) (lf 120409073901723) (lf 120409073901723)) (node (lf 57730333745223) (lf 7674521155976508391444) (lf 57730333745223) (lf 57730333745223)) (lf 1630363545428901930) (lf 125354795368476)) (node (node (lf 6778298373) (lf 16442245152) (lf 6778298373) (lf 6778298373)) (node (lf 1695823) (lf 828753601236353050) (lf 1695823) (lf 1695823)) (lf 16712130743) (lf 128656283091016))) (node (node (node (lf 4630618117) (lf 8043699252721969889338) (lf 4630618117) (lf 4630618117)) (node (lf 101717107957927) (lf 1130511271360757822) (lf 101717107957927) (lf 101717107957927)) (node (lf 794701) (lf 1071984267011932264) (lf 794701) (lf 794701)) (lf 3244315)) (node (node (lf 10403111059) (lf 1130494775062216712) (lf 10403111059) (lf 10403111059)) (node (lf 106115624304824) (lf 882780298453483528) (lf 106115624304824) (lf 106115624304824)) (lf 9003074085041039229124) (lf 3342667)) (node (node (lf 86322065875085) (lf 1130531059751780372) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107668906181) (lf 1044916484390305812) (lf 128107668906181) (lf 128107668906181)) (lf 7449960551) (lf 8412553052910864777244)) (node (node (lf 127005875298467) (lf 1103489671851704356) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040845519) (lf 936853181466918944) (lf 16040845519) (lf 16040845519)) (lf 2056411) (lf 128657893703776))) (node (node (node (lf 145140366778372) (lf 126456722931776) (lf 145140366778372) (lf 145140366778372)) (node (lf 12953526455) (lf 1130531062973005892) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708908190) (lf 1071964470836248644) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326247)) (node (node (lf 100615985488019) (lf 1103503963624030216) (lf 100615985488019) (lf 100615985488019)) (node (lf 1017928978064244931) (lf 7010429357724455305228) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 131407277777063) (lf 3457383)) (node (node (lf 6375596059) (lf 1130514567211335702) (lf 6375596059) (lf 6375596059)) (node (lf 12175328519692063694914) (lf 936831191234199574) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 131407344877774) (lf 136349911810076)) (node (node (lf 3020251173) (lf 1103486373450989606) (lf 3020251173) (lf 3020251173)) (node (lf 8265082710607389065360) (lf 828753601907441700) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 210014103650366) (lf 8633913990591875072044))) (node (node (node (lf 112711552966797) (lf 9150620998433449492552) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953559227) (lf 1103500669518282826) (lf 12953559227) (lf 12953559227)) (node (lf 141302345441489) (lf 8560262142076933308496) (lf 141302345441489) (lf 141302345441489)) (lf 3522869)) (node (node (lf 118759605059720) (lf 1130507969470382092) (lf 118759605059720) (lf 118759605059720)) (node (lf 918844288368394372) (lf 1071933684510441484) (lf 918844288368394372) (lf 918844288368394372)) (lf 8121032777) (lf 3408249)) (node (node (lf 1297089473536073758) (lf 137999044624410) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 5167996997) (lf 936831191234428950) (lf 5167996997) (lf 5167996997)) (lf 2007251) (lf 1490998)) (node (node (lf 3154468903) (lf 1130534359494672422) (lf 3154468903) (lf 3154468903)) (node (lf 6376022087) (lf 12348604458) (lf 6376022087) (lf 6376022087)) (lf 3449251) (lf 8634112148975479734316)))) (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (node (lf 12282388627) (lf 16845832262) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 118759604551750) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 114358941221000) (lf 9150639029324633423974) (lf 114358941221000) (lf 114358941221000)) (node (lf 105015911309487) (lf 1130534363923857512) (lf 105015911309487) (lf 105015911309487)) (lf 1876069) (lf 3227973)) (node (node (lf 981886983952629915) (lf 137998641741844) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 44535120437257) (lf 936830091722489876) (lf 44535120437257) (lf 44535120437257)) (lf 1126030764565946594) (lf 94568469331996)) (node (node (lf 94569074278532) (lf 138002668584992) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449747535) (lf 1071941381092065306) (lf 7449747535) (lf 7449747535)) (lf 206716307046488) (lf 125358016593996))) (node (node (node (lf 9463472261) (lf 8265123232001670463546) (lf 9463472261) (lf 9463472261)) (node (lf 101717107859607) (lf 1130517868430622782) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 1044939574134489150) (lf 1826911) (lf 1826911)) (lf 3211553)) (node (node (lf 14161240211) (lf 1103486371437723656) (lf 14161240211) (lf 14161240211)) (node (lf 140750441922744) (lf 972852292208869384) (lf 140750441922744) (lf 140750441922744)) (lf 9003074085041038983332) (lf 3260753)) (node (node (lf 86321998758028) (lf 137998775877654) (lf 86321998758028) (lf 86321998758028)) (node (lf 119311039013001) (lf 8560262109091584475156) (lf 119311039013001) (lf 119311039013001)) (lf 909415) (lf 8043645193033766928412)) (node (node (lf 126456052375714) (lf 1130514568150859812) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436465225) (lf 999906875724562464) (lf 5436465225) (lf 5436465225)) (lf 2056381) (lf 128658296356966))) (node (node (node (lf 109960827576452) (lf 8634112159970596012096) (lf 109960827576452) (lf 109960827576452)) (node (lf 1531963) (lf 138002265882694) (lf 1531963) (lf 1531963)) (node (lf 122610177917086) (lf 1071967769371164742) (lf 122610177917086) (lf 122610177917086)) (lf 3260715)) (node (node (lf 14563860629) (lf 1103512759717183496) (lf 14563860629) (lf 14563860629)) (node (lf 97926681079912863791333380) (lf 7674512144379207122956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1108016365787996386) (lf 3285391)) (node (node (lf 10671579287) (lf 1103503964563554326) (lf 10671579287) (lf 10671579287)) (node (lf 129207314784459) (lf 882806692101259286) (lf 129207314784459) (lf 129207314784459)) (lf 131407076245678) (lf 105564659515436)) (node (node (lf 103915460010125) (lf 134701315047462) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229187940496) (lf 101166210170918) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 141303889002688) (lf 109962706092076))) (node (node (node (lf 918828892453732493) (lf 126457528238156) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12953559197) (lf 1103512764146368586) (lf 12953559197) (lf 12953559197)) (lf 140752589619408) (lf 3522871)) (node (node (lf 50031738724379) (lf 1130514566540247052) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026932878649892996) (lf 972878683977744396) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 136904835915977) (lf 3539321)) (node (node (lf 2885984291) (lf 1130525562596212762) (lf 2885984291) (lf 2885984291)) (node (lf 5167947789) (lf 8560199059796312801302) (lf 5167947789) (lf 5167947789)) (lf 2023635) (lf 105565599039546)) (node (node (lf 7449468967) (lf 134703328297002) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 127550328717354) (lf 1777753) (lf 1777753)) (lf 3178761) (lf 8043618185729653817398)))) (node (node (node (node (lf 106663500726404) (lf 8634103147273783115830) (lf 106663500726404) (lf 106663500726404)) (node (lf 20669939732) (lf 134704671424600) (lf 20669939732) (lf 20669939732)) (node (lf 120410684874907) (lf 972891881070067792) (lf 120410684874907) (lf 120410684874907)) (lf 3162391)) (node (node (lf 3422724115) (lf 1103464381204840456) (lf 3422724115) (lf 3422724115)) (node (lf 864796144299327646) (lf 101164196823048) (lf 864796144299327646) (lf 864796144299327646)) (lf 13134550210374361710628) (lf 3211591)) (node (node (lf 18143888236565) (lf 1103489670777962516) (lf 18143888236565) (lf 18143888236565)) (node (lf 57730333810761) (lf 882806691967041556) (lf 57730333810761) (lf 57730333810761)) (lf 15906726117) (lf 7084369465202851627036)) (node (node (lf 125355869642884) (lf 134705744511008) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989319) (lf 130849266024480) (lf 6375989319) (lf 6375989319)) (lf 141303956185273) (lf 1867876))) (node (node (node (lf 10000375941) (lf 8634103149472806371386) (lf 10000375941) (lf 10000375941)) (node (lf 100617327796375) (lf 1130531062570352702) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 8191291221909447508030) (lf 778331) (lf 778331)) (lf 3195173)) (node (node (lf 10537312403) (lf 134699301781512) (lf 10537312403) (lf 10537312403)) (node (lf 5033730115) (lf 8560262102494514708488) (lf 5033730115) (lf 5033730115)) (lf 57731273252903) (lf 3318163)) (node (node (lf 103364630315148) (lf 1130494776001740822) (lf 103364630315148) (lf 103364630315148)) (node (lf 1044953874296242312) (lf 7674539171474529533974) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 909359) (lf 109961632350236)) (node (node (lf 32438747488291) (lf 1103503965503078436) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912858317001) (lf 122052099489824) (lf 114912858317001) (lf 114912858317001)) (lf 2007277) (lf 100067101294636))) (node (node (node (lf 1207006483456303108) (lf 123158724870216) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 1414164371814629402) (lf 134705073340486) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690018337) (lf 1071971067906097222) (lf 53332690018337) (lf 53332690018337)) (lf 3211569)) (node (node (lf 12416360585) (lf 1130488178260787212) (lf 12416360585) (lf 12416360585)) (node (lf 112713432342723) (lf 8781316788803793485836) (lf 112713432342723) (lf 112713432342723)) (lf 1908841) (lf 3482023)) (node (node (lf 14966579351) (lf 1130534358420930582) (lf 14966579351) (lf 14966579351)) (node (lf 1053955576194228418) (lf 1071957876451164182) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 909393) (lf 119858310889516)) (node (node (lf 129753983254668) (lf 1103496269055787046) (lf 129753983254668) (lf 129753983254668)) (node (lf 679955) (lf 909828290939273254) (lf 679955) (lf 679955)) (lf 3219847) (lf 119858310889516))) (node (node (node (lf 647215) (lf 123159932829786) (lf 647215) (lf 647215)) (node (lf 35738356244527) (lf 1103509466014089296) (lf 35738356244527) (lf 35738356244527)) (lf 6778806339) (lf 3162431)) (node (node (lf 10404368998033204142098) (lf 1130525561656688652) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1646665) (lf 936825693676290060) (lf 1646665) (lf 1646665)) (lf 136355080093896) (lf 3359103)) (node (node (lf 12013838499) (lf 134701314785312) (lf 12013838499) (lf 12013838499)) (node (lf 130305886871693) (lf 8781587010278994346006) (lf 130305886871693) (lf 130305886871693)) (lf 2056371) (lf 126456320278586)) (node (node (lf 16040583343) (lf 138002265882666) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 1044953867785797674) (lf 66526963769417) (lf 66526963769417)) (lf 3293449) (lf 7379562420672666271798))))) (node (node (node (node (node (lf 548869) (lf 9150449851752004452406) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 138004279394346) (lf 1466419) (lf 1466419)) (node (lf 136354476007624) (lf 972881985465417790) (lf 136354476007624) (lf 136354476007624)) (lf 3260685)) (node (node (lf 1433759) (lf 128657893703776) (lf 1433759) (lf 1433759)) (node (lf 4228341791) (lf 1130531064315183192) (lf 4228341791) (lf 4228341791)) (lf 15369789635) (lf 3375425)) (node (node (lf 102814874558611) (lf 1130485979774369812) (lf 102814874558611) (lf 102814874558611)) (node (lf 48933703852103) (lf 8781587004781436207116) (lf 48933703852103) (lf 48933703852103)) (lf 58830516477995) (lf 94568469331996)) (node (node (lf 1351717) (lf 138001460477984) (lf 1351717) (lf 1351717)) (node (lf 1062963875027697804) (lf 8781695096670051434518) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2040053) (lf 128655746220096))) (node (node (node (lf 4630585349) (lf 9150449853951027707962) (lf 4630585349) (lf 4630585349)) (node (lf 1396149973036711974) (lf 134706147819630) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 794715) (lf 1071975470918910040) (lf 794715) (lf 794715)) (lf 3326231)) (node (node (lf 10403094675) (lf 1103472077786349576) (lf 10403094675) (lf 10403094675)) (node (lf 4362592289) (lf 972878683709308936) (lf 4362592289) (lf 4362592289)) (lf 130307766132933) (lf 3424585)) (node (node (lf 18143888187405) (lf 1130522263658627092) (lf 18143888187405) (lf 18143888187405)) (node (lf 119311039013061) (lf 7969876226739257507860) (lf 119311039013061) (lf 119311039013061)) (lf 15906480301) (lf 7527109337371195686940)) (node (node (lf 10847144912193109418018) (lf 137999715483684) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16040730831) (lf 127555697704992) (lf 16040730831) (lf 16040730831)) (lf 9187586568371679461560) (lf 128657491050586))) (node (node (node (lf 13221798021) (lf 8265060184905422045248) (lf 13221798021) (lf 13221798021)) (node (lf 9076653869361651925142) (lf 1103500669115629636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195727) (lf 936856480001867844) (lf 123710025195727) (lf 123710025195727)) (lf 3227943)) (node (node (lf 1252030385236402194) (lf 1130517864806744072) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 15235326147) (lf 6124985642184786214924) (lf 15235326147) (lf 15235326147)) (lf 131407277777123) (lf 3457381)) (node (node (lf 6375612447) (lf 1130507970141470742) (lf 6375612447) (lf 6375612447)) (node (lf 58829979607107) (lf 1044917583901622294) (lf 58829979607107) (lf 58829979607107)) (lf 7449927759) (lf 119857237147676)) (node (node (lf 10994736881380318609451) (lf 137999849701414) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 123709085556881) (lf 1071971067906097184) (lf 123709085556881) (lf 123709085556881)) (lf 25636487262) (lf 102266124582956))) (node (node (node (lf 95118293049477) (lf 8486529204579442917448) (lf 95118293049477) (lf 95118293049477)) (node (lf 1126004373065261210) (lf 138004682096710) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 123710025179345) (lf 8781587038866296668234) (lf 123710025179345) (lf 123710025179345)) (lf 3391797)) (node (node (lf 118757323341960) (lf 134699569987596) (lf 118757323341960) (lf 118757323341960)) (node (lf 125907571875973) (lf 972854491231813644) (lf 125907571875973) (lf 125907571875973)) (lf 8121032805) (lf 3506547)) (node (node (lf 1297071879269629980) (lf 138001058578458) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 44535388921925) (lf 8781505945485701529622) (lf 44535388921925) (lf 44535388921925)) (lf 2023669) (lf 102266795671606)) (node (node (lf 385063) (lf 1130525563401519142) (lf 385063) (lf 385063)) (node (lf 6376071239) (lf 1071957877524906022) (lf 6376071239) (lf 6376071239)) (lf 3318163) (lf 136350985551916)))) (node (node (node (node (lf 1161964990027153412) (lf 112162400469046) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3959873587) (lf 138001461477438) (lf 3959873587) (lf 3959873587)) (node (lf 6107521051) (lf 1044942878038360132) (lf 6107521051) (lf 6107521051)) (lf 3211535)) (node (node (lf 9731940489) (lf 136355146301546) (lf 9731940489) (lf 9731940489)) (node (lf 106115691405495) (lf 1130531064717836382) (lf 106115691405495) (lf 106115691405495)) (lf 15504007331) (lf 3547567)) (node (node (lf 120409073868947) (lf 1130493676355878932) (lf 120409073868947) (lf 120409073868947)) (node (lf 48933166964745) (lf 7969687075554907602964) (lf 48933166964745) (lf 48933166964745)) (lf 131407546245323) (lf 136349911810076)) (node (node (lf 10773348923200854310916) (lf 16844898336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436465227) (lf 1044936278955327514) (lf 5436465227) (lf 5436465227)) (lf 16577781943) (lf 136352864600136))) (node (node (node (lf 2483200005) (lf 119859250413626) (lf 2483200005) (lf 2483200005)) (node (lf 105015777091751) (lf 134702925660222) (lf 105015777091751) (lf 105015777091751)) (node (lf 794653) (lf 882809985267433534) (lf 794653) (lf 794653)) (lf 3277083)) (node (node (lf 12013723795) (lf 137997836435464) (lf 12013723795) (lf 12013723795)) (node (lf 1153027620231151800) (lf 7969876220142187741192) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9003074085041039229092) (lf 3178833)) (node (node (lf 103914386186389) (lf 1130534358286712852) (lf 103914386186389) (lf 103914386186389)) (node (lf 119310502109321) (lf 1071938082557181972) (lf 119310502109321) (lf 119310502109321)) (lf 909419) (lf 8633913981795782049820)) (node (node (lf 127005875364007) (lf 134701180829732) (lf 127005875364007) (lf 127005875364007)) (node (lf 1071978771065200842) (lf 972881979022753824) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2056379) (lf 126459138850916))) (node (node (node (lf 145140366778372) (lf 128655746220096) (lf 145140366778372) (lf 145140366778372)) (node (lf 16711622839) (lf 1103512763743715396) (lf 16711622839) (lf 16711622839)) (node (lf 123160269373598) (lf 8560262135479863541828) (lf 123160269373598) (lf 123160269373598)) (lf 3162411)) (node (node (lf 100066162565266) (lf 1130525561388253192) (lf 100066162565266) (lf 100066162565266)) (node (lf 1613893) (lf 7231790286609372577804) (lf 1613893) (lf 1613893)) (lf 135805324288167) (lf 3228009)) (node (node (lf 4228112407) (lf 1130517865746268182) (lf 4228112407) (lf 4228112407)) (node (lf 120410416455883) (lf 1044917583901704214) (lf 120410416455883) (lf 120410416455883)) (lf 131407344877742) (lf 8634103132980131954716)) (node (node (lf 3020251149) (lf 1130507971215212582) (lf 3020251149) (lf 3020251149)) (node (lf 941365585509941392) (lf 101166075953188) (lf 941365585509941392) (lf 941365585509941392)) (lf 17249018081) (lf 105564659515436))) (node (node (node (lf 774704907479523460) (lf 119860458373196) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12685107373) (lf 1130522267282505802) (lf 12685107373) (lf 12685107373)) (node (lf 123709958062288) (lf 8781623070961850581072) (lf 123709958062288) (lf 123709958062288)) (lf 3359031)) (node (node (lf 118759605043336) (lf 134699570216972) (lf 118759605043336) (lf 118759605043336)) (node (lf 8412634141899923931268) (lf 882806691430170636) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282196222757368004680) (lf 3424633)) (node (node (lf 1297089473536073756) (lf 1130514567479771162) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 42336231399437) (lf 972859988790263830) (lf 42336231399437) (lf 42336231399437)) (lf 2007219) (lf 123157516910646)) (node (node (lf 4228243499) (lf 16443179050) (lf 4228243499) (lf 4228243499)) (node (lf 6376022039) (lf 127555697705002) (lf 6376022039) (lf 6376022039)) (lf 3482023) (lf 7379535399074901999670)))) (node (node (node (node (lf 1335443) (lf 126456051843126) (lf 1335443) (lf 1335443)) (node (lf 12550824099) (lf 138002266783818) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 127555697705030) (lf 122610245066955) (lf 122610245066955)) (lf 3326223)) (node (node (lf 1204243) (lf 1103458883646619656) (lf 1204243) (lf 1204243)) (node (lf 105015911309471) (lf 5460866824533992112136) (lf 105015911309471) (lf 105015911309471)) (lf 57731139018789) (lf 3260741)) (node (node (lf 981886983818403986) (lf 134702523645972) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 57730333745221) (lf 972858889278324756) (lf 57730333745221) (lf 57730333745221)) (lf 1126030764565946570) (lf 8043555121041219354652)) (node (node (lf 125355869642914) (lf 134704670638112) (lf 125355869642914) (lf 125355869642914)) (node (lf 5302214727) (lf 7674755346455666966554) (lf 5302214727) (lf 5302214727)) (lf 25233924200) (lf 128656551526476))) (node (node (node (lf 10000343173) (lf 8486484160886587736122) (lf 10000343173) (lf 10000343173)) (node (lf 135802102669479) (lf 1130522266477199422) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510338139) (lf 1071961172301365310) (lf 6510338139) (lf 6510338139)) (lf 3244321)) (node (node (lf 7748434236364146507923) (lf 1130507969201946632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441906360) (lf 1044909887320539144) (lf 140750441906360) (lf 140750441906360)) (lf 1892455) (lf 3342673)) (node (node (lf 103364630364308) (lf 1103472078725873686) (lf 103364630364308) (lf 103364630364308)) (node (lf 128107132035209) (lf 8781623037976501747732) (lf 128107132035209) (lf 128107132035209)) (lf 7449927759) (lf 8486367050803601473564)) (node (node (lf 1035927981531652258) (lf 1103496268921569316) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6510223437) (lf 1044942872669356064) (lf 6510223437) (lf 6510223437)) (lf 2105589) (lf 136354877866086))) (node (node (node (lf 1155085) (lf 112163608428616) (lf 1155085) (lf 1155085)) (node (lf 34638576115755) (lf 134704133701702) (lf 34638576115755) (lf 34638576115755)) (node (lf 1843297) (lf 972891874627551302) (lf 1843297) (lf 1843297)) (lf 3309867)) (node (node (lf 12416376969) (lf 1130534357481406472) (lf 12416376969) (lf 12416376969)) (node (lf 11953940559313576148996) (lf 7969660049559096819724) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 9076870068535266394278) (lf 3375473)) (node (node (lf 12819095707) (lf 1130525562327777302) (lf 12819095707) (lf 12819095707)) (node (lf 129207314800843) (lf 101165136658454) (lf 129207314800843) (lf 129207314800843)) (lf 1076488969238724782) (lf 109962706092076)) (node (node (lf 130303739076749) (lf 137999849930790) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728595) (lf 855785095410728998) (lf 1728595) (lf 1728595)) (lf 3162371) (lf 8486403088396713525292))) (node (node (node (lf 918828892453707908) (lf 128656551526476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12684992669) (lf 1130534361910591562) (lf 12684992669) (lf 12684992669)) (lf 1859683) (lf 3359035)) (node (node (lf 50031738740763) (lf 1103496267310956556) (lf 50031738740763) (lf 50031738740763)) (node (lf 56630151028807) (lf 1044936278015803404) (lf 56630151028807) (lf 56630151028807)) (lf 136904835899593) (lf 3187075)) (node (node (lf 2886000675) (lf 1130534358689366042) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 7969930271034297679894) (lf 114912724082885) (lf 114912724082885)) (lf 2023603) (lf 1523770)) (node (node (lf 7449600047) (lf 138001863180330) (lf 7449600047) (lf 7449600047)) (node (lf 6510288969) (lf 130849266253866) (lf 6510288969) (lf 6510288969)) (lf 3211529) (lf 8412553067204515938358)))) (node (node (node (node (lf 1089541) (lf 7379562422871689527354) (lf 1089541) (lf 1089541)) (node (lf 169328146415636) (lf 134705074077790) (lf 169328146415636) (lf 169328146415636)) (node (lf 1126021967331868874) (lf 999913478834339920) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3211543)) (node (node (lf 5570207763) (lf 1130485978969063432) (lf 5570207763) (lf 5570207763)) (node (lf 864796144299262110) (lf 828753600028393480) (lf 864796144299262110) (lf 864796144299262110)) (lf 1603338648727093284) (lf 3227975)) (node (node (lf 18143888236557) (lf 137998641971220) (lf 18143888236557) (lf 18143888236557)) (node (lf 48933703852041) (lf 101165002440724) (lf 48933703852041) (lf 48933703852041)) (lf 15906726093) (lf 7527091322972686172188)) (node (node (lf 1368103) (lf 138004682096672) (lf 1368103) (lf 1368103)) (node (lf 7449731143) (lf 107764488110112) (lf 7449731143) (lf 7449731143)) (lf 136904835801273) (lf 1884262))) (node (node (node (lf 11074117765) (lf 8634112156672061128762) (lf 11074117765) (lf 11074117765)) (node (lf 105015642742935) (lf 1130534361105285182) (lf 105015642742935) (lf 105015642742935)) (node (lf 6376087631) (lf 8191327250706466537534) (lf 6376087631) (lf 6376087631)) (lf 3227941)) (node (node (lf 10537312389) (lf 137997836664840) (lf 10537312389) (lf 10537312389)) (node (lf 6644342851) (lf 5534689831825006821388) (lf 6644342851) (lf 6644342851)) (lf 61029808365639) (lf 3514795)) (node (node (lf 1302559) (lf 137998775959574) (lf 1302559) (lf 1302559)) (node (lf 1044953874766045320) (lf 8559982887014198624278) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 7449960551) (lf 8265042150715703230492)) (node (node (lf 58827831894059) (lf 1130525563267301412) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085573325) (lf 127550328717344) (lf 123709085573325) (lf 123709085573325)) (lf 2007229) (lf 8412535047308448284716))) (node (node (node (lf 1207006484530044932) (lf 125357748158536) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1414162721943142426) (lf 138003608223814) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 1044953867785797702) (lf 53332689952801) (lf 53332689952801)) (lf 3244337)) (node (node (lf 14563844233) (lf 137998104789004) (lf 14563844233) (lf 14563844233)) (node (lf 125907571876035) (lf 7674521151578461880332) (lf 125907571876035) (lf 125907571876035)) (lf 7047274597) (lf 3359091)) (node (node (lf 14966841503) (lf 137999044313114) (lf 14966841503) (lf 14966841503)) (node (lf 1053962173398221003) (lf 7231979443291280621590) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 860241) (lf 125355869110316)) (node (node (lf 129754989961356) (lf 1130517866820010022) (lf 129754989961356) (lf 129754989961356)) (node (lf 6107586627) (lf 936849888703545382) (lf 6107586627) (lf 6107586627)) (lf 3227907) (lf 123156845821996))) (node (node (node (lf 148439304618014) (lf 126458467762266) (lf 148439304618014) (lf 148439304618014)) (node (lf 4362592315) (lf 1103512764549021776) (lf 4362592315) (lf 4362592315)) (lf 7181492323) (lf 3244351)) (node (node (lf 10404369013426501156891) (lf 1103509461450686476) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 44535120453701) (lf 972854491232124940) (lf 44535120453701) (lf 44535120453701)) (lf 136355080077512) (lf 3383707)) (node (node (lf 15235063971) (lf 137999849668640) (lf 15235063971) (lf 15235063971)) (node (lf 130306155323589) (lf 8560262110191096102934) (lf 130306155323589) (lf 130306155323589)) (lf 1859795) (lf 128655343566906)) (node (node (lf 130854635823270) (lf 138002668585002) (lf 130854635823270) (lf 130854635823270)) (node (lf 136904298930377) (lf 1071975465952673834) (lf 136904298930377) (lf 136904298930377)) (lf 3326217) (lf 7527136373262611120182))))) (node (node (node (node (node (lf 286739) (lf 109963377180726) (lf 286739) (lf 286739)) (node (lf 450611) (lf 134706147213354) (lf 450611) (lf 450611)) (node (lf 1794139) (lf 1044939579503476798) (lf 1794139) (lf 1794139)) (lf 3293453)) (node (node (lf 1695903) (lf 136354475212896) (lf 1695903) (lf 1695903)) (node (lf 4228309039) (lf 1103512765085892696) (lf 4228309039) (lf 4228309039)) (lf 15369789603) (lf 3408193)) (node (node (lf 120407060603027) (lf 1130488178797658132) (lf 120407060603027) (lf 120407060603027)) (node (lf 57729796874311) (lf 8560262104693537964044) (lf 57729796874311) (lf 57729796874311)) (lf 1630363545429098570) (lf 100066027552796)) (node (node (lf 6778298403) (lf 134703328296992) (lf 6778298403) (lf 6778298403)) (node (lf 1062962225558880396) (lf 855768595756744730) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007269) (lf 1638472))) (node (node (node (lf 1409392645) (lf 109963645616186) (lf 1409392645) (lf 1409392645)) (node (lf 1396149973036711958) (lf 138004682702958) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 745549) (lf 1044957171689521246) (lf 745549) (lf 745549)) (lf 3162395)) (node (node (lf 12013707411) (lf 1130493675550572552) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 1044936277747367944) (lf 175926223028256) (lf 175926223028256)) (lf 128108474179749) (lf 3162443)) (node (node (lf 2214830101) (lf 1130525562193559572) (lf 2214830101) (lf 2214830101)) (node (lf 128107132035269) (lf 936830091722801172) (lf 128107132035269) (lf 128107132035269)) (lf 1067481769849749676) (lf 102265050841116)) (node (node (lf 100617059360931) (lf 134702523777060) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966972619) (lf 882809985133166624) (lf 14966972619) (lf 14966972619)) (lf 9445854496202495295672) (lf 136354072559706))) (node (node (node (lf 1122313) (lf 119859653066816) (lf 1122313) (lf 1122313)) (node (lf 9076626847213796245654) (lf 1130525565414785092) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195679) (lf 972885277557702724) (lf 123710025195679) (lf 123710025195679)) (lf 3260711)) (node (node (lf 12282159251) (lf 1103500665089097736) (lf 12282159251) (lf 12282159251)) (node (lf 14161633475) (lf 666609713483513868) (lf 14161633475) (lf 14161633475)) (lf 128108608643239) (lf 3539301)) (node (node (lf 2080595991) (lf 134700241305622) (lf 2080595991) (lf 2080595991)) (node (lf 12175256455500821782594) (lf 1071939182068498454) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 131407411994831) (lf 123155772080156)) (node (node (lf 10994736881380318601250) (lf 134702523793446) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 123709085524113) (lf 1044953867785797664) (lf 123709085524113) (lf 123709085524113)) (lf 25636487230) (lf 8043618180232095678508))) (node (node (node (lf 112710479093893) (lf 9150611991234194735176) (lf 112710479093893) (lf 112710479093893)) (node (lf 1126003273486450842) (lf 1103496271471706186) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345490649) (lf 8560262138778398425162) (lf 141302345490649) (lf 141302345490649)) (lf 3424565)) (node (node (lf 118759605059732) (lf 137998104870924) (lf 118759605059732) (lf 118759605059732)) (node (lf 125907840311429) (lf 1071933684510359564) (lf 125907840311429) (lf 125907840311429)) (lf 7047258185) (lf 3252619)) (node (node (lf 1297089471455674396) (lf 1130507970409906202) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 5436448843) (lf 7674728322658879438870) (lf 5436448843) (lf 5436448843)) (lf 2056437) (lf 105565330604086)) (node (node (lf 516143) (lf 1103509463195516966) (lf 516143) (lf 516143)) (node (lf 6376071191) (lf 8560262118987189125158) (lf 6376071191) (lf 6376071191)) (lf 3350935) (lf 8486484153190006341676)))) (node (node (node (node (lf 1204357) (lf 8043699250522946633782) (lf 1204357) (lf 1204357)) (node (lf 12550856883) (lf 134703329247300) (lf 12550856883) (lf 12550856883)) (node (lf 52232909905995) (lf 1071964475802632260) (lf 52232909905995) (lf 52232909905995)) (lf 3244303)) (node (node (lf 14026940557) (lf 8634112174264247173210) (lf 14026940557) (lf 14026940557)) (node (lf 106115691405487) (lf 1130534363252768862) (lf 106115691405487) (lf 106115691405487)) (lf 15772442819) (lf 3178821)) (node (node (lf 837756402579759250) (lf 1103473178103300116) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 57729259986953) (lf 882786895388737556) (lf 57729259986953) (lf 57729259986953)) (lf 131407411962059) (lf 6715389547731715719196)) (node (node (lf 125905692565667) (lf 134703730999328) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436465223) (lf 936833390257684506) (lf 5436465223) (lf 5436465223)) (lf 136356019617974) (lf 1671244))) (node (node (node (lf 4630683653) (lf 125356808634426) (lf 4630683653) (lf 4630683653)) (node (lf 105015777091735) (lf 138001460543550) (lf 105015777091735) (lf 105015777091735)) (node (lf 630813) (lf 936853181466984510) (lf 630813) (lf 630813)) (lf 3293467)) (node (node (lf 14161207443) (lf 134702523547656) (lf 14161207443) (lf 14161207443)) (node (lf 1153027620231151800) (lf 8560172030501967134728) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9003056068993060733092) (lf 3211601)) (node (node (lf 103914386186381) (lf 1130488178931875862) (lf 103914386186381) (lf 103914386186381)) (node (lf 128106595131529) (lf 7969930269934786052116) (lf 128106595131529) (lf 128106595131529)) (lf 7449960527) (lf 7379562406379015110684)) (node (node (lf 100067236438178) (lf 137999715713060) (lf 100067236438178) (lf 100067236438178)) (node (lf 1712209) (lf 999903577189629984) (lf 1712209) (lf 1712209)) (lf 2105595) (lf 128658162139236))) (node (node (node (lf 17717329929) (lf 136352327729216) (lf 17717329929) (lf 17717329929)) (node (lf 16711688377) (lf 1130534361507938372) (lf 16711688377) (lf 16711688377)) (node (lf 1008928926708908190) (lf 936859778536783942) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195179)) (node (node (lf 10134659209) (lf 1103509461182251016) (lf 10134659209) (lf 10134659209)) (node (lf 55530505183301) (lf 666609715362562060) (lf 55530505183301) (lf 55530505183301)) (lf 131407143526567) (lf 3391851)) (node (node (lf 6375596055) (lf 1103500666028621846) (lf 6375596055) (lf 6375596055)) (node (lf 120410282221763) (lf 1071939182068580374) (lf 120410282221763) (lf 120410282221763)) (lf 1076488969238724782) (lf 100067101294636)) (node (node (lf 24741897609229) (lf 1103489671985922086) (lf 24741897609229) (lf 24741897609229)) (node (lf 1008921229322190992) (lf 1044936279626416164) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17249018049) (lf 8043645201829859950636))) (node (node (node (lf 918820095555379332) (lf 123158993305676) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12685107357) (lf 1130525565817438282) (lf 12685107357) (lf 12685107357)) (node (lf 140752589668568) (lf 8781650096957661364312) (lf 140752589668568) (lf 140752589668568)) (lf 3408183)) (node (node (lf 1269787) (lf 137998105100300) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 101164465569804) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 136904835916005) (lf 3449251)) (node (node (lf 1335331) (lf 1130517866014703642) (lf 1335331) (lf 1335331)) (node (lf 5436448837) (lf 1044917583901933590) (lf 5436448837) (lf 5436448837)) (lf 2056439) (lf 125356540198966)) (node (node (lf 7449468971) (lf 16845832234) (lf 7449468971) (lf 7449468971)) (node (lf 6375923735) (lf 107756837699626) (lf 6375923735) (lf 6375923735)) (lf 3547567) (lf 7527109351664846848054)))) (node (node (node (node (lf 1597587) (lf 128655075131446) (lf 1597587) (lf 1597587)) (node (lf 12550824083) (lf 134704134553680) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 130854232637510) (lf 122610245066907) (lf 122610245066907)) (lf 3195157)) (node (node (lf 1543675923) (lf 1130480481410842632) (lf 1543675923) (lf 1543675923)) (node (lf 7084410014100092207262) (lf 828739306377019400) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1603338648727339076) (lf 3342661)) (node (node (lf 981886983952621714) (lf 138001058529300) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 48933166948361) (lf 828753600833699860) (lf 48933166948361) (lf 48933166948361)) (lf 1126029664987136202) (lf 8633850931400998748188)) (node (node (lf 1026915284114751620) (lf 138003205521440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6375989323) (lf 7969930273233320935450) (lf 6375989323) (lf 6375989323)) (lf 25233924184) (lf 1785946))) (node (node (node (lf 11074084997) (lf 8634058113476532584506) (lf 11074084997) (lf 11074084997)) (node (lf 105015642841255) (lf 1130525565012131902) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510338139) (lf 7674755366246876266558) (lf 6510338139) (lf 6510338139)) (lf 3277089)) (node (node (lf 1220629) (lf 1103489669972656136) (lf 1220629) (lf 1220629)) (node (lf 1597507) (lf 7969930263337716285448) (lf 1597507) (lf 1597507)) (lf 61029942616135) (lf 3490135)) (node (node (lf 103364630364300) (lf 1130493676490096662) (lf 103364630364300) (lf 103364630364300)) (node (lf 128107668906121) (lf 693636808134836246) (lf 128107668906121) (lf 128107668906121)) (lf 7449927727) (lf 8633941003393546321948)) (node (node (lf 32438747504683) (lf 1130517866685792292) (lf 32438747504683) (lf 32438747504683)) (node (lf 6510223433) (lf 114354578571296) (lf 6510223433) (lf 6510223433)) (lf 2105581) (lf 6863008545114027376684))) (node (node (node (lf 42334217805837) (lf 8265060189303468556360) (lf 42334217805837) (lf 42334217805837)) (node (lf 34638576050203) (lf 138002668585030) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338129) (lf 999913472794427462) (lf 6510338129) (lf 6510338129)) (lf 3326251)) (node (node (lf 14563860617) (lf 1103463281961631756) (lf 14563860617) (lf 14563860617)) (node (lf 11953940561512599404548) (lf 8191020978444014092300) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 1108013067185963174) (lf 3408241)) (node (node (lf 14966579355) (lf 1103509462121775126) (lf 14966579355) (lf 14966579355)) (node (lf 129207314768067) (lf 936849887629803542) (lf 129207314768067) (lf 129207314768067)) (lf 7449944145) (lf 112161729380396)) (node (node (lf 103365704188044) (lf 1103492970520854566) (lf 103365704188044) (lf 103365704188044)) (node (lf 745555) (lf 882806693175001126) (lf 745555) (lf 745555)) (lf 3187075) (lf 112161729380396))) (node (node (node (lf 385055) (lf 136353133035596) (lf 385055) (lf 385055)) (node (lf 1564735) (lf 1103500669920936016) (lf 1564735) (lf 1564735)) (lf 6913040483) (lf 3391803)) (node (node (lf 50031738707987) (lf 1130517865075179532) (lf 50031738707987) (lf 50031738707987)) (node (lf 6912811079) (lf 7969876222341210996748) (lf 6912811079) (lf 6912811079)) (lf 1117020816129425608) (lf 3219847)) (node (node (lf 3422904355) (lf 134701180551200) (lf 3422904355) (lf 3422904355)) (node (lf 114912724082829) (lf 8191291199919214952470) (lf 114912724082829) (lf 114912724082829)) (lf 2056419) (lf 119859250413626)) (node (node (lf 12819226791) (lf 16442245162) (lf 12819226791) (lf 12819226791)) (node (lf 8120967257) (lf 936859778536783914) (lf 8120967257) (lf 8120967257)) (lf 3227913) (lf 8633913996089433210934)))) (node (node (node (node (lf 872488965) (lf 105565599039546) (lf 872488965) (lf 872488965)) (node (lf 20669825044) (lf 138003608961118) (lf 20669825044) (lf 20669825044)) (node (lf 1126021967331868826) (lf 1044949475108126800) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3227927)) (node (node (lf 1812127763) (lf 1130488177992351752) (lf 1812127763) (lf 1812127763)) (node (lf 864796144030826654) (lf 882806691161735176) (lf 864796144030826654) (lf 864796144030826654)) (lf 128108474425541) (lf 3260743)) (node (node (lf 2214830107) (lf 1130514567077117972) (lf 2214830107) (lf 2214830107)) (node (lf 57729796874249) (lf 936849887495585812) (lf 57729796874249) (lf 57729796874249)) (lf 15906726061) (lf 8043600157037493141532)) (node (node (lf 1324087980348203042) (lf 1103473179177041956) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 7449862223) (lf 12348604448) (lf 7449862223) (lf 7449862223)) (lf 9445854497302812360920) (lf 1917034))) (node (node (node (lf 13221601413) (lf 9150639005135377612858) (lf 13221601413) (lf 13221601413)) (node (lf 135802505322647) (lf 134703328313412) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087583) (lf 8560262132181328658494) (lf 6376087583) (lf 6376087583)) (lf 3309861)) (node (node (lf 85771907383428) (lf 1103492968507588616) (lf 85771907383428) (lf 85771907383428)) (node (lf 5033746499) (lf 5682263784414951669772) (lf 5033746499) (lf 5033746499)) (lf 61029808136231) (lf 3375461)) (node (node (lf 2214846491) (lf 134702523662358) (lf 2214846491) (lf 2214846491)) (node (lf 1663051) (lf 101165136347158) (lf 1663051) (lf 1663051)) (lf 61030076833871) (lf 8486403079600620503068)) (node (node (lf 58827831861283) (lf 1103509463061299236) (lf 58827831861283) (lf 58827831861283)) (node (lf 123709085573321) (lf 130849266253856) (lf 123709085573321) (lf 123709085573321)) (lf 1941693) (lf 8633895976193365557292))) (node (node (node (lf 95118293082253) (lf 128656283091016) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015911276699) (lf 134705744511046) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288929) (lf 1071975465952673862) (lf 6510288929) (lf 6510288929)) (lf 3260721)) (node (node (lf 14564139157) (lf 1103472078054785036) (lf 14564139157) (lf 14564139157)) (node (lf 125907840311491) (lf 8781325796003048243212) (lf 125907840311491) (lf 125907840311491)) (lf 66527500755045) (lf 3391859)) (node (node (lf 999903581552459926) (lf 1130493676758532122) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1053962173263995074) (lf 855766397270605846) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 202317522337872) (lf 126455380754476)) (node (node (lf 1062952877763625100) (lf 1103500667102363686) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698569923) (lf 972878685722574886) (lf 14698569923) (lf 14698569923)) (lf 3252619) (lf 125355869110316))) (node (node (node (lf 1302673) (lf 128657491050586) (lf 1302673) (lf 1302673)) (node (lf 4362592311) (lf 1130534362313244752) (lf 4362592311) (lf 4362592311)) (lf 7181459491) (lf 3277119)) (node (node (lf 10404369013426501148690) (lf 1103512759985618956) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 48933166964805) (lf 1044912086343794700) (lf 48933166964805) (lf 48933166964805)) (lf 1925227) (lf 3408255)) (node (node (lf 12013854883) (lf 16844668960) (lf 12013854883) (lf 12013854883)) (node (lf 114912724033677) (lf 8781623039076013375510) (lf 114912724033677) (lf 114912724033677)) (lf 1859763) (lf 1572928)) (node (node (lf 532527) (lf 134705073340458) (lf 532527) (lf 532527)) (node (lf 15101272265) (lf 882809992917844030) (lf 15101272265) (lf 15101272265)) (lf 3178765) (lf 105565330604086))))))
set_option maxRecDepth 524288 in
private def p28281 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16cc2d881d90b520a6c32c85030bc21dc232cc1ef136629bc2f4c1cb073e33a22f0c5ad0b5616a428187610efa1e9410682250cde17a433b825b0826072c4de429b92c628044fd81e9013e0e7c2098d148337178431080c481e303c40cd85b30b620762078c19b039216b450481e301e204f40ae8a8f0faa01f430785df0c8a19cc4f58ce919e20a8c110829881e316cc2d785ad01e207dc0dfc2a1053a08b415a40f1933a348c0cd8d2711aa28244f58175037e04646808975007a347403781e3039216b467a829b05320a8c1018ce50cb229fc2eb837f06ee17543268a4f14ea070401282bb01e200323adc75b0c81349e0df81191a0225d451380db133a046c496467383ee05e433981ae837f06fc4ce4d05828e0312677c049004224b2544c4f1033106fe2d58cf51a4e022468288d51a560884513822f01c2256c54481bf018a186c2eb863102ce115422d8cee9a57349c0448cf51412078c2d685ab05320a8c0b286310bae182c03e87d519d934165048d2703ee27ac0ba81e30b5a0a6c14c82a305e90a6e504817503c60884682829a9a531bd43204d278b6616bc2d682a1053a349612582b49a47347c0cd4d218dee18a268fc5b30b62077268ec19b0b6616c40ee819b0b5a01fc040829d0546336c0e485b30b5e023c53f899d056a33d411689eb03ca339268dc3a708a51a6637a86989a330e3c0a5807d0c16175c3568d17886a0ee268ac0fb0c52176e2ed8d138c1a01f20cdc19b144d3446318816699a316cc2d785ad19a1343e0b28d0b80fa342667386309a0316b42d5811299ff0ad414c419b9412066c0e589c3039a240401e81e31a0216b42d5899d19ea342446a8d0b023201b403f8cdb02260884117822d12ea256c4f5809f02ea33fa685ccf503c6342c0ae815902aa2a3c4ad89750faa343604f807d0c1618342eb85db0c6218a40b3843501f5342e0f185ad05420a7411682a313d605d417a4d09807a16cc046819300da005406d81351a0f05546674d01833628242d985ad010202140f081f713d605d40e581cd1386240401e806d0232340414c82a3133a0bd446a819301b60054667813485eb33d40b286310c6a175c2ef860b0c8217dc03e81a1009e0bd45324d019412066c0e589c3039a24040fb89eb02ea07840428221045e34044ad4d05833e19042eb85f319ea33fc681c0010091340601e8193002a333c4ba8147013e33fe062819f19fb1884369864699c703140248cd38c361d6e37a85f28db318cc37b86168b970ddc1ae41bf812a027c66941bd8bca19220cdc5ab0eb6066c0ae843b151d066e2d487610b5a1d4450481bd037e1b643ef84790b561d6c0cd827719c60a6414e822103ee27ac0cf86450bbe183c03e87d50686172c28386ff19f71be43674ce3854616a43b085ad0ea228240de85ab0eb6066c4ce8ce514fe33a41c587d50686338c5478a75089e0f141ae4cf98c9201f42f2861299ef16b42d58cea833733d44ce4195832a00440cd4cf5827a16b42d5813f028225d4675895a99e701dc678c175033d33be2278a8e99db114c547429b8536256a675c0ab022d33a6101807d0cb2339e37a860a99cb080c32c85d70c1601f41c78a6499c716b42d582030cb2197c2eb85e10c1618dc03e87d5151e113c22a816902323384089897499c3046408d811d125a240466fc03b00d91f561cd8a648db31f542bb856f04ee1b640fb876318fa136c26a84e10ebd1b6636c85ad0542057454785ab19bb10ec3ad4cdb8b5a336603f8081054133360fb87eb82f206ba3eac6d90b5a0a641278a268db31f542d7856f0ace1b6412685a08db31f54666859d144d17b62f686d88fab1f543f5876299a3020463cc2b505391fae26d8ccd07e609dc3f3c5c70fb331e42c947d58ec6336454985670b6215dc255856f09c2134c2d585a90faa1fac3f382e105ba33443ec4cd989d62a4a66bc0130032064a66ac039192d334e667897499a30d7c1a08a74999b0a6c6664ccf8b5a16ac08b4ccd9512256c1f48a648ce708b4513429b845e289a14cc29b010a0a622f7c5ef0ce532ee65d8674830305fc0c08582999717242f8c5f10df532e665c86749993086c663c6eb198b1be433245f18be21ba42cb4cc382fa006a660c5f10d0a0a9a65fc6850cdb1bf43364cbd8df632ee37e86628dc31b842b14cb98dfa1ba22f5c5eb0ce2089a132c5ad04c9199e3778666996f15dc2b48c8e87a717142af86fb0dfa1b521e4c3c901060f4a65ac27f04492ade007801705d505ee0bd8cb095632ac455b83071565169e2e685a695630c6c55c830b156132ce37a865884cf16b41368266996316b41334caf80fe020c225467b8dea19ea656c2710b810c6e18d8305156932ae369862082fb05ec0be858299530e9c1b04ca78756022a652c0a907c5328e00b80be99430cd40294c9f87460f4264ec32f00a5326e37a86ac993316bc239446988d2170264ac8c108262332226c2c11929112622680870891325e048832900a532561ba8c9387420d622b5c5250af215ac648c2750b81323e13985c0991b165424c8c8b8dd61b0637c86c0991315e42b585250b81321e2c0857302a605541224c858152320e059813499030efc1e3808a98ff135c26c84db0a5231f62ca8c7b8b8e31e63748c778dfa1bea63ac0b3022114c6297853100f931ce106827904b1) (q (ReplayFast.packedGroup 6 0x1aec32a4de792ea095c50446938dce1a4a351c6830d45331e2ca8cc71b6935566aa807c993701f41dc8c9b0c15362e2d585ad1b16031404a81149bcb35c40b24d1582f234526f1c0411211378602c804b1bbf17a43014ddd813e03126edc25703813306660807c8ccb1be43324dd98aa226726ebc37f14f119de37c86769bab05040b280c51ba734d431a4dd18da6194a6e7c595041233226e6c5ab0b5e112422983bf08e5372e35a86830c11181e32a86bb0c0d372637686889b8f09f46b94dc588aa11226e1c6bb0bc532ce67b85a9196537061848ce780fa339c0254dbd801e00cc09d811499831b4c3084cb3810e055c4aa85c3151b15444ad483f8b5216b44184675998219d2376c6ef0dd920ee309807c8efb259c67b8944855f16a42d6877d0b6616bc41d827704fa0a0c3c2877104960aba41dc5a90b5a1df42d587a50876172437f86f90cee369a41cc209043510de2d585a90b5a20dc41f8839107620f421b84df1519200e15185a90b5a200c6de464d8c9a32cc1014dbf8b5216b44118803850616a413e88029b7b09fc3fb4dbb838e194437386451b7334ec6dbc4b50a9536d610482189b6728c41cc8a3c9b63362c4974daf89be323267bc15319ed36ae2d585ad1b5536b62d585ad003e008447589191b57029409581149b530834141825a9b4f082412d4da58b5207ec6bbc3a50aa11bee37e86fb0b91185e30b86f70be933762d48cdd1aee03c26d1c20904b619d437e86e90b2936264b1850312d9334603f8cd0992b325444f4cdd83f6362466e85a90756154266ec5ab19ba287a6d0c3a50115367e0f181e5138936761d5844e9b3728041f789f89b2336441504d99873627526cbc5ad02b208bc1504d95811a354a6c9c1fb1b1f16a42a84cdf814a341a484c1790325241e03f8cde91b7242448388d90236236a483c125023a241a484c90912ba048446e4d899b1207ec2d68d8f03f616a46c8c0870aa1363e150824b053936364c88141129535ce1048d728a8b04f44bf813f0282258c67b893c8337066c2a24d8b818a027c04b89068a8b1844323807d0a8a06926c4c0f10b5235da6c3c6f50c992696379859491c3269447088e69b0b05742294d839ada360600f80488bbf07a403e860f0bbe19142998d3a8f6714b43d94d7f8b5616a41ae8d6d06c6007c02d4d7d99e2068c25f89f89a6334c46784d798dce19126bbc52d0ec126960e881cd134935c631a85e98dce17da14dc0f103d206fc2d68d770536056467b822f12c20a644be82a3027e0344488811b1a1d175e28189d8853706fc4e281bf127635c40788d7703d216b44be814100fa182c2eb86311af2088414c8cdb054617a414d88e30392072c4d0803d00da35ee08c81649af305046978d77873a27526b8c095013e35c26bac5ab07de114c4f24d73843232ec12d4d719a0e25826b7c087054135b62d585a906ba23bc1bb8a5690a716a429988529ad708646b4ccc70b2923860e588e09acf008402446658cca08626b2c6f70c01358e1108cf09ac3258425f896a9abf023c01e806c9abb05d469d81c31ab7190c6acc6f70c9d34c669886449aaf04fc08e807d00b6355630586f50bfd354e019806c9aa316b42d4852d1079353e06781349a9b16cc0198035027134e61d08d389a970e641ce8a528bcf1a8c03e85e70c29179632086490bae17942f986a1126d35262ef8d478c1e01f26a2c55b13f9350e03e860b0c1e175c2ef85f30d3a24de49b804c9a8301f417c860f1a7f1b9c34e4d3d8c921aec3504d3b82ea068269cc5ab0b52172a67fc5b30b5e16b42bd856f048e33fa69bc5ab08a5259625f82f88bd3073414d41bf837e03c42f489649a1b027c6974cf5809200040624c79806e328238ac0590406180432dc6f70cb519ce1d0808a8bd3347c0fb85ad0b5616a411682a1035e021c09e815d02aa00640b7817906c217a438a8c790ce6072c0e688e098f307a44c888f312da29bc08e839f1a191c562d981370b56239c4d2896312fe27ec50081d1023a104c38a45e982b217a449e41bf83ee06fc0bc8cf512cb03c42d985af0b5a31e409e815d02b2055415a829904422592699cd3300f934be697807c9a6b1b9c30f4d1d8b5214b43c2496583d225044b2809f018a3474699c61f1a631b9c3074d2f8336184263cc1f70b6616bc2d68c789a5b156c4624ce58bca198250cc55b12dd25e60a3814b12a924de00282f8853707a467441bf83ee16cc2d785ad053606fa486c6f50c350a6e14d85b30b620764078807f027a05740ac815519ca07bc50c893712be25e44de839f1a1a046408d806d00762432695c0231a4f0124691c07d19cf339c2f94a1981e207dc14d8ce502e604f404381cb19ea286268eca1f073e01f250cc5ab0b52156c50c86730b96285268ac1f719eb08b40d74ce583ee06bc11689ee8fd31b4c316467383de0e6428185db8386176c32745e9802a341c00c85ab0b52021c0ae815906c224dc497894b12aa072c28184130fd10a6e2d985b103b203c414d822d035617a4339865913dd26ce2d985af0b5a01fc63c46738b5219be29987b28cb316b40dc853d0ef517a62d487610a7a1d7a14dc0151a0e006400885b30b6207dc0ec819d0b5a16ac2d482770532336c15082a300da021c09e815d02b204641b0829b127a255449b81e90bd117860e58ce88537) (ReplayFast.packedGroup 6 0x170c7024853873e04f403e860f0dce19142d785b302b20ac4400819f097e08845178853120e264420982f490a70a9448348038186258a29fc5af0b66057c0ac82b1073e030c09e853f12c2259c4ae8175054a214a2fbc0870b5616a41b082b7058227d44e2880313f114fe1cf813d00fa183c37386450d3a183437b86a90c52182c37a85ff02be056404385ab0b5214fc1ae836106c60adc2fb82c1075e34e44b289bd132623bc08e8d7e937b27444718025023a016a4c9c4bf1a7525964be898d1312200e25f8df68bef021c2d585a902be05641cf813d00fa183437b86290d5214fc1b082b70c1e1b9c34e85f712fa264c4c6830912c917de0af85a90b56021c0ac839f027a01f430686f70c521aa429f835d06c6182c37a86ad0b8628cc517845d06120ee229fc39f027a17dc2e18a310826140c29f45f78b5616a42d689851322095c2818413106d057e298815f027a24ec4aa85f71bde32cc4ad81f3100212fc4a4480199f2068229fc34b0012047c07d453182be056c49d815d128a15ec2b78249010e02142d4853110060bd454685f703e204f4043853f0c921aec30985fb00fa0d0c1c9839d1b06252a29fc1f104fe067a298c15f02b624ec2fb815d128a07c42bd856f049214c40d085f7128a04f42d985af056236fc659895b0a7e214a2fbc175127914c60af815b02ba25142bd856f049204f404380850b6616bc2d486490d76184c1588dbf0a622a321d8c39d1319057e0af83b1100207c411185f7018625724d7c0850aa1241e1cf885383e601f430786e70c8a068429584b510a520060af880113320ec409e8087010a16a46ec839f0bbe25fa400c15d13091b7e37c86df0ac5198613e87648bef04f46ee86210da6191c67a45358dce187c6ee43b182be25f217ac27f1be90a6e2d585ad10020a0c410415f82be26bc17a80c1010e02142d48cff0aa20a6a17ac3b10c6a18dc37386d30bee1914308865f0092007c001801d027a021c04285a903ca198403e81a1023214d42a882f48cc304f4043807f010a16a40f2820300fa06840e4853500da154448043b1827a059408c816b1bda0574061807f1c0e0474483865d0cc210e437386bb11f626f42fb861303ca00f40378049009e01f401283b11bae291a703c43912e537b6061813d1bfa17dc37386350cba05ac0b2890703ca080c0e58962920f04640ae811b023a10e447d892703ca080c0e4890682bf04f40af861b02be030c4d7813d12c227346ee861f0dce19f44e281ed1b5b095c145415f818215ec2b78249135e057c4e685b30b5e0ac46df8cb30a5a27aa659c087010a363a515c5e90cb9057e2d985af02be0ac46d6415f8446381409e807f1bda057c5198e07003a007c01288eb145601b403781c906f228c40f2838d19d126be09e807f0b5a0a8c4d78221053232cc1118dad1bda38140af8a331c0e007400f802511d628ac0378379146207941c68d239a46013a703c0c312ce027c04385ab0b52012c2f986f50baa003415b836114620afc517415f9bda030c4b3809f0182057c04385ab0b52381c02585f30dea175400682b706c2112451884551c11381e03f801d003e00944758e07145538260618967027a012c2f985f70dea1b9c2ea8635001a059c15d8e09145538160ba89f09bdb37b451980c3018238140af4e0980fe046c08e891911d600ec703c37f00dd38162d58e05089136b606185ad04420a6411180c102be04f42d581191b5a059c31a86e70bee013c2248ded146638162328dff946a37e61f48a2e9bdb0c245174dad818616b411082990182057c2d58dc499670a8c2d689af04420a6413f89cc935f030c09e89af12c2377431086d30c2232cc6cf807c996736644f2815d054a27324d7c13d0c37079467140c3810e02142d4861b1bfe055409e8dad13e226bc061807c935f021c04285a903ea154450440c3996625fc0aa89f1018626ba6d6c0c31966055409e8ded000236b4699c0c503da34ca6f6c1e3027a349a30dc0c31966055c0aa813d146e266450081ed0c3601f44d7c60b0c1e1bd437386310c3e0a946f6461b82ae021c04285a914ba0e742a88a8e818732cc30d815702aa04f404385ab0b5208844d789e5146e28040f68df9137a008c0b98d2b009217cc37a85d51c0229bc1b082b701860032700c39514b926be4d78e009223007c01088e31b562442701c0250632012a700c61b19660fbc4ea49af810e02142d489af1bff0e7c2a887d49bfb008c0244dfb83ea28226fcc0850fd526be1108cb3010a37e41f787eb135d37e66598155027a0fbc51789f903da34aa6fbc30305f132ce67b815712aa37bc0aa89450c3624ec49e81ed027a01f430786e70d3a182c37a85f31966170c4ad4deb896a06c2659c087010a16a42aa8cb3096a25244ac830f126d32ce04380850b52132c2aa461b996637ac09e861b03e2338a67accf112fd338e31186bb0c92067c003800319c5188e2fd862319e937ce1cf87d48c3737ac0aa8157027a16ac2d68dad130a28dc02485f30bee1bd4373861b0c6a031404a84391be537d62d585ad04fa1fca6f9c1150232059a6f8c6d30cfd37b609e85ab0b5a03140b280951bd937ae6f58cb29a1301f4684816a996733dc0aa8945010a32ca6f7c39b129137ae1118dea9bdb046408a4deb82aa055c51b83ef145d37a61cb807c8cab))) (q (q (ReplayFast.packedGroup 6 0x293c5044d49874611942274ce38446338a67cc39513f5293e2d580c3148f0eac22940f381e6102c5278a5d19f2345c51b8a47027e2662523ca8f148e07bc1ce8175097e200268bc149151e07bc2d485ab14ba0e7403e860b0dea17fc2ad8a791a720e8451e88fa99f3102c500483d89b212fc41e4a4f881610345374a47837e279251ec1cd19f203d233ec0f114791886532867d149d03d600f805c81e716ac2d480f301ea18841d4836114ba28041608a47004a0c0c68b8a791a7223ec6a481e103f227940e681750382363e02685e90ca135261d48d8e9a2f0e3c6c781e103f628dc0a48ce68c4303d407985a914de18841d28d1703c207e40fd89e5146e28040ba81491a920d0c6dd4d49874a34662d488f29a2f381c310c0f514de16a453c838d0c4202240f081f903f6279451b8a0102ea05244794a43871a0afc4d9c30905f1188607a8a6f14f229745218a37140218844d9897893a333c407b85e48c4316b406182a1061203d453782bf071a16a44e8822114de0e3434e869f0dce1b4c307862100fa07ac4f2823d1bba3472521c0f514ba0c2415f838d0b52052450081ed00fa183c373869d13a30be407bc4b50a9903d607a83af01ee07e40f080890826052c2d585a91a2e0d741ba8361056e34642d4854b096a274452189d493a30e6c6a4869d0c8a0be41818d3b13a134660a58d4b13f227d400f839b1b2d345e0fc81e1011227ec4ec8a4382ea16a42a584b5087a200207ac0f703f6078404484130b5616a407a8a2f146228cc1ae83631a3103d607b81f903c20224209814b0b5616a407a8d1706ba0d841b182c11b6e290a6cbc30319cd290e0a58d9714ae290c1cd83031a85365e0a583911a321f544ea4d178b5229a44ec8391120f05d4479cdb7100103de2d4855101ee104c1d48a531bea0fbc68e40f78b5235dc07b41bb839a23ba07bc0f30b5203d40f68dfb0b5215442098a6902960e4403e860f0dce1a7430686f70c9e18a430586f50d5a17cc0418a53061206ec0e080f701f21806000804a837705bc005817505f237ac4ec40f7823216c40e480f700da01cc01f838281ef29a41c888f300ae345a07acdd713f103ce07980f7037603d448381fb0c0228da483c955018616b43008a3705420a7411082a31baa266207ac0f301ea37b46cb83af1c0a07840fd890713e214c400f81cd1aaa0162703c3a51b1d365e6f685ab0b6216a46cb83a906ba0d841b182c10712015470281e103f6241c68c8a2e9c0b16a46fd8d9699bb072c66e4d979bda104c0dd80f701e6030c2d68d1d146207ec150829d04420a8c6ea8990837706ec3008a3703f626ce6cb8a1e8c03095c50041bb9bda06ec51781fb1c0906ee6f6841301ee03cc07a85ab0b520e6c4d98e07075e0e946d289071462007c1ae836106c60adc02d86030c021b9c37b85dd0c1a00340dd807c9c0f104c6f685ab0b6216a46fa83a906ba0d841b182c10712015470281e103f634644834e058b52104c6fa8dfb875215426faca3103f637d26fbc1fb0aa126ce06189fb075227c40fd8d971366022a6facd97142937b612b8ded13f137be25a88009bdb095c6ebc39b082616ac2d48dd7075e0e944fd897f1a960d7400f83631aae37660f085509baf104c2d585b10b5227ec1d4835d06c20d8c160838900aa079c6a58d19861234626c4ca8f07de256a6c1c93d1aff0fbc5004907946e28cc4758413120d352e50088e713fa104c69c89fa8c2b185403e4d1d92aa104c4a54cff928a27c40f78a3c99f30d8c1ae4cf58612012a670c011036132ce1f7894a951b0abc6c48974944f23cc4808413131b140c1a5498984f205924a2c1ed1bf520fe4b4867d804a0c0c0254535844206ba1d8c5e90d610d160f682570012002c07f8345038d030e04380850b521544061415f861e350a061c0c3133a057c06181bf10a6261409e853512fe140c1d8807d0c1e1b9c34e83b1010e16ac2d4853d13220d844c682b705820be418189888a6b0abc4bf8257107d030e0af8087010a16cc2d585af0b6216a42a881bf0562214c5468535054a28f44f88a0d018600640bc836103b228c428187608187057c0618967027a02140d78221046628bc4a2839d1a1914d60af80870b5202142a881bf0b5e16cc1588a8d10a6030c2d885ad19c232cc4ba8a0911de07640bc815f0186379c4ba813d010a06bc513822104660a2c4ad85350cf932ce09e8cb299c304f451e8cb38a7233a2546c0870b5202142a88201151a347451e4a8d840216b43b98201010e16a40428551018634746f349bd9a9629941ca8a7492cb182c03e49079a7228c2477c2a504ae1f0a429c1e303ce27c20afc087010a16a42a8815e9007258c3eac175100117de1cd896a8a630e6c517415f82be0564298853f8a7e07cc0fa89cc8a7f27ac0f88a3c8a63057c0ac85310a7e27ac4ce8a3d151e28240618975027a1f5403e860d0dee193c314808700fe16ac2d4825702ea07040e48ce101f203f4000841314ea0d741b08a6506c60b046ab8a4f12020c0c69c8d1914fd14fe0af81590a62030c29f89e5146e25cc50082570bee0e7452e45f7940205d409e80870b5616a403e860d0c1e1bdc373864f0d3a071c2818a6f06c2297415b82c1097e37dc523453f82be056409e839f0a7e200c03e860f0dce1a742fb88530b862732429c85302b2) (ReplayFast.packedGroup 6 0x24044e18041120d188604183a30742345c51385c300da24b402089c28c0316b42d585a9106e14b453f453f93de27e4300853f13e203cc06185b30b5e188417a82b1053518862d5823308a6360a300c0f713fa27c40af8a091342214c03e860d0dee1aa41d185c31a2d057e07b89a10a7e214c03e860d0dee193c31485a903f218043108a33074a155425a84cb145e057c51d462183f203dc079825701fe03f40038099023207040e481cd0396381c49088f7136e3384020808300d918060fc85a913fa0e942aa84b5099627e40af8a048a7f2684300853f00fa182c30686f50dee17cc3148621106a223c51745d78bae27aa447c9a101e6095c68180fe906b27e4310c0f71342180429f807d0c1e1b9c322860d0dee193c314860b0dea17cc079888f11c6188412b89cd132619f2310c56f0aee136407985ab0b5216b441b80ff01fa20d40038099023214f40e0892d0c4207240e680431202241e047806c91c715bc300857709b203cc2d585a91c1a271407986010ade15dc26c89a10a7e01f430786e70c8a16ac2d68a091afa12fc1418834911f15bc2bb84d90b5616a44ee888f14fd180607b89a10b52180471189d103c6293c47189071399238e03e860d0dee193c31480f71c4603cc12b80ff01fa001c08c81c1039207340e58d1911c5293e07b89a113a2078c3008e230b52241c4ee49d1934218044fc49a1829204fc4c246018c0227440f180f300fa183437b86290c9e293c4e6825701fe03f40038119038207240e681cb11c7238c6af89a0949f183c3738645074a27d62d48db893a303dc07985ab0b5a38ac519460181e616ac2d48601074a37644f8814900fa274430682fb06061bdc4fa86290d521134704855113f602041a38a1386c60f32300c9fd01ef03dc1c783931c22293c53240f781ee18042ad8a6481ef180406185ad01ee07ec1508a5d045a284a52ecd93018616b40fd82a104420eac4ea8a5d03ca052c03e8d3113f103de30080f301ee338442983ab075238645298a2f13f201f430686f70c52193c354834512f30d9c1a340f78c02030c2d580f71c3a180407b85a912f227340f2890713e125e630081e700fa183437b862901ee03cc2d4854b12f2095c07f80071bde27524bcc60113f103de2d48089075638644ea8a2f03e201f430786e70c8a03dc4ea8d3b13f1180665986010ab603c2300c979018616ac70e8601196725e42d48df712f2338406185ab1c3a0c246598cff83c6348a659ccb303ce07944e64cb392f20c244e8c5a9138a36dc707497992f2389c4e88979037e180667f830900fa182c30686f50dee17cc3148cb30c02095c6fa460181e6180407f4cb38ab628224bcc9d10112030c2d683ab19663864702897899670ea41d589d10112030c2d68de7054208b411e8d9b03c6287c7058cb29b37366c49e4de7875202242d48e29075202242d48e1713e127464e88de71c4f05246fa4de793a238941848de70ab627aa6f3c07d0c1a1bdc314860b0dea17cc07980ef1c1e013425f80010cfa379c07f4e258a7e07a40784d459a8a28224e8c0890612030c2d485ad0756389403b814b1c322794150822113a22802712cd9f1c4a030c04485ad1c4e0a8411083a900fa183c37386451c1633c44ec4e0b80fa183c373869d1c15389604483090b5227140f28e249c57095c3bb4e27861238ac7134e1783ce385a715c3a9011216a4714c1e31c2f385c03e4e27811216a44f889c503ce389607b8e0e9baf375c7128a2f0b862972712ca651c470e9452b4e2180fa384c3064e1f87560e9453c4e1d88a6386270dc4531a2f03cc5478a011a2e26345374dd39ba605aa4c6c2bf1319382e2d48e0a9c3305240a58a369c2f03dc30786e70d3a183437b8629148626cc7048a309c2b07ac6784e138dee1aa2708c39114b9383e03e860b0dea17cc0268003100138364e6867d111f12fc296888e9c1703dc5214e09829203cc00482bf01fe095c4fd46cf9b2619f2079c0f30b56030c36784529bb316a46ec4e05847a0a823d9c5ab0b520d82367c6cf01e60eac33e87b30ab6375a3d9c6cf01e60eac33e83a30aee15bc2d48e05146606fc4ee84d9097e1eca6a8c5331aa1381607983ab0d9e37d62ad867c9baf0e8c52b483d94d229fc28185770ade16a42d6883d13b91b3e2d580f30186346c3674dc586260ee2367c0f3018616ac367838b08a536ee15288228d9f1b3c6eb4ce18b523382367c0f3018616ac36784528df30c341848a6d08ca29a2367c6cf081a03cc1d1855b14d11b3e07985a90d9e1be453a8d97875633860fc85508df303cc06185ab1b763382367cd9703da052403e860f0dce191430686f70c9e095c07984331c0a27640ba81c71a7611f428386cf0df21bfc2e24ce19b2e07b40a4807d0c1e1b9c34e860d0dee193c30586f50d5a095c07980c30b5637d45218dc5096a0d8c1a0836919c2071422981c901060eac03889009c0b365c0f6814900fa183437b864f0c161bd4356825701e637d406185ab1b8a0d040e3845302ea0eac4f54df5818616ac2298ded87460eac53f4dc58b560c246e283b89bd716ac2d483a706c20b04061844f06ba09dc07785b30b5e27e44fa838f060627f469c83c111ce04dc4bf82b1023a1cbe152872e9b2f365c0798deb074635126f5c0c31a6d375e2068a529b7702242294d9781e6)) (q (ReplayFast.packedGroup 6 0x358432c875f1a76347c2f28d39061225ba2a2c0f70b5207ec6fd415f82be33dc07b85df01e2013407982af0a8a140c6c645df81ee030c2d585ad03f60a7415082a30442291c2ecc5ab0b5a030c08b80951a02046467b804d0bb237540a789988bb324cc0a2895482bf03cc4b080f312da013407b80c30b5216b43bb896303f60a841108cf30c9215442a686bb074a12d4350896f148625aa026c0f702be01342eb81be809b057c06185ab0b5216b40268117002e0d84044838b075238942ec404d82be03dc079896112d6079402680f1073a12fc401415f81ee057c297c0c30b5a07dc150822d053a16cc2d782b482bf367c0af80f701e60abc2ef852f01e1177e0af838b1b2603da0afc0f3055e03dc0af85d903f603c403e860b0dea17cc47185030bbe27622ecc5ab0b5a030c08b80951a02046467b80f7053a0a84151822100fa182c30786f50dce18c430f8165018a24ca0afc0f704ee03cc4b6896102be0e2c1cc86ce82bf03cc07b80c30b5a01f4307877712c61b9c0fd86451ac60a8207bc0f3018616ac2d485ad01ee259c67b8117002e057c5188361145e0ea41d083a70df219f20afc0f301ee1df44b385ab0b5a030c08b8095002a0abc0af89cd13e2214c281867d03f20eb417a814f146e14d61d58ce085eb0bd403e43ad872a28ba17ac60f0dce187c29a80c482bf03cc07b877d02be05044c2415f81ee03cc4b385ab0b5a030c08b80a51232359c2f986f50c16079403e838b072e0bd207bc0f3018616ac1d680f710a6175c0af85a90b5603cc06185ad0bb229944b58117002e0d841d0855b14ad17662d485ab018616b431085d9022e005c052836107160e841d386410df3156c4a683ef14f119064968a7f004237022ecc0f3018616ac49785d907de114c4b9462181e633dc4ba839d00fa182c37a85f30bb21ecc160883e8bb303cc4ba83a11431175e1d48ce081ef16ac1d680f3018603dc0afcd1b02bd03de0f380f301ee25ac4ea8cf711e503de1d681e7009a16a42d580c30b5a175c08b801706c203dc1d083a714fe170c53c45d783ce0134079897512c235841ce8802809b16a407980c307521ecc00b82c1199e25a44b5896112c60094181804d0be61bd43208db8875b03cc15785d90eee33dc31083ad14a617643bb85ab0b5a030c08b80a5128a0eb42eb807d07160e5c1cc8cec8baf03cc15785d70a0627e22ebc60b0dea17cc67743ad8bb203cc157877719ee18843bb85ab0b5a030c08b80a5128a26f42eb8837123e008403e860b0dea17cc02583090df20eb422748378b56030c229894500fa182c37a86310be603cc15785ab0b5a030c08b80a51a0204641d1888f0a06267441ac2a502c9175e3bb8cf701e60abc41a85d71afe140c6c445d78bae256a41ac94b07de29ba2ecc83519c220d44808835018616ac2298835106e079c2ec891113ca366469345d9906a176441b8cf703ce23ce6718948906f079c07980c30b56258422980f312c605d42d4815f12e617dc47945d9906a338441a883719ee24040f385d913b2338c4a5490181e6030c2d5845302bd176615f839503ce030c67b807d0c16183430786f50dee1b9c2f985d90c8a238c4808d75127524062d585ad0186045c052809519ee05d40068021120a23de1118cf091c716ac2d680c3022e02946b38912906f20d4079896d19c2030c2d5845301e625844b18175072a079c2d4815f11e520d607980c30b5616b41c583ab02be20d408b80a510a620dc48e807d0c161bd42f98d66911f244c4fe802119e920de2d685ab018620d408b80a501e60eac0af83a50716079c03e860b0dea17cc44788371ace247a447cd67124120de1c581e701e60eac0af80891c1520d607983ab02be0e941c5808912da25bc4b581e71c151e96308807c8eef03cc54643ad81e60abc1d18ded074e29a428189fc81ef16b42d580c3022e025467b80f3055e0eb41d380f70c4305344ad894b0baf140c49e40f7928a0e2c07982af01ee188403e860f0dce187c2eb84bf12b6066e11180c481ef0e2c07b8a7513b227ec0cd894a875b33dc2d685a90b56030c08b8945012a005c18483af071603cc0af83ad06be0d8c3bb807d0c161bd4356843907711dde079815f128a2a3c50089e512aa066e0ba82230335188650484bf1389180634c85f282bf05340a8895519ee25ca07bc5e7148503ce079815f0c02057c07b838b1b2514c6152882082bf03dc1c580c30b56057c29882f588a628da0afc15f04ae16b407985ab0eed0a6e17a829a8c270a9414d415f81ee27c44fc839b19f237ac50040f781e6057c07b860181e216ac2d4853f8a5a1e9207bc5a902be07ec07b80c30b5a0a8429f8d7713ba08f4670894d1c460fbc70f453f8a7e078c061815f0b5a07ec150822101ee16a467886490d76184c03e814b1c3e154229fc0f702be36944fe415f81ee03cc4d0885300fa183437b86290c9e057c29f8621145e375c42989a10b5616a42d68257106e03fc07e8601000e026408c81c1039207340e58d6d106a140c52946218a7e057c07b89a110a601f430686f70d52182c37a85ff01e616ac2d48621146619f44c68a311a720e8451e88ea8c4314fc0af80f71342214c03e860d0dee1aa4327862901e6030c2d5825701fe03f40048007013204640e081c9039a072c3008621106a170c70d4835925a) (ReplayFast.packedGroup 6 0x254422d811912aa055c6804345853603bc157834303ce33dc02685ab0b5a22ac44e88a304460534152807d0c16183c37a86e70c62187c0fe8899014a35ec08a41fd812e03120ddc04d116101de03b829a823f00d42d985ab0b5a36f203bc341128201dc11189c880ef07f43fe405780ae01dc4b68a8d12d60e5415f896712ba050c4b5896303da01f430786e70c3e1a7430586f50c620a942d785b3056207e4026889f0af615bc0dd8179023e06bc0d88245096a05ac06b82f907ea25c20ddc9630b6616c44af81d903961d4a08fc1f9009a227c0bc81af01b603541108db081fb0064178407780ae01342d985b10b5201dc45a8a3113e203f433e8503023e02440dd8053006a00dc0198d4d03b2238446d8716837719f402688b5066a1ae208fc0771462015c32280fd8b5207e46bb83ad130a04fc4298a2f00fa183437b86a9057e28cc67083ab146e104c4bc40778b5e16cc15880570b5216b403b899113f60a9412b88230c2614d42968a7480ef015c2d785b3056203f408f8077068a095c0dd852f01fa095c0dd80910b66159c2d585770ade16c464b8053066a0ccc26984ab086e14c40ec807107821122298c179033110de2b785af0ace167c12b867f08de10dc28182a5133914be2d985b103ba095c04885670aee15bc64b8053066a134c25581971aa216cc2d881dd0b5a267447088ee832f05e40cb434590a628244bf82a50b8628041cc81490b5601f430586f50c621764224407780ae16bc2d982b101fa047c6a28257037601dc1a285ab086301fc0418452868b16bc2d982b100ee16ac02986410b560ffc22440778bbe01dc12b8999054a19fa08fc0570b5207e46bb811e837716ac2d885a90b5a00d40198d4d0072236c1c387290e5a0d04392411f80ae07e42d785b3056203f40a488530b52338404183ab0376177c01986f90c1a183c37b86e70c52193c34e83450a9a12d4265811f05f6014a08fc11f05f2295c2ae8a6081fb14c429a80fc823f0e541c68a5680af015c08f84311519047e02b896712c2079c4ae814312e617dc03e860b0dea18c4152811f151a16a41d2854b096a200a08fc97312ba25bc22e816a80af015c5188985027e047c6d98a0d139a079403e860d0dee193c33e804d116a191404889f103ca013445a85b302ea140c0e181c9039a23ac2978d528d73156451d46458cfa156c519411f939a10c408f4545806e014a218c3ab0b5226bc69b411f930a04fc51b8397023e0e940f2807d0c1e1b9c32289f103ca27d208fc985027e079451b839700fa182c37a86b9082628cc22e811e881b082412c411f823e0d9c21841fd84fa1512079c04d1a59015e02b85b30af615bc2d782b103fa03cc53a8991054a1b3c537815b049214b46df40f383fa03cc0ad857b0ade09242d785b30562103414d467f8b5616a42d688211046104c2818a8e83fb015c0fe867e8d9f170c53a467f93220a9453a85af0b660ac42d485ad13f6095c29688228bb311540b541fd8b5e16cc158805703ce05240fe80f301fa1764046808b0746351412b867f0d9e183437b86290c9e1ccc003840d01fd1cce04680330b6207040e381c90a0601c41c18c9d0aba2a4a2ecc5af0b660ac409b85d904ae16c40ee840d0eed19fe41e8a568bb3079c2d5897f11ce0a9408e85d9084a1cca07ec04d0b5216b446a88ad1146140c12b8dba81e7015c2d785b3056219fc07981bb0a62079c07e807713c9015e2d480570e6f021c4d7467f8b5e16cc15880f30bbd015e02b89fb04ae16cc2d585af056226441528a470c2716ac2d68821087629ba02bc057074a16ac22980f28bb305242d585a911ce25fc08e82a502d21cdc399863706863302079c5af0b660ac40f381490b5216b429881bb0c26095c2ec841313320a94411834300fa1844369867f1b5a03cc06a8a1e8bb316bc2d982b10af615bc2ec86590535184e02a85af0b660ac41d7857b0ade25fc6a586130bb2196606a8248837716cc2d885ad03ba04dc32c82570eee104c4cc81bb11f51dde2d585ad10421f1c15281cd11b919662d588e712fe280408e82a508261cca298c04d0b5616b445688a3192a095c298405780ae271412b85b30b5616bc2d682b112fa0a944108413148e27922ecc5b30af615bc2d78243055a0a6a02bc5d903ce16cc2d585af0562015c52380fd811a05242ef825702ea1be430686f70c52193c0e081c91aa6196408c80fd01f2027c68e46f98d9e37a453c46cf871a01f232cc08d0b66353c6a945df8b5e11c42d5897f140227f4152841308ba214202bc5af0b660ac42d585b1070a04dc52385b30b6207742d585af0b5a11c432c82570bbe104c394882b106620843e3805702c6237232cc5af08e2239c4bf8a0113fa0da4152845d1089176602688ad04ae16ac52385d880ef104c2e180768c8311cc224462187fe11ca2efc5ad11f6266453c811d06d21c922ecc5af08e201342d585ad192a233446288a308ba20ca2a2c5ab0b5216b43fb87f306821fba297c0db0269057e1d1808a81ef355402e40f38826347411189e481871c6413f872280ef2a3c2d7847114fe16ac2d682570b8620cc22e899c809b03dc29780f7018616ac2d485ad02be013408b801706c202241d3829d05420a8c11085d8809b03cc4b180f312c2057c4b5804d00f201dc07b82af0aee15bc2a280f109b2)))) (q (q (q (ReplayFast.packedGroup 6 0xa2e0f382a5051524ce2448510925f079c152892d90760a6c1454927804a0c0c492c2f912431804025491f806601ba48ec1530156043a48cc525070d244e04180810f9e12242a8491187fe11b2483c0591132059a482c0391939183615281430c19066e0a6819a920300ac1b8805c91f7146c42248f3806e0cdc02946e586621b92477c0230095177e24885de91d70b0c17548e787460ccc1e848e388aa0f42470c75b033d237608e816491b70e4435348d582b2022a468c01f06260dc4466c04b1bbe016a464c51d0a2d231624184aa91830a7414f826f116122f60f78d469173095c0a480f8916b0a7c458c20f19610a46148808a915b057442846f582e6070c37a818c9157154c2a888a78912145a451c4630771227e05180cc8c270564309489d82ce016c44ccd650c65225e1d587ce911f08fc11c858290a307ec65348458906145a41fc6190c0520f618e8463009e20de6b88166906710ac0b3482b9b6a32ec12c482386e2016a410c0911941200e23181668ffb108c22947f783aa074c2e047f38d4e34423f7c495031905ee0bd81928f9f07ec2a947c78bd2012a3bec5e30cc51dde15c82f883b7147c0ec41d783b616fc0eb473383f60a72396c6ad07711ade28e85c08ac71adc2b14297813e04fc30185ff0c0a34d403b8637018a03e40b2822104a60a8c14b472980b21bde37b86028e4b17a40274717811e0dfc0384611839605cc30842c58d160a9a161c2c50586160a38ac04919a61be237ec1fb053d1bde2f480488deb18f432846ef8052074438a46e783920d12372c59d09f51b8e69e82f88ca7194c6f8828a8c23078c30846e18026328a36dc1411a551b4e26d8ab083fb05040fe461b8282186a366c38f13651b2e0f58d5c86370c7418d46c98dde1b82352c6ef0d4919c637786708d871bbc36145dd8dce177235ec6e70d9918f6373863c8c331b9c30c46a78dea25922eac6f50ba91a3637a86a68d171a3434546798d1a19e2335c68d0cd51ade35e86b68d8b1b6c36546bb8db61b122f1c6fd0bc51ad637e86c88d071a0c35a46978d061a5a31fc6bb0c7d18de36986368d231bdc348463b8dee18ea2b1c6e50ac51b7637185628bc71b742b1400d8bc600322eec5dd001917562ea800c8df3027c68245f7827e17da2d3c5850b4d1b3e0228c9c895b161c25645138b52144a131c5ad04c5167e2c2859e883f16ac20f45178b52145a210c5ab0841108e2d58422883b16ac20e44ab8b0e12aa259c587096512be2c384ae8963161c25845158b52145228cc5a90a3114462d485108b4316142d045a58b0a16922d1c5850b4509a62d6826884c316b413046b9812231e2026c04d11a91aae02688cc8d530134464469d809a2312340c04d118119fe02688bc8cb7013445c464f809a22b2326c04d1155192602688a68c8b01344514641809a2272316c04d112d18a6026889e8c4f013445a461f809a2342309c1fb1b41184632681c28c1f14842e0460d9bca0122305c1c9032517de04c811b01f1177e247801a8a6b174c2e0452f8a4a07621a2c1e7054a080a1a1c65b0c9d0ace2928382855f05241118ddc85573744316429b8d761a0208fc2b30b720aaa03ec6830d5501de37a862680af01f450a807d141a214c02b807d037614d408f80ef0af615bc67b8245055e16bc2d982ad0b5616c42d6829b068601dc2ef8ccf022a021403f81af02f20764038813b01ba0d1429789828bbf047c67b85770ade005405281af0366039c04081f900a60cdc269453580ae047c03e8cf70b62177c03f80530bee36ac29a80e68bef16c41c28c97070d177e02b811f00fa33dc2d985ab0b6216b46808117014a04ec073808d00a614d6199832d070510de0e8802900b10d060068dc30c9101f6026807d116a038451a805701de37e43be407d80ae33dc026807d1182252c06d80e114da0d040ab83e714dd0d065368cf712960134460811f0b66340409d808d00a60f9c6e68a6e80fb0d0442985af0b660ac402b807d01b603841a28437010a055c29a852f132e0f9c4cc452f829a0a942974535872e3802297c5ab0b5a14bc08a81191a1d14be00a809505e910de02b85af0b660ac4429807d068a047c680813b011a014c2978437132e0f9c6e689988a5f0e2c04581f9137910de02b8d010232214c1a2814d075b0a94687434590a6015c67b83ad072a252203eccf7009a2274451814d054a0d1444c8097086e055c466839700fa182c30786f50dce18c430f816b018a088421a829a886f01342d58d010232059431b86d30c2201f41c5839708a623321a2c04d115a16cc2d585b11b56029444b81dd199e07343e78157081223321a0c05701de01341a0877d116a03846ff434180ae33dc2bd856f049216bc2d982b1068227644c8894b04460a943ff434180ae33dc2bd856f049216bc2d982b10536079c07782af06860d1407083ad029a0d0403f852f00f90d0602b8cf70af615bc12485af0b660ac414d80ef055e0d0c1a280db01c2047c1a0856700a60bec21b83350b3e094221bc1e7075a053403e860b0c1e1bd437386ad0c3e14bc0ab8535023210dc04b8921124a249c22c83b88a6b05346c5822313c20f9c4f2452f8b5616b468081170232025421bc14d0c16183c37a86e70c62187c0628223106a25f21d6ccf71266050c152807d0c161bd4318816b02ca) (ReplayFast.packedGroup 6 0x379c3804e07997a171a702c2e114a538060a980ab022137fe68f85989aeb13bc6ba4dfb99f637e636b855e863b3514375431b863a0c6a6fbc2771abd37d600981989be32b8c075497f8b0a25fa6f7c52d09ca1f626f6c2e1096137ae29687e69bd30b9c0c884b09bcf1bb42ca4de585ce0e226f0c0e7065a038a6eec4d909f1376e05280be8cd31374334400783ce001a6bbc15b01992b9626f8ae49ac300a46bb43219ac20c82653c14b194d24ee013893a931b0e544c64dbb803e37820bfc17f1b7536c61c68db0889f055c2274dd982ae366a6bfc0271afd375e28f8a8e99df0564677499189ba26426eac27f0b9137460ae86fc941b023c50641158b5616b408a80170b52044c043836102aa015a659c157196532760198c9c9b9b12fc2f24dc9821210826e1c1091b83107c6dfc581196136f600a800f033136ee11581b29b7305e40d94d3b8906146c25649fb93f6144a669c581048d2e26669804a921300dc4844ae3913e03b255cc08f00e524960e583448bcb24942f241a582ea0692513c041017d22465718a27171121ae273886a89c7139c27184eb112121a6299852d10d11b4e2c6848109a50c7618e86d286370c7455c831b15750c7669d831c9b6f1e24435c4eb0f61219e26e84e709ca21aa432c86709c22192394c01f0e5132ce0598cb290a302344284db382e207c40cf491f811a247a3ecc7d90b8936c615d8365068d1c16150829f04d632c2227c3a70832113a2a6c70503121c2a2a5c54b011215326d6c03f00d92b9623b8ae50b2933d625f8cf48be317c42e2489d804e2272681c1711a0536ae09381668aab13fc2aa4da1837a06826cfc36305d5366e20c81109b33064c258446b88d6170250cc1c10caa28626c9c125113136361f1858295c7049408d8ae29b170dd41e64d89881603ea6c1c37505d50c6618c8a3e82c305841014d7b828235ea6bfc12500b52276092889c9a7b009c69e49fd8b3227f42af4d7d8446186a6bdc837009135de0e8805c9aeb12042554d6d82e2067a260c5330981358e2998cc984fe171a623c26f02212aae664859486170c2c18a8aaa8643358c62383211891358e18b831918b93586181830f061a313269dc30d06120c3c63540f5803e03d237bc1eb1a7503d637b80f49abf1bec2ca4ab5956a0bfc5574d5d828205aa6aacd69146d354e01581cd01ed337666e864e9aa304241078262863b354418e831f18b9354662a832118b1353e23280e49a9b12042564d4b89fa13ec24084b099c707c46714d45998a087a5f5c1cd17d534f6092883e9a6f0d4c2884d318a4a01ac1c44d2d84fa1722695c2bf068d347e33286ea907f016c41f80b8924b002c00189249a2309bc68849278572249a334c9910cd2086268ec4f5033125762d6895c9a3314cc2e24d178d161c0a4ccc2751331344608481349a1f120426b428b82860a2a681c1e5100117962f281a09a0302c4053813499f305c467ac1f3034133ce17c807b03411f1e1dc87c70d6133c62a3848909a533be0fb8e0499db0de4660c2c106b132ee0f48d469967105c08b4607830206ba003c257039a32cc07c8001000e181a659c62f0fd219543028ddb00060162656c26f0b81329e20980fe8c0f078c3034ca38592160a0d2c1eb0349328602182f0993b02340294c97878a11c264ac275026e04ec052811698f30ea428782c906b5303e077833f0841150e135854295cb1bac360849695c316b413585c0956317446564aa988f2125a549c353070d294e2408a52951f120c2894a8d8a5a0bce23c82f30a0d29fe13a852500d6077253cc2dd05ca006a53ac27f054d29be6078aa90606305a536ca9d17ae0c0c5ec4a698a460772532cbd317b6140c5f24a618b9e168252ecbed039a2bd2529c4f10955168e20085a2949f31dc2e34a3d8a52171a51dc5870a461702334c6bb0cd128de103821a946b0a0c63e4a3388f21262262c4c50b0525161ca89448bd717ac3804a31803e012c6ef80f4945f049408d8ae0944f04845724a1f807e01c250cc1e3107528560bc81b0941b25cc13a806e94130e5c3534a0583e205446a34a0195ea009c59046fb8df61ba24fec5ed0de127ee28c851d06b127e600f836900b5181e0e680590c0e07024fac503069127c63f4860500b527be0a3809f01f127ae01780b893cb147428949e183ee06ba4eec3170c2e012a4ecc097013e2afa30bc6170171275602289d1894e06624e6c0450035122e24589c58b1a160a4e1c083010215424dec2710a4a018c0ee434383c6080c1a181c0936f078c0b981cb038526ce1ce84b705f126be0a980ab0199268613b82608a870a341078260887b10f42a185c4933b0a0c665499980d604ea4cbc46f08e20ffc1e649938a660ede1db83d28b4f10042d3499188ee12624c2c5330b8d260e200846e92ff173c2e0497d8a5a171a4bcc3ab0aa525d604783ce8da3093c2d142f3892e1b0c36842e985d2004c1794973811e01c24b8c03f06f225be16082ea92db081c13f822692d714b4285496986a610724b3c109083d2596243801a92c71bac2cb49618b0e183a4afc487090a006a4aec26d0b81256e6e482a692ab037c09a4951841209724a6c00f03251b7626186c50db922660b2889900b1252e01f806e929301040cc4945857e0c3c4924941804e24ec49ec1fd121a17fa49dc12500b1)) (q (ReplayFast.packedGroup 6 0xf5c29385c11cfe111603085d1041e1604137810912ce108c223844506b604dc6528013010201c21ebc6d107ad1df61378e688da322343648e8b11010f5e10783d68d93160436443d78fca223440c884f07ae11e472743d78fca223440c888107ae1df235fce7d00c215d436886bf1c311b2608489628d7f01842ba86d108f201841078575040a3a2472686bf07ae1f343dd86c90a5a1c0466446bf9c9a173435f84db0b3e0ff42738e788d7f062423c8a330d7e0f5c2f14e7988f239e44034e8980c209bc2d68e0d0b0239a60848e69084537e63608df89d073a0c73e8e6b1cfd3a0e741888d1d0a3a24745c3d7087611e429685c50e021b242a188189d1339ac4404e87851a0ac2742c7e50402213a741c0611cd63a0c0808e849d0316247404e858b9a260c2008453077a11ca741c0610b9a09bc2d68e0d026e0e0420084729d0317341fe84f30b3d1b462e684010da139fe440842710ed1df623c877c9cfb09bc03085ad0a4e3832310c3c10c4139861e283bd0115258e7308422887b11e44b184e51bde103c21e4e7b902e38bc3f14e7589ca379c729477d8312081c3be4e4f831238ac1038cbd0cc6178c21983d512cd322e6e583b8949f1a342ff4a1982ea220e0f18a1890f713943eec593191628ca030c7dd1cea018444146d5949e1b523eece75110a39d472787dd0a8611e443d83d7087614b42e287010d921db23eece750fb939e60c4820707ae1df63be8e289cef019c09d4e61821209bc1a78e611cb539d67278e73884a1e5a364c2070d9139c60848cb09cdf03bc09a4cbd9baa32f4714450988f21422736c52d0a1139ae084826f196139a61bd813687870eec1e14669840e19a2727c26f1c9d31ee63d85969c6708043bf4a6198ee28f24c9c3a706b9221e1d0835c90f30cfc1c143b7867e0b341c1406184de018471983b710f204246588575049e298243cc061110e38ca1dbc0611c66173c437879909b613d427788871b8610cc2158879076e127a43cc859132621e2733c2010eb1399610087da9c9b39343ed4e5f94f212aa72ec24d0b4138ce1378e331c9f04246e18e4f1962160472e84229c6711fc13785211cbe04247198e6102f612c416f8e5b1961398603381369cbf1e642128e3d1c9b080442348b184de04244584e27802a00641f14e19909a379610087e29b330b942574baf80323992443c5cf10de11fa030c887175e370c21980611bca09bc0848e27085621d44068e53040e36626f2c88702122ebc713826f110a20441038dc3086614b42e28d998dfe3314726821a994b0a7c1324c3d874e0d6a5d7c061138b1f7421588498fae080442147dd8fba0804424488780c211fa436c6f10d8a130a42dc481095d2156296855e8b1f004400c82ea88ff11fc215842510d913362c384811389127e42a842b10b50aa629080671bc90856103822480c309bc03081091b86393c228834d1b7e108a030c06105c2101443782151b323984266828d0552127a266c2e705be09bc731449f85ce0b8416f852104de396c61e8cb1002a26bc4b280eb175e38642a2421580c20b7c72f8e61194a08521fac88707ee0fd210ac2e705be30f4253849f042a39542c784cd030539861378d9900c20b9c16f886f1cc20aa4733857504c13986030826f1cbe0b842028e609ccf30f4732c01507c63952731ce5b04c1398609a89af01cd397e2a18d98910f221c1fc885a9b33174c4374baf8a4209bc658812b19aa0e12030c86f00c2174c2908d991c0a150c2c785211c2e2ebc0338e5518790fd61fa8860975f09bc2c08baf07c5018629080611b33006400984851b31018643785d3080a14841378e1700ce01842a18e5f07060f440438c3d1cb6005424382611962033425584b1055204ac35c80e89cbf148470b854300ce21bc1378361187a396c0438015019a098465882a902563274074447d88fa14ac2844e5d874e11421dbc52d076d1f6629687d8987b09bc72d8c3b80362ebe0828cb088b3116461d8463175d116622d845917552eb65d68c3908ba30f272dc215042e006a70bce17070d396605c86d902cd395e160835a9cab161c2d68215090e160a729c52d0b8914f629e8e2c92d714b437586e919f631dc4b584090b89394629984e10abd393e0ae82649c0b1484702486f8b0e1484656447f90f6109c437443d8a5a165463e86eb0dd20a1c1448cfb18ee25ac283843d08fe2862726c0b70269392e2be84d89c9306242728e449c8f0b041af4e458b2a323437585610cc9390e2bf82609c83083c14982609c7f058c53a487d90fa109c4394e3d8fb610943ee4e3b83121e6a3a3ce3b084a10a43a34e3b90f610b43a24e39841e09a271bc1890ea532b62d68cac92c7081c36f89629c6b15942b484d2916b044445a82648d6b1ad43744daf88ee36ba4b2c4b3095a0b9c4b24e338afe32c2718c41b0b0538be0c48d1f840e347c2cb4e2d9342171a715c1891c53081c10c4dc384de370a651c2c71945389e135820f051a098a711ce230e8610ac3a34e23885a10bc4374e1f908610bc3984e1d87420d6a26fc4df0b290b161628702916b044445a4e1b80d2077270cc08306c1385e1b083a1071138466a584b29c1f0244029421d840e08721e1c3c3011538362c285cd0b81382e1d7855e997309f42ca8cb908190b2616482c1095538262708d191bcf) (ReplayFast.packedGroup 6 0x18a2776c2bf072a0be2775c01f00953ba603f80870799395e1d08e5684b7083412d4dd3847a08cc08f46119586184456346978282374c06245e183c61782304c6970c113b9e01b819903263b9629184aa9dc709d428f8e0c975b1734239445988b22eb2770c48109de12b261ec5e705f2002c40048a3860a228a547c2c11879177628d8a8e87b30f642ee4edf86a6108a76ec1ab03253b6e2db84ac9db30e9c1ac4eb98a66138451a492d8a5a37e4519465382a20e4449641c18496047a0bbc25502ee194c0e04ce9872233a235dc4790d763ae424c4ed78a5a38be71782b09bf737ec283497586ee25d21fec5cd07fa167a76ac1e50bc917ae2f585c89da7008404c811b01f63a7c0254ed181223b3e0ae815e9d9b026409f80fa9d97116c764c14502cd3b1e0558dd893bb00844ee4ec585720bfc168493d927a35fa6f3c333012211946f34ec3811e0e841bb806f00260d625c4c1fd00422e224aac4891d690fc6084826f12a90f6e04b83db07e11b8e1ce81710dc53b060b28d719ae2012a75fcbd907de2f8275ec2090bc53aee106827904493ae60c281d89d6f09b41304eb58a3e144a1a0c171068236ca48cc06b12313ace2e884709bd314946f4485182ba2142758c26d03b52a4e28e8a92930717344c14e978a463a5a73ec5ad1cf9168e2c585cd049a168a497c143125d1b8e25f86e319e90c4e1898eaf804a012a756c6470bf23aae02480030341330e01b8cc29d53010c175495b92b6165237dc6fb0b252ace01f804302652ab61908aad15662aea753c5730aea02d2752c08d00e1210e42188469d4712cc256848505d53a862bf857104893a7e69085f49d3b009c0a1889889a313442c14e9b84e604ea74cc15d053920662c684d687f70fec40c435f86be015a74bc487031e12b274ac213022d381e13e8e071b693a4e219846e839f2f3c57a81cf17d9210e213884299bb082466e4e918b7204ea131c15d04c53a3e13f827d0f6d337613e825a8c93015c66e86489d17040c7454e8d808a12aa745c0930115208e0158822929b00544a64e89826e04ec73e80a519be010c02b8e878582006a741c35f090a0b042584e7d803200542d581171a0e021c73dc7b300ad20461638358863b120c18e43fb90220fec40344118cee1b7c208825a9cf307dc0d84e6b825603b2734c27d054d0d3e1a7838295670c0455948058b1a38642c147f98ff220123f6c27d0fd93706010804a8cc3370433087669ccb0c1c18f8aa09c33084470c4717807e1c5a727c15b01d5393606380e4863b0c742894e198426006a6f3c3a30795370613f82830ee520960fc81b0900b209414188049aeb09446114d01886632925d1c581048525ae60282a517451fe613f827d0ff1258e33887008a6b36d43b9448b814e02a42c1431d8a3e120c29a84ad031e12ac022851705820c7413a85870b52258c4b585c10ba6122c24185870b5216242c18d010035122e18e851f0906145c29a84ab095a01140c78963058225ac1d48553010a006c083848a92c70b041d489628a6b147c6f7831d0a3e09d42c385a9094e37046ba85349b83120c28f85170752154c0c8818f063a120c28f8517075202146f383570036041c1f0848b88a2107a223c27d13090c76241851f0a2e09d46f7818f032229fc18e84ab05820ea470c8358863b147c24185170752161c6f78a7f1b8206440c7818509b60c742a985a90a3e09d4706848b1cfe0d5c13a801b088e041c64ac05f026d1e9e045805f1929122e2d4851f04ea077402f848b06ae111e223808a89170d64163848b040a35aa223c103088e006c1f0841e863b147c2418517075216a413a8def020229fc0c8818f1c1a14a404285491c9a13ec13a84db030a0d6400b811708a624441d7831d0f4e10ec1e9431d8b2a04d405b831c9c9b0d5c70cc01b020e37fe05d81349bdf09d40ec4dc1830a14a43b5877f1c52198c63b8cc892d70f8400d410184ea120c28f851312d604040848dc104ca07ec0ae88c0820304046f3ca7f08fd040653f81010a3e09d42d48e0d1cfd32966f385c48203120c28f851312d6161c28b83a906b20b1c16084ab1bde09d465284b10b2209440c281dd00be386426d852904ea37fc045810104ca38be13b8c7c9bff136c1f981fb04c208146ff4e1989b614a470c8265025616543748c7701da1ae423684330b89386645687cf08da13c41e64def84ea16a4107848b0f9e0982652c59112d6147c2c385d312b925ae241851f0a26329453f896a85230a3c1484ca5910209d40848dc1115a09924b5c58708fe259e28f85a91561258e53f8358910309d402f81dc90f709dc4be477d89ca1df23eec52d0efb09fc63e46c987f21f4a35fc3f91081149e0848422888b0744394443d88f2141a204c3a901150f5e20486bf087a39ec1eb443d8b5a018420485d104de11142b685c1041e16041eb82530a4e1df421e4445881239ac1eb82530d7e10f622287db087a1eea35fc0610ba209bc7434445831221ea204c3d70d7e083c73d83d70d7e1b2410787dd0ada09bc2d685270b82111420446c9841e1f7436484088fbb1f3471787fe8d7f39ac1eb86bf09ca10243f186d18312391235fc84d0d7e1f3226ac58d09a9102627285930dd633ec23c8def0a5a141c2048e648d7f211c27285930fba072c4b543d79d061afc2b6826f0b5a))) (q (q (ReplayFast.packedGroup 6 0x3c2a282af15b2335479c8acd010e0f4477489650f120c54435840115a90abe0248ac503ca0abc56b8fb50e290abe1578cfd82b62af2157c157157e05745658049158a088c1578cfd1596012456280cb152a1ae46d98ac28e2b032c54a8049158a04f43d28cab09922af438a8ad702ba055c56582af157d1c560658a9507ce3dca065cacf0e2a032a671c3ef15791c566718abd1582056c56b871515b204f4043807f054a3efc0b5845508b60f441988ad49f7f338c55e815b15ae012456281f1027a18c47da86a69f7b35f45604ce380922b1409e8ce28e2b1c540248ac5027a2b3c25d830f187a07c4065c0cb15951c5638a8fb795ae3ed61cd8ace8e2b0124562813d02b6057455e8ce31595032e0ac815d157a03261f78ad6809301247db8a948093032c0648ac102b22b2c04280490bf6339438a81af02f22b1c4928ac28e2b3dfc06440cb8192021446c88d7004600945618acd02f206c40d7858d0476032c4e646db9efa2b2a064cfb715822af454a86db15b603240bc8ac3158e008c02485fb19ca3ed44928aca8db72a5409e86230db61c5400081e91a5d1c5609e86db0e2a349c55f81f502aa2b2a7ddcf7515b53ee61f48ace9f6f2b3c14dc29b1ee32af456480e11f6d0a6e0ad80d715ae0f9456a40c9959e3ee404281af01922af41f78ad702ba2b047b8829a9f73021456781af15aa03241f48abc8db7088456381ef010a06bc0bc8ac315921b6c0708acf1f6f0fa456a46db952a1b6c311c39d159d0a6e54a8acb027a02147db82210c460a6c1458ac704ae2b3c55f83ef02ae2b5a7dbca9515960a940f387eb158628ac0e58ac69f6b2b3c1f783e915ae2b54456815d1ef2024a7d9c159019927460bc89d09f6308ec2c182c3015e0f8a7d7c2bf05f13eb6152816a8eab075c0e587549ecf08f4565463b89962b6431d8a9501223d9a31dc173030a2b3c2658ad9096a020c011830f009625142f985f515a2361c31d81cb136e063427f8f390aba0b04569837506b51d6e3ad804a9f57225c56d4f8587de3e127d4c14515813e9e5648d1515853e9625a85529f47050c0f386a69f4307b46a34f9d9f3a03645644f9f8eb6068a7bcc3a51ef13e761108ad509922a540768233158a2b3c03d830d158e05d47cdc19f1f331d6c0274f97959208cc56249cd858627327cac14d1f272b241198abc9f23157456c4f8f8102020c2a94f8d83c62b1a7c4c3ab1f122b5a7c5c3051ee53e261f783e5157a3e1e06b8ad49f0b033455e4ed187363b4456b4f838ab62b6a7c0c55b15a53dfe1198ac89efb08b45644f7b827a051456b83a31ef311942284f778d723dd62ac8ad8801712fc1ce8d3f1af20be40058cf49ee72b547b8c0e115913dbe0f983091b99395e1ba8e569edb072c3654f6b812222b2768c38f1da22b4a7b4c15102922b5c20c8abe9ecf15745694f6584de04ea7b1cac91ec3035406c8a95061a2b5277ecac1027e26bc55f44c981aa2b221a2c345054a050c77e44c5899213127afc27500be04ea7aec79908b31dfc22c8f5b84fa1dd2747ce8f0f720a0c3e14f4384da3d0a7acc2a5116524d64dc893507d226b27abc2b913653d5645b8f1d117d3d4e2c385309ea32a4452f84bf13cd3d3e02282f09e9b00ec05f4f1d807e161c78e4f4b808602fa78ec2c11e3903f62c3801101f93c563cc858507ee1e824a9c3e907ca254a4a3c9471e2a29627a4cf49097212ec5314f4993d212dc4e94f478b0a09445104f458802167a7a1c26702aa09827a0c1851d6139762168708821f02c408747ed84fe1fb271bce370f0126262c58e5c81f3027c30185ff0c0a34d403b86370df2262407c4f3f8072014a586c5510da522464488b0c962b2c546ea4c918a4a324279ec5750afe134a79dc5870a462ac25f5cbeb15dd3ce6561849515993cde08e81669a2f1a8c68b4f3584d609924b2c52112c93cce29084aa8e6b261439a482d905a10a43934a8d87120e14166833f1519085e1368e62821b120c00b82171d6a23ec13383a9021a0d62798c8cf0cca29ea797c3a90f9d19961848a5e89371b04332856109353cb625a84f89ad335a47144f2b8ac2086271dc7590b0e38ea794c2b104a13c9e2c3858509f93c96092854c9e47161c0ca85bd0b7632740ee4ef186ee023c77846a18d4205c40f28da09e4305c478fc1e503411a3e34c868e9e3b0de41784f1786760cf478b8f1b86fe252a78cc4e510b93c5e047808d06793b160178ec49e2b0fa41f38a5a84bb08240dc825c9e27122428942c985920d6a788c48b003506062c184d9030207dc11b81ae9e1f148c2564dc986a63722131c15704c52e060a3814b170119262d985b103b219223e8c9850fa13c360f187a48ddf0a940f386ee9e1716fc09b494982f22522515ca2b1bf9396604b81411cb13a960198ea49e1300f44b942599cf60b0402b420d8506083412c4e318b5a38c46584f078a3e0994130857f0162376428b44b38a4212ca782c53307a52e8e2b98ba29e0705e411e89e09b9b0e746e64d178286185224bc2cf092d2c5668b8a74961b2b54586811d16293bfe77f87b109ba1ed2780c7b103121d8a77fc4e509c21eb277ec1690cbf18dc32f4efb803e016277cc273026d3bde1d3841919813bd61d38cc09de705047604a2b9456080a778c3a107993bbe0f38d089673050c59c4115822a) (ReplayFast.packedGroup 6 0x3e0a0cfc1e50716020c00580490ab62b6c1d58ad711c63ea461e883b0d4e12ec0de85f315b23e141f2822115aa067c4798a94844707941d58ad711c60e2c7c48a9500463ea467341c795b60ea456883ab15ae238c15f816f0716002c024819d02f22b0c56381e303963ea441d8d471106157432a8d3f136e0be42828f8507d60fbc36e8abd04aa3d9a0d1c483096101ee1118091152a2b641d28ac908be2b140f28545096a2b3c0d18ad50662167427e807b0bca0c0c56684a7158605c40d08d290be637f203dcfb515ae01ec22541a395b22b3c25a822301222a541d2845f158a079456081c7009e3ab476a85f30c6e01e47da8d2905ea2b5c0d182a3054a08846e88aca8a8b088c1d280810aa5117e04084cb0aa5088e56c8ac9074a088c56a833107a2119456b8acf07de112e06c8abc84472b241118a9515820e9402481c7009e17e431b808b03f62b2c0a182a505eb117c0b542af82863eb2111c0e115aa035415741c7861a2b3a0dac30f136505660a28a0881933edc03dc38b009211440608d4e8017012400b800b157a2b3c0648abf00f60e2c1ce839b072a0e3c56d8ad715a22b4c20c8359089e2b0473083c103f207ec5628acb02b235f454a407b80162af428781c7158a088c5658acf036a2b5c17a81c7158a01ec3ea8ac685eb12d425f8faa8447002c55e81c7158a088c17a43158832114a17ac00b0c462af20e3cac1038e06d456b8ac703f22b6c03d800b157a07dc565814d0c2a01f417a86a70c62022402482a5029a176422542f581922afc56784070832263456841c780162af403d8095002a2b040a082f4836b002c55e83ef159d0326567800b157a03242a28acb038e01240da8ac5001603bc5678abd002e003c18a8ed1152a2b0430d82210c750c562a28acb038e012418a808b00162af40a3807b012a344c690862b04420a8412980ff080e10c22a2c1b5158a002c55e82230a890c5618a8adb00162af456783ab019118ee1508e5b0e09184e44b8ad68a8b071c0da8ac50c562b3c0058abd00920e2c1c7808b15a602447de8a94838f0c5456d81b5158a002c55e8147159e01ec04a8049011207ec5658ac70446095c0e3862b01fe0e6c2038714862b2b3c1ce81b5158a002c55e814700f620ec0de831519ea2a540fac0031a4d06d60778545036a00540fa862a836b2b3c005801500920e2c1ce839b15b62b5c0fc81b50116084c05a83e10861151600a854503ee3df40d745459596151456c84c70996184c5678adb073a18ae0058abd028e188e04a807b1a5d184e5678adb073a002c55e814700f6025400b8015009208840d78d1301122b1c690825701fe101c4fd836115a2329c38a4545801603bc26d854503f2133c55e8acf002e003c00a804911b2235c1f78ad70756114c1f08805035d15167538f3d09a615f405a450f82822b020cfc04b0006067a0fac2210365071e3158d7911ed002e56781c700162b6c0558abf03f62b2c563825703ea025456480d5152a3d840278ac10be617e415280770c6e05ac21280fe80172b3c0058ac509922a541ce8ac903ea01ec00a8233036612d47b08d42862b12fc6818ac30ab63ddc569400b8c4607d403d8d47159e3d8c00541f5815618ec55f41c7959e071c56d81f5158a02ac55f807b097e0e7430941c7862a154c46b88d9009202ac05680af038e2b2c323850f15a212d43218ace8a1f143c2a285828c8f0c542a8464383ea2b140558abf00f60e54309c6130c7704fc56046139ec630f22a2c23f0e090c56567854515a607d45628ac7071602ac55f807b012a0c5456d83ab07522b5c568814b08260afc3d286150fd201f407d842f068d0c560ba838b01562afc03d8cf5097e192c3ea86a302960c5456b82bf074e2b422a2cac70716020c0e38acb03ea2b140558abf00f6184c1d18acf15b62b5c25f814b0fa90c561c582f90d9a0c147c38a94838f02ac55f8095062a15143f481c707560ea456b8ad1194e095c56341c78a8a1fa40558abf03ea2b1431d84b5159e2b1c0a4807b012a005c0ba82570faa1bdc07f83950c86101c5688d5906c213fc0e3463b8aa60c522a2c31501562afc0a4807b03ea2b143d2838b0c8e154c25a86f7158d0c5656d8623159e2b240fa8ac5097e02ac55f807b0292351c2f48d3f01aa3d8449b8a9483eb3dfc00a81ae80f715140f08015035e151403d8adb03ea1b6a03dc63b07562b3c56b8ce3002a15140f0807b036a08f418a8aca91c70c247c58a9480f718ec56783a915a20afc1d58ad7074a2b4c2a2807b012a005c00788d911ae12d42658ad9060e0be434d8d2111c6094c72d8ca709a202cc55f48e38c760eac56b8acf0a8a2b1c0f68acb19de338a31dc54503c20054024808b158e07b456581b10c763e9a268c4cf09a11c562298ad68a8b0794562431583da2b1a002c00500950a6e659818082b33dcc04883a3159e2b04024815915b2022c7dd8f6b03f22b2c5628ac702860a9425d86f70c8e18dc471816a82b3335435c8acf159a0bfc5618755158d032e34183b880932b3c0248ac5062a2af40ac8acb03e2032c569829b152a0c241c785e5097e2b6c04380851f490c560658ad3071e0124562813d07de2b5c0ae8157159627640f882231a5d0abe7dc8abc81970abc0658a9506662b5456783e507d233f456b42af81962a5403f80530026)) (q (ReplayFast.packedGroup 6 0x33d6170819899df02540a08213006e05e41c781b307d22a146694ceb82f200dc6534ce38392242266fcfaf07d2319a669c0a9099a066265fc0cf01b62d62659c32d19aa05e40d780cf03f2036c6598b850ab62de2659cc1507d2308a656c0db1749329e53c8198993f1b4c2984c97806e0662595cb3307d22caa298c0370a61311e0bc803704da398c1308199002e121410785230ae601ea61ec1d707523ad25c3c03d0331070e0ba81eb03852d064ec8e9f1acd2ce6041807f08a1197e152865e966f147c2488512828f2cdc0a38141029a2e1a59bcb37027e05245a04b3796722cda264c04b1dd600840004269899209a2604c01b036206bc1f084cc89a30ea44128cc107c2134212fc15504be043a601c3091da92b6e03f808707a12b66135826080f701ec0294ad7806a3c4228cc55918d90d561aa8421084622b42be851895ab0e744934ad383c6351a568c5b708e50b161628984959f0e146d6838280170d4c00546db8922060a33acd3b05c213ea13cc6db054d096e13c867504b52b362788d4c95970944073471b87520d622b9ce971cbd112e22581f70ae5030e38d80c28cbf050c101865f02d51c6e13e82830e35096e13c825a959315742ac8bc4958f300c2ad8c08958b15fc1098e5e83e307c40f68bd29587046c7344ac1815a3eca55fc2830b91238e09f8f368db31b644714abd827e3b4a30ac0250c292a560ae8f78947b09b47834a09829636224b2c5ad12c90f5e24983d6800f052400349fb872a34aa4fac5d108dd27c61e389108807093420149dd8b523b8a4bac3a112e9276608d8ecc918b146c46249d582a633aa4c6c08f1e3525962d98e8892bb174464b41b3836606c411081e11a5d24de0e68efa9267106465445738ae6334a48cc52107820b841c14913866a0cbc69848f7954a1ae460d48e380c2149465648d98a4a386c72d48d783f21faa0b1c163162923562408d0f1b2e134a460c1ab0305224e2008bac90cf0f041c14865816e39ba41dc53318f91f5629986d48eef14944ae475588e6335407247158a5a14cc4494705874a0f42377c52d1bf22aa236ac6d50abd1b7602182ee8aa3020c04085530aa216a426846db997e089236cc51d1959068e28d81a28c8700ac16886098c12016a31fc1890d82331479584988c5711d451e8512851b06a42be8ede845308a42da88ad0c7e07ec0ae862b04e605740fd843102123494150422983f6057431583ab0c8622b40fd815d0c5618fc139813b19be0eac1468cb303ea174444b858d1226160c11482b48c8f0cc41e4464388a60424150463f83f6057431583ab053a0424229463b8282059a315cef91181188e24181a882bf0e640af461b8ba22b82284c52d0a11185618b8d711d95184e40186d913d5184604c89dc8bcf04dc01d81348273010401e813888fb06e423e45e5814a0442271c03b00dd032627180c88bb3147469b45cb892206a22d2cf57073a179a2c5c02b023a27c407d44038806162c2d24545890213c46cc450f84ea04d2282c3af08d913266238260897f0e842e542ad8b6e16fc156445f841e3a52225c5730b0209121f5c5290bb90bde11383e70b910aae1068da903860aac07d4255859a0cfc48c4223837208320fac15d08a1075e28f851683530d4c46441a1824a1bba0cfc2730561057e15d89f48193219c4324093807e3a1a03cc54b0aa60ea428b407386ee01ca005c51d126500067c68001044601e4049800b01922af2000c00b157a143c0cf8ac500162af41118a951a4e00040118d2f158608840af419f80162af42878223152a1a9c6a38d270be635e4001804f03420bdc567415f82f201e403dc081035d01260bc89cc8017002c02480cd1f2e2b3c03c822302be01ec049415f83ca088c54a8acf001601240668f9d1ec6179203ccacf02be01e40d4415f82be2b140cf8ad300f6088c54a81e5035217941868ad51ef62b0203dc4bf097601ec56d41c788ca327a0d4c15f158a07941118a9503522b6c25f839d03ea20020d4c19f15a6057c5628223152a01ec25d830f158e3e6437b419f958e057c5628223152a07941c783090bca12d47b78adb033e06a456581fb038e075c46a8abc83af053c30941c782be2b141c78223152a0c240f28d228353057c5628175071e088c54a830903ca348c1118a950612057c56281e51f3605341f5415f82be07e456d8f8102be06a417d81f7159607e456d81e104462a542ac8ad9064e2b3c566839d004a339c0a18ac08353057c0fc8adb1eea2b3c0af8ac703ee2b2c0fc8adb03c20e740d481c715a2395c1608375089a13fc2ee82ed1ed2011441d8ac30caa26da0e3c15f158e07e456d8503035207dc56581c70c220a9456041c782f227520d4c223152a2b3418181a9158e071c6dc87551585071e1118a95159a0c0c012815f03f22b6c1ce81f7159607841118a951f2a339a0d4c15f03f22b6c1ce808904462a5425a84c70352071c568844b124e2b320e3cadb158e088c54a833f0a0614643c58303159a275456181d703961d820afcacf038e2b4c024825502be2b5a12ac00b00920fbc12a41c79f22071c2658f82838f2b3c024855b0362071c045444b864e362a1f5c2211dfa2af20c6c1710046012c0c6863f0bf50bd6011875a84ab3e4c7c24223959e13247b841bd871e0bf43bb419f959e2b140cf8ac30446) (ReplayFast.packedGroup 6 0x2ef406289590c3a1a4416a82d9056e0d8c1ad440383661a540bc8519104a36e401b8199044239e4120816508063b9c4af809507d230d45df82a5109e0fdc34b41b38d2a05e428c88251b7200dc0d88199011202141108e79048203040b281851132074c298817f1dce15f44af8095016a03bc32f8c4118be2f240a682a503661a5c1cd845508a231ba44cc1790a32090419a8899104a39e46368c41166a317c1c7814d1189226673c889911720e740a6855b165e231604b81b29173156c61c48998ab6315234ac1790a3236e473c81c08a570e341b483b91b96017222cc2b908b114660bc8037151213421f3c51907d20f9c62b855b18c1146628c83ef18d2156c637451998aa156c62f424182ca05e41208519094605e401b8db9018e06644af8ee68a33090428c8db902f2209473c8165006e0664462853104961a542958899168a0a945b1489982ca090428c81791b7239e4298824b104a156434a452b8f0614ac3c24695968e2d94152877e8cbf14cc312c7831b8e1dea298cea11dcd146612084d088b30e746a042418a3205e431281b104821154044808508a109060bc80370c4a090468e851900a223cc19a8179104a1ecc27c85dd07ee1c5421c8b82848314640bc8625036202240428e791b7201444798335006e3d4c120823b1ba6031c0cc895f0c16114c13484588a3305e431281b10112021473c8db900a223cc19a80371ea606642508519048208ec6e980c70c1609a422989111eb91466312803702f214640cc8493036207844128e79066a059417d88b903260724298865f16c2226434a863702d6156c0a18b648a630a9429848b98c4a05e441283351686156c5a342d5805e0b5244ccb0916be2d7401782b905a914660bc8625036207844128e79066a033c06d8b55167e226428c8b7b16c20e740a18eee91330a945a84519871e14640a18d088f672dd42ad8b7e8c4b00dc11a460b8b56160c1efc3e107bd14c65b085198ab62d921efc3df003513460b28179094700dc0cc84811dcd08d60bc8a8883a705e473c8037188e064a0b2c179065e13440b28db9080633544128eff1cf206c40448b910c160cb417d855d159214640e98235057e0fa444c42358ab231920e9c55918b5059619784d10aba05e42988a7905c228bc48f80bb065a182c0b28d1501cd05960bc832f0a6229e4251803705ba0b84517891f0176182c11a8165023233543f58095035a12a43d98221096a0bec0a380c50c3a189469086a311723bb45db81d3164d22e65ca8c3711722fda517ca2f006e05e4298819309520772517c53102f23354196803703260b842dc827508e6388a0b2c60b19aa059458547eb82f21b4c0cc44a382f2325c0bc832f035e07e426884a314f2134c2ae87ea92b30e3c1c9838d18a51fae305832f12b2036c3f54959865e08d4753460b865e134466a8179006e3c0c06a860b035e047c0fc89590efd1ff63fe891092b32b241528ac68c1706640638a7882cb0cbc05b82350c16335459d8b61028e2d0c04c811b054a05945a586331a4222e2305ccd51e062bfa0e9c235065a33540a38b2b03a628bc305895915ba0592305ccd5046a00dc30541d3806e08d40bc8cf51d4a247c0e9813492b3256404b86331a420fa45c788b917e12cae0a38c3916ea2e5c04b811b054a05943198d2111722fe256ec2a512b1182e0bc8b3b15ba2d0c09f860b054a2d8457fcd1516ad25665b083e9185d1fae0bc84d119aa06bc0fc8559184108d63f5832d006e2bfc4ac82771ea605e40cc80e7094612a41708ac514f208d405985830b5216ac723805692b31fac1968cd512b234546f04aff8fd613441968cd502f206bc0fc855916f631b41f48c5a92b32d8461783e9187122665b58b6116f626cc0a1839d1a7e32ea3f5c179006e2262268ccd515fe13443f58b78913302ac65347eb99aa035460f460b8236009c305889889a300dc0bc819909520b745c281f90fd605e441284cf09a22bfc5b780371ea62b1453c89591e0602bc02b880492b30b7441284cf096a07e41c782fb12b22dcc5a68c0916563ebc0f18b3d1a7e351c09e8a4717012e1657f803702f22fcc0cc8a79018e156c5c24bf389a20bec57f8b6f17e6156c6154bf39b7212d40bc81af03c233341c780d5168a2dcc5b18d171f5d13460bc803709a22fcc0d7808903322e461608b9097e70b040bc8037193e06c4044819917230b842ee835a89a30b0401b81791d0e3d4c0fc83a90fd6338470c84d105c214c23d9cb9107521eca5b7cb6f01aa30525dec14d1a652bfe57f832d177a0fa45e34bbd95fe2ef25c8c3a906b22b146044b2b85ba29e4059880495ff0bec1968c5918d62fec50a8c9f096a08840a080c115fe00dc29882dd05c2039c68a8b2b012e07f431286a317e62e441d485ab06b12fce61f8bf3186631441c68d32987f0e3c66f4bfb865a316463582210282030457f8037011207840fc81f704b22cac5c88c63012e319c62e8bfb187e0e546994c6b82f206bc66681e103f2318c2ad8c7098c7050423183e91866318c15283931a16357262cc32d19aa31ac1f48c58972305e474382131ea6066407384a305c208d426885830bba0f847234aff99aa2bfc06d8c1e95ff33ac0528095195a32fc0a08cb304420cb40bc8037018a34d431a8cef18ba2e44231880311c6046457f808d09c6))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac10980e71e9609d40ee414d806e05e47a980b500f6014c1f98081142a163407f84cf0122020c67084cb0946051c0c9807f029a0b0c56b80e7049a09a20a6c3f30456083c10980e70f4e289a0a3c23b0c163ec207fc179006e02d403d80530102285425a8091193a3d4c3f584c7030227440a681b101fe051c1f4855b15be065c5b44147828e0fa45a1414787e61634041807f028e11442d18c9905760fa425a8b7b16ce0bfc22c8143027e2d8414d8b3a828f0f941f48b7681ff00dc05a8053029a0244041807f028e2edc07f845508b6114462b40ff806e02d40298091028e316c5db8a57010228540bc807b0fd605340d88b6b07e6131c110808300fe03fc1cf839918ae313c0bf8c2f08a60a9420c8697013e2e3a07fc037016a014c0408a1502f201ec3f5814d036202440a38b6b176e05040c084c70b1a08847a986a71a5e34343188095012e2e3c0b38d5d164e046456e80db046e03fa0a3c0b5193a051c2ad8b00828f00dc05a8053010228540bc807b0fd605340d881470ab62dc20a3c1470ab62efa0a3c037016a32740bc807b00a6020450a87eb13a2060411081470ab62cb406d8c16829b07f40a680db01ba304a0a6c1fd016a32740a68afd01c22bba0a6c23503fa074c0c08037016a014c0408a1502f201ec3f584c70b1a08847a9824116222efc04b83931a5e05340a78ba907ce2eea120c23503fa074c01b80b5193a05e403d8053010228543f589d1030208840a08147165a2c8c1c983710056338c07b41478282025c49e8d2f0726051a11ac1fd03a600dc05a805302f201ec1108091193a2bec62a8bb701ba2c9c671894083fb074c01b80b5193a05e403d8053010228543f589d1044202440fe82c7046a03845e08b03165e064c0e48940846b00dc05a8053010228540bc807b0fd63d4c04882210b1a131c0c089d103a607f4163824116262f1404b839d1a5e053c11a83e71785090605a8179006e01ec11080530122327416c839d19c6090216cc1411a5e025c58f42c7808e036c06e88f683fb074c01b80b500a6020450a817900f612d464e82c705b206f434f8cab03fa036c06e8af283fb088400081fd0ab62b9a16cc2c7016a327457b80e115d90b1e0bc80b5006e01ec0298081142a12d40c081d3071e1fac263858d04423d4c0cb82c701ba038416c8b0f012e34bc0a6814f174e2ecc1f3c2370c1610c216cc38f028234bc04b8b1a858f0e3c1108bb1028234bc04b8b2501b6302a0cbc1bd07ce1a6c2498d65032e072448041d3806e02d40298081142a05e403d87eb03a60b1c25a8091193a066424984a705b22dec56f8b6907cf0dc401582fd057206f434782d285b300dc05a8053010228540bc807b0fd60b6407082c70122156c5ab42d9858e00dc05a805301221eca163c04701aa035c612855b11ed074e67181d316da03845aa41d3816a327478180cf01aa035c4b58b2915fa30c45dc81251d3906060e9818082ff05e401b80b500f6014c0408a150b1a3d4c7818d15046e05fc07342bb87e6083c305826987ea10c423641d383a62422120cc6d178a2c1406e89411661074e01b80b500a6020450a817900f61fac0e48037016a05e403d8221193a090413481e903a6035406b8c2484d307a40f18bfd15d62e6c06e89411631074e0f481d284830fa40f481b103a7078c5a741b187e600dc05a805301022854263817900f61634048808300fe3d4c11d81990c1613bc229846d07e902d601b8179036602d40f08a89142906060f181e917e903fe68381d3030102d60d9803702f22a240d9824101fe0cd405a80db02f200dc6dc8825044206c413483ef0722053c686855b172509a61f78c10836306c4096812b032629a40cc4235828205345d541b1814a1b8400d417f8b060b1c56b4165882a0e9c408414798960dc458040ff83660cd405a80db02f200dc07f8165028e08d44128c2082cb06cc01b8179151236e20a3c0ff036602d406d817f048203040b2803702f208d40d88e79104a02142258c250442036c15d8147014a09a420c83e918c109a622f8269022d051e060814705b20e3c60b42d99a5e027c1f48b928577036c0608ea104420b2c4ac801b012a02940a38d2e81ff06cc01b8179151203fa0e9cc870c16179207fc17f016a036c6dc8241018206cc0bc81b10896022404282211cf20cd40b2803703a60aec2368453080e10640a3855b01fe2e5c1f48b8e81ff027c37c861d1a6a348407f82d517e2095c61742d5873a32ea15dc4510ab630720e9c0db01823a8429482cb003602943fe845107cd06ce05a80db048203040b2817909a236e473c853082ff037405ac241018205940bc85191b7206c473c8081016a23cc0708530816b09040d983e9080614646dc8179044239e41208165016a05fc2ac8c4882ff0cd46228c2d16462fbc1c98097177902d620186950a3236e401b82210482030405a86f902f239e40c2819301ce05fc2998eb70c4902d6201869502f214646dc8037033239e412080c102ca061415d86b903a614c40bf8ee70afa257c05a80ef0cbd0aee20181790a32209401b81b103321774044861d0d22124c17d855b164e00bc16a82d9056e0aec1b1835b189d100e0d981790a3220946dc8037036206642ee84930112088473c824102ca0bec201833507d2316c5968c3517ea312c04b802f029a) (q (ReplayFast.packedGroup 6 0x3be2245c5b10b06122c64141b381521dac0d9855285e70a0c4be41b385e615cc0d98e0507bd15ce17981b30df2136c1ff85730cc631dc3cf852d1ca6332421989f50efd15ce1038481043638a405b818510b6353478785728e0b16dc2dc81d88dfb0ffc37146f983660bcc2a98e05095d1b8e2e884728b3f17443104423884610bc21487908847167c3a144218c023bb2085c10b084610842c082628847042c211468f8d1e1d22370ce5d0f310a3e2c8828e8d2f3994551830f18211a562178429101d15ce2df8ad10e2e04ea2a8c4270fb5142e16f8f3287bf1e64215878e87a3253466b819307c605f2122c0af0489010601e8041027509760dc825d181e142a0cbc5d1191d051e1ef841c815306cc2a88553032e12a417980a909b60ffc0a3833a832f0bcc2a98a5305ba15440228e1909b6120405481971d2e15cc1ff858d01d201147268cd30b5216bc1e846919c661d622b5c5ab147515462a984db0b1a02a417983f587fe0fd2257c78f093f10bc38443f59a9a16dc69d83d191aa11ba179c4eb0f0d02a605481b28457148c2b941b389c21e72054c5530152136c063c58d1a1d02a62a980c701520b9416e8e191c0a12042c685870356182c23f40a98aa602a40a3c4db090212bc2c680e88153136c0548339018d03ae0d984ae818f164420283f505e6154c26d84811e1e064429184ab1d2e16342c380c705be343c01b86a911d6051c11580ea818f164420283f50aa6136c24082f30a4612ac78781911d2e16342c384d700360bac70c80370c16031c354824b100a174c2b5874685e7065c2a9852109d6127a14ec4810b1a135c0d68b0c832f154c26d8d4d090212ac022858d032e064a054c553090216342c3859109b61a5417985231d2e12ac66a829d1c0a15cc5628325079e1b4c68785510152393214ec4db09023c3c0c8852309563a5c34a858715b60f241e882df003602042c689bd0ba61ddc14e8e7b0916101472642f389b6154c34a82f31c0a1a4428d83cf13861b4a34ac3a50da51a4617984810b1a136c6a684ab05ca3b7468742f389b60f242908d4d09023ccc02283750326211417989c30e09065e0cb84d6848f02ec72640e9806e343a063c0c7048e00dc354848b01d11a3e21788708cbf039c07580351c1d196601f813a836706cc19c46538cb2090a1fbc3f70f310a4e1498295011518760ec8b8703b9167e21387448aff0574045455389ca1e6a298cc8108e5141612582c6899f06ac40c443988720fdc2f8428f816a0a3a15dc4330a090aae1f982aa851f0a3c3c486d10fa50aae2cf82ba851f18742ca86e918ee1bc42f686eb19f61b040e48789055615fc13582a304a614c414784cf0a4a1aec42f44cf8d1e21642178740851f147c2a984cf0cbe0a3c39f861b085a218a267c51f0b5a133c2e88ab10ca60a3a347c52d1cea28cc284897d0abe0e440b982891105197e4de851f04d625542a3854911560a441a888d915b1194e13589550a5238ba2a9c6eb0d823d044c8428f84d615b42b48261187a3ad414785528c3b0aac2bf87890c3a127c11b8625830a391230ec26b0ba23b5c3c5826b0a3e186c440856d0ad2098461e82908a63094c2988c7d194a157c0f386528b3f09dc28a457f900e3c6442085718b2a1ba43368c7704fe33246ea8d6312b60e7c0a28d691a060852298c5290a6614b440489551015146613a806b026d14562e8819e8557218441382ab100e1cec78c82831b46048c6e7440b8ba20ad2155c827023221744038f19050616546d18e451c92373c51a8d5f0dd6052c2058187013214ec296867705550aee15d8d5e89a31fb426887fa89ab008c6bd44d18fda0a0c40e44cf899e10bc2168856899f1cf421587388947045c77c445f9c52061411b44598bbe3ad2229c3510db91146774847083a709b40e9444b9c86075a20ac51d06a606a428a8489112d100e4b4857d03510f9e1d584508727147457043678a3e1702179c1ab09a90b6615c86e2858f174413982b4857710cc4fa42b384de354214dc5f3009509a604f8265880e03ea126c6c1155109061b382f2847704d45068132846f09d4035852503bd08d613a85231c19084e23b886c83fb17642be896883a7099c132857f041e057437e8eb48363167c2b884ae832f121c0bc84ac8303247c1598d94800f0474003417f816a28820a6caf5024a2e9207fc1bf1cf502d605a84e51b6d02d6435878c80f70bbc17585211a9900de05a803700a603fc0408a15099605e403d8c9d0326066425184a9029a26242dc81dc829b02d43c3817f006e05e47a980b500f6014c0408a1501fe133c0418ce10996128c2c68147032607240a68221193a036c11580e1139a160c47580b3133222440c084eb0e1906065be8bc7160e2504599417f82f202d464e803700a602440408a1501fe064c26584a31ea601ec2c684cf010633840a3817f030207241108ba116ae2504578418183022e941838b9e830300dc0c981c9044232740c0830716b2250457a418196aa2504577417f816a00dc0298081142a03fc265814d032e05fc06e8181164105fe01b80b500a6020450a80ff099605340bf8c22832f00dc0298091163e037460d4181860e2c720bfc3071825053605a803700a6020c07f8ce10102285426784cb02f201ec2c68c9d1ea60fcc0c98199094612a40a3814d0c16) (ReplayFast.packedGroup 6 0x39b40c3834288070d4c201844a8dc73adc61e89bd0521153637084af0b5214742a68ab10ad217441388c890dc6217239ec6d10f891b8e2ec89690a5234022b9ca350a5227922a6c5950dd612bc33b8cc50ae6153439f8a370da2048c6d487c48ae7147430d85690fb615ca2a6c4930da21c3c2a68d688d7f25542a488468cb3013c0f288e085ef31dc33682f68c571bac3798cc50cee1a2c38e45a5891220122c7c27d0c55162e6b482070efa25b46ea8cb50a72053c68145738da21c4a215c48d085515ae2d785ab089211cc2d483c1110e015c1df8d84882b0c042d240e9865e03a2201c4150805154e1c78c0286ab020c1aa421184222b122a8c13f0b1511fe10382090ec907060e0847f036507061ef85d1038209c423f85479dae1e7a23fc1c10a3e09c40ec43f589fa28821f8ced7111107060a385530381091e272875c8383051c3cd86d10eb1068e3c48e490d91051e4318146830709d42b54147830607040a383f10b1a068c1fb41c1828e07042b941478306051c1f8858d07be068e27883f4828f060c0d183f1038212bc2408877028e12c42db81a711620f7c2cc86f10bda11fc123884c8a7b270c7254147834607041f884af10ee051a288c5510fad051e0d388b107be069c0a3847f9bca1be442b41478b321bc42f6884d028e16e4123c7d90a5a10cc2af83af08e1051e2c78ab70a7a051c21987d90f09069e42182010aa21d5a0d1c1830382146c56685730b22060c28d8acd034621dc2cc86f10bda069a0d1c1a3110a34ea0d3c1830a36068c566858f156e12bc43b8f130a52151c2a4880f00722acc29e8e0b0e79051e7438146830712bc0e081a704ea16440c185d308fd069e0e089c50307060c0d383f30a2212bc1f888770b2a1bc437485ed18ee1afc219846d08de0ebc2db8247096215f42428e1d083a21f42af85c31309091e23682e50cb20ca4123895e8d7f19bc652465988da11bc1938eda834f12bc37188770382060c3a18183095e0fc443b81a68a23144429185911c2212bc2c8851104ea148c29e84fb1d4514460e08877030615cc28887428a7b02f432c451190ee07040c18573095e0fc40d3c20f04de22c42cc86e918ee21f429e8740830712bc24181a31a76146c43b81a70b2a1ba463b818310be0c9c42289110b7210cc6528d190a5221f42888419026a02dc6e7877483070fcc2c884af034634ec0e083f1020215cc19782dd05ca091c0c1801a8ae71b24282c2010d7d060e24181a30a36083c0c141a7838221dc2cc86e918ee22042c884af0906068c69d851b07e2083c3c6832b065e0b7417282470036060e0d3818288ff15ac23f41c187e212bc282888b10ee0fdc0e0442b842223020e0c1c104ee37ac21544a38ae6128a205c24b0815222e44583de834f069c404488b8a3616a42c38197095d21161958844910b120c28d84fb0bba151c66085168f7f3b5c3df43f187be0fc4431c4af0dc7148c6f743f190c612bc43b86e30f2222141f885950dd621fe33b887e8dc716ac25785870a36065c34843f180c209cc0848f0b0bce25cc16383f10dc522161398587032e20442bb8e830962015c4b28cdb143d216e278885a90bf1e3469d471f8e3e1c4a3edc3530a2d1c7e100871e830734ec0c1885e8e8716643748c770dd633ec3ed874291031dfc3ce8f5b130921fe3b587590eea088c3cf48118ba2204243bc4db1a7606ca393c42f0e4d1f8629087e08787257c305433d87860cf2438ce1510db356c0e1486785be12ca431c78f10c3109c3cb46758cea068a42fca7909f52176384885988521e5a42bc2010ea1213e1e08c928fc31f84258481d903a21823f0c2c31b1916c62ef85b100351d0e3a1884c8fb708043e284470fc10ede2af83af076d1c4e38984290fb50a36077828c909710cc29481fc908f098414f815584c205546584845864e11ca420ce4f1be12096412880690172a6c4058b9c85b70b6c28e835110cd19be296866e904f123c2d848258bbe152a40ec88b059e21da35bc5a90d6d20462d585c090170c0c5cf47fb8996144a2d8c351119109662d585b10b52015c12c87fa8fd70d4447d4641827e05043148cf70c810c861d183cc86172ab4190830b0fd512ee4058a9c8973204425c84bb182d20465ec84b717c9203e0d18e8711f5202e5ec830917b9202603c8512900f177c28947fd93c20ac23fdc38906b919760f282030cba17a46bc8eaa8fdb07ec6c847eb86422ad23eec69d0cb60bf433f46978d2e1f723efc3ef182d1f765538c1f061230523e9c0891add1d5e10087568d6b1ad42ca47318e2610bc3eb471f8e6210a442343b78d8233ec55483b708791c7666e8ac310710aee29682bb1ca51a5634a871d084e1c7a35dc5250d751ece6da87f08f231dac3c881b30ae11e9e0938a748f231e4442642bb8576157a3c8c77f03661f723c6c59109f51e2e64e81de8f130fe442e474984021f7a259c5211a9612ca1a7c52105be0d3a3a2c33109f910ae43a842b11091d0e3e6884b08fa207a3a0c875084e21fa39fc6d10f75142e1388c94889709b422543d9890a142a11cc2391581028605083d88e7b04bc745473b8b9a3d1207cc14901f11836011860c8ccb051446d431f863e199239cc1f31b9907b61c788a282ef07b40bb431d8a3e0c72386c01300d2010c70b46f984fa37aa2b9ce9b014a))) (q (q (ReplayFast.packedGroup 6 0x18a41658085056205742388746859715dc2bc8d390595021625380850b561d1a042c07f010a16b41b1845508e611c44798e990cfe189c3ee869d0c8a0e3c7d1872c8c5316cc53442678202099a0e9c1d31b850ede2c383b689bf30a43ef8b5a8593381416444d1899607e450a444989fa05fa12cc4191db1084e527805a83e7084c26f41af90a208a20a4c95f1e65022620384488083065478089be803301040c94007802609640dd84d1002609642d485ad002e006404487ed0e6e189c02b864f199e3a1c31487dd1de218b400386448113004c12c80890c9a01340f984d102921a041cc864f0c9219140ba850319ae19040e485da829301342bb856f0026005c00c8e870cfe13643ee865b0ab20bfc30f86e50d510226268801304b216ac2d48017003227840d7864f10a6189c02b8085011207e47438ccf06ba013433f87dd0cb618a41b1839d1de205246a9862c89a3004c12c85b30b5e16b400c867913c2189c3fe84d08cf316cc2d785a90b5a19e43f686270562134233cc5770ade16a402684d910d109662d68c9d00a6020c0488cd904b119462c88867028d0a86294845284cf120c6f4858704da100c75a81d70fd6398c72d8f2f04ce1b8c7a186bf18ea0a82228c58908a118ae11289630b9118960c281c0899302a4368407b8b1a12041ec8f3305ce135c76e807a86130c2426445d98e921e022d8c68b0cd619e438e42178322085a2d2c26d116916860c8818f003516660f28d6c85a706f426e82d2833f173c0cf459381d2294a2bec1350f210ef61a983bd0afa23222c5c5211bd915ce2e8896083ab00f45068f0903aa11a2276c30f09d915361c683651b89149e651835889232bbc54b830315d9117e58e8a9906062c6a22bcbd907362f82229c0a918f9114627785a0889709dc02b41eb82ea07ac2ed43f788660f4a122c2450b050f5e3ea875e85b710c416d43b78b52146c0cb43859ca2115c68c43678906202212ec5930dd633ec33b87d90a5a10cc12e435189121fea16fc2df05ce386218dce730f31095637782551bf50b8e0c4876080cf0b8c0338a928347209c139806703462a4a177c20f1d6d0b6e68d8ace854316a42d2429f82ae0c52147c5a906cd098e29683b6846f177c2ec41a385de1b7473b40c3814229fc06181a30782124c11b83f9051d068e06181350f2208dc249826305b6068a131c0a1026a1e44061823707e611b423985b907ce124c0ca826309ca0fcc23684330b2a1ba463b82a084c704147318e5b04c6006c14f81f70db50a8609a86610b9108de09a879101420c6c13a80c3054208dc2c8849307ce09440cc8351166e0f044888529086617c2150c0a1063601ac13a80c3026a1e4428e85a90b22124c1ff83d70542112c2728a2108d50d462c8849309fa1394611431b826a0fdc061859109260c6c1e084fd09ca35d218dc3f7018604d43c8851d0b22124c228835105b60e1414784fd193a0c6a228c0a1026a1e4406183f708e611b42dc83e70b22124c12884e5184613e424484510532198460243f78186028409a845506c604642c8849307fe13f427283f708ca09440ca8ba5184e2f3c0a281670c6a18cc2f48d651bfa35845538c9d15e90fde05081350f22030c1ff8493051e164427e84e504a2114c13783f688a7112c64e869688a3398c6e889e4889714741c2838908a604ea1fbc1350532198460340c389ca030a155cddf1dd5030e05080c308961652150c06b03920d8c27e82a105f6244c5798a311549030e1fb80c30555112e3758cc508be1daa061c13501421e4408586610185042e13783bd0afa042a1ebc0df133104d62728134820b04146ff41358142114453f813485430cac1988d30826b0a8409a870f0142018443f413585421144050827307ae12441f385b1017604d408382aa87cf02f473b43d7854211440d482aa877b0d4c293410b86a617646e4810b07cd0aae3688e3c854302842288a7f01420aac05085d104e60a8c2cc86eb198a19dc31f82a107ae112c11382830f7d0a8605084510b220a841de84d5886637dc28a43bd9d6625741de82910a290a862e882730d6e124c0ca845502320ad415089f50b3e038406c84fd12ae266c46784d5137d0a862e8851d196e0a8428a444b88961f2a150c15d054207ec4f244518c4a0702179c0191be9089e41c88651b4d070e0ab8450831706540e040c38fce212c37d40a189ca028406182f30b2a1b44379868b0f2235a46aa81851d62062c0938a750f99062e36885950dd219b463b858b0e21030e17980a10da21e443dd8f411c8902861798791095e15340e4862b1aaa1654379868b01861e9c2ca86eb0dd219b46b481870316207c33b820709fe0a0c2b9820d042a089c23a81c30dbe028432840c385e61654374866d18ee12bc3c880c30b1616543748c770e461aec39a462b8a9a0724315870f8dd61652315c5950e1e1bcc34587190c561fc238cc677198a1c3c179879109fe030c38c82a71abe31f42068db503fe051429c81870bb51c3e17987fe8a9b0bcc3c884af0b2a1bac37486f3198a19dc63b866d0d161b44747854d0e1e162e6b1858a8e1f1f0c3e886bb891215ca2a6c70f0f721c743db42f389ca16542a682f304e21bc435d84ae8a9b15343cf42f38a9a0a8c2ca86e918ee1b443f1844b05e61eea225c5950dd61b04519847919f6) (ReplayFast.packedGroup 6 0xe3c23187e900ee1e9431881ff02d10e0e02e8bdd17320234574811517be07b43578d651afe2c5c1b0c3e906a7033c5a442ed8bca2e2a104cb99011a2ba402e8bdd06e207b4358869307d23b145a480cf162d04560028bd905da2ba41a9820917ae01745ee8371022908261a9832d04122f6208acb9900ba2f741c78223167211541dc86af1aca04521a9c2ed15d22f6454e835300ba2f741c782231dd6007c2fa85fd1aca1a0c02d842d07710d4e1b182ed15d201745ee837117ae00141b48bdb151e059404089c7139215742ad8be317ca31e4262850d00f10c6e5c58ef717b50bb6111808d153a013c2f98699000a02340df8bd717322a7402e8bdd17b20e3c2ad855d17ca2f8c1958fa317aa225c25a8a4312e22f6a0dfcb99011a2a7402e8bdd17b20e3c1118025124e012c25a85e90ab62f9444b8bd502863e845e94005837e0012165cbdd051b15745f141bf97c201745ee845d173100165f0800515d22e6402e8bdd0722088c041814504ae19946a38d130d5a0a346ac83b9153a0d8c1b4837117b62f5c01c855d17c60cbc0df428d844617a4775400597b200145f0425d8ab62f92002cb99028a01745ee8391000a06e62f481b8800b2e640a2805d17ba0e445e98ad3000a34fc12e4005811a2a74111800484bb01745ee855b17ca023454e86cd096a3e3a12bc1e317a5088e02e8bdd044609565ef8237860a2f62111c2fb00ba2f7425d8bd905fa2f5c104c05d17ba0e3c5cc808d15d2068c6b28b9917a6078c0f5cd130282074e06b8b48837f0b041ad82ed17a613fc25389b71795068e01c811506c60da44b78bda822b35fc06e8b1681ff07fc0b5405d811e02445748a9d1b0203fc5f28091153a2e640478ae90bea17a46b281150346017422b81b995a62f4a02eca9d033e2f7c00f846517b20c3c5f1864706c601720d1c16117be067e1868bd8822b17d46b28091153a2e640478ae9022a2c5c0928188822b04545ef85f51aca024454e808f15d22e6403f819f17b20f945f08189014b046408e8b8b014a366a0cfcbdb17b204545ef85f30d3203fc5f28b99072a3bb47d183e5096a2f5444b8be0822b023c5748b9901fe2f940b0819f022a2c5a0cfc5f90c6e17d46b28125106635fa0b0c14502862f8454a8bd4822b2f642fc863701fe2f945cc808f15d204541ca845717b6119454a844f17aa2e2c15288dc822b17cc7d18bd5152a2f841f780d3169103fe0488a9d011e2ba400f80ff14da012c5ec839d022a2f840f48b990be60584353813f171504565cc8145011e2ba4048839f03d204520b0c5f51aca17cc07f8bd703d2024454e808f15d2007c5cc81610d4e05045a4805d06da2f6c7638119031324dc5e9405d80ba05f60e68bd282c30e745ec40ff83d2024454e808f15d2007c5cc89c713922f641ce80ff17be0c3402585f30bea17ec7d186a71aca33945ea8145027e05045f08b8b169205f45e5843703a205820bec0ab012201fc5718239047e27340be84171c4d03fe5ec839d03d202440478ae901fe045654e801f1a4d03fe5cc814517c2119459c4087925624a42e0406788f201ac54683af04a9018e66b894d07c5002e0438e3307be018c08a800b0152021c368879a80c7045400580a900ce1b8418d84810a42161c2c68087039203cc3ba8cc7030a12c417382df00c310ac305400b8636019c00585b700c20d4c4534061822a04d407f806100c6204a030c1150366019c370831b010e072407985911c0a01840c487f107f609720c4c6e10636021c0e480f3022a1654375867704461dd2030c0ff022a06cc0308a35102d03fe296879e8017045409a80670dc20c6c2d5827312c2204c0318529001614b44444067822a068c0c480a906361b8404381c901e6067c07f80670bbe06a20d1c6e10636021c0e480f3022a068c3ba8eb90f39068e3b586e10636021c0e480f3022a02a4311819f810e1dd43ce85950dd61bc43748cfb0bda31dc23e83850f55062608a81351026018c37081890635018e370831b010e0724079882f0506171c03186ff111219dc11141898a5219bc07f8067046d045608a87a10dc20c6c2d5858704e6173c30783de822b1e6c370831b04e616ac08a897f0f41019e03381a2822b1e841ef808703120c6c0e486e101e614743ba82090f3e06e408a8277105504560cf86e080c31b8404381c900c220c2085c10903a5021e043875881ff041c1f08ede81e7042c030408787be29fc370408584ea076a031c2830b8e1bfc33b828d1b51015e0c28876809b15dc291804d09560b8402b837f193a1a742ae861e80af16cc0ee404d8b6614bc2d9852303ba018c53f80850b6615ec2b785a90a46072402b80ff056201340f58c9d006e194c70284f5022a1e4438a404d8b6629fc291808500c6072402b80ff0562129c1c18087009a03cc08ac57b0ade16a42d68c9d0ca6381427a87910a961fe433e40f3822a193c313869d0cfe193412b838f143101362eb80370099021e043803701e503fe253838301fe06fc04380f083d7190432240ff83f61022043c5a90aee15bc29484d90cdd015e69c86b900ae045432786450d02369409f804d037e140c1cc81eb0c99021629184a70b5616a41b18087027a021400b8e7b06c205741c186b91b4a196c32786ab0d02013407f8e2502be37cc7104085894e29fc2d985ab0b42)) (q (ReplayFast.packedGroup 6 0x2f7c0218bd70056033c54e83e517c23b1c0d740a3805612ba01dc0a717be010c5eb838f0076034a021c0a700562f640218bdf017e028c06540d386c22a72065c3e91691029e00580dd153a11545ec809f01a62f7425d838f014e0d8c1dc80f50d61029e01d8bd70056002c22a800312963aa457482c11dd62f6c2fe83690195027e1ff800a807700ac0058455014e0c4c1d88dc48057002c22a811900562ba40958b99171604fc04f8bd700762f740b386350bd20c4c54e813101ba2f7a098c00b00562ba404f8bd700762f745cc812b171604fc22a811902ce18d42f4831302d22a7201dc09f17ae00ac5748b9902562e2c09f800b0232115401d8a9d004a059c31a81158bd229b4025403b81ba2f7c0158ae90262002c4e389c917b200ec1c0846907ca2f8201dc09f17ae03745ef802b15d22e640958b8b027e00ec08c800b000601c40e484550006271c4e481670c6a18f41f28be103aa0e8c5e583cd00620cd45e98be302e61fba04fc02b15d22e640958b8b027e04640058115013e04b666a8a9c813f11540b386350c6e17a404f837f138e27240ea8bd308ae3c3208ac02b15d22e640958b8b027e0464005845502ce18d42f481a3153a12ec027402b8016046422a802b17ae068c54e8b99025a2f7425d8eeb022a17e45f086371d9104b609b8b8b025a2e640d18a9d00562f5c005811908aa000c4e389c903fe2f7c192846508d62f841be814505d2059c5ec8493094a146c31a83cd17c606cc35e83a5097213b20ffc11917b20c340c4ceeb0bea35940c441379732068c54e801f00aa002c08c8455000603bc47181370c6a18cc2dc85e91aca3bac02d82fb06c612ec069832108dd034e005846517c2034c0dfc0ad1691068e06e8bdf02d30d845ec402b801600ac5ef816916920374166811908aa2a745cc863b0c6a17a45368eea82d300ac0698bde805705a45a4802b034606be5c5800b08aa0c5c77585f90c6e238c5cc402b82d22d2405181190006054c0968b9917b20bfc015837106da2f745ed8673019e2a7430a8be10832045c720889e805700ac46681a3819e2a720b4c3e917b1047e0518f4c823b0e8c0128bd9000605047798e03124e17cc25c80770d4e2a540f08bd5011609ec0ab89ef1715045600f8eeb0bea17e46b2863700b627e447183630635043e39286b081eb1c9454e40a780060d8c1b884e315d10296434854b17c9027e6fe8bca8107074407a407f8a6e2f9202ec55717c900161b8864280070014574808d153a000c5f08b9900ba2f741118bd3028a0e4467f400580062f845cc814500ba2f7422e83910446020c1dc86b30c6e059c04f8b171732001403f8119023a0bb2041c05d17ba0dc40418bd6813f01745ee800317c22e6422e83910446009c09280a717ae020c645805a8107001402e8bdd01060d8c1b48cc117b5001600180050b02107c00280a50232097c5ea800317c2054402e8bdd1732117404f8fac814b2e6400280a517aa08e45a480031d7d02b61f78bd8814f0dc46458822814b000c5f0814500ba2f7422e8167013f000c5f0814500ba2f741c8863103e21a9a001c00504462e640dc800317ae043c54e8eaf004a17cc2fc80770c6e04545c580a5013e3b02052c0a515d22e6408a8b8b02362c5c00280a7015a3d3208ac00317ae088c02e810f153a3abc2f9868d015a00145ee807f016204446ec8168814b000c5eb822300ba043c54e8eaf0be61a340568b99000a2f7403f811d014a2e2c5ed80b10222101c6d8410f815a2e64002808d15d2043c08e812517162c5c0588035017d043e0018bd700ba2f740468ae9015a00145cc81b9104617fc03b810f0472097c2188b4904d22e2a087c0ad0446014408a409f82ce11541528caf17aa101c11c80fb013e2d22056c11900062f5c02e8bdd015a2a7446881bf15d102b608c800317ae00145cc81b900ba2f740468ae91046181431b855b17ca06bc040c83517a9000e0028b99037201745ee80ad153a023401c8ae900062f7c5ec838f021e020406e8b17004e05f402c85ff1f461a9c5ea81e904522f92040cb99015a2a7401c808d15d2000c5ef810f065a0014111805d17ba01fc04081150472097c5a48b8b052e068a08acb9917aa047c397410f823204740928b8b1bb62c5a001c0ad153a02345748005173206e4111805d17ba01fc2318115023204740528b8b17b605f4087838d0a56094c001888317a504560568a9d011a2ba40028b99037201745ee88030c721a0c0ff811505822f645ed836903d907fe02e8bdd173200140dc8463015a2a740468ae902fa241a0dcc14302822f5411c8b48822b023457480050aea16044e389c90052009c5e58b17014e330a052c125014902b65cc80ad1692050402e8bdd17b20e3c0dc8114815b2e64002822300ba2f7411c8bd5015a2c5c010804b17b217cc1c78fa2815b0014056823917aa2e640698bdf03fe04647a541ff8286017441e8bdc82d3101c6d88bda822b088c027400580ba2f7412e8169153a088c027805d17ba04545ef8b9908c600144e389c90bf218dc2ae8be303fe0abc5ea41ff810601fc21881f50f9e11cc26285b90ba21ccc20b8dbe814b029458b416997b202345748b99022a2f7c002805d17ba08245eb838306c60da45ed82c11dea09642038b8b023a04fc0b489d901f62c5c04f835282d3) (ReplayFast.packedGroup 6 0x2f741d183cb06c602241a340179c26005a013c039004e00ac58b803917ae00bc17d801517b62f6415f839508aa11945ee836500760ee454e86b1066e34fc34982d317c500e617d801517b62f6415f839500562c5c001832d06562a745f18021009617cc34c82f9097222b47d18bd4804f0bec00a8bdb17b20e540158b1700062f5c01383a306660cc454e8be3124e380c25c85f302c21a9c0f0808b02ae056c5c58b4902360472013cbd7002a2f6c5ee82cb066e2a7418985f30d1a005e0448db0802b009c5748b9900562c5c0928005002e2f5c0178015014a0d8c0698a9d14da2332013cbd91732009c1bb8bdd00562c5c02a8b8b027e046c02d80430072000c0f0808b02ba079c5ea405b871e11843f9405580720a7c021c02706ee2f7400b8bd705fa0e3c5cc836317c211741dc810f01462a7201cc02706ee2f745cc802b162e0e9c1a68be10072051422e81670232046c5c583ef1c022d22013cb99002e2f5c0138bdd00860e2c1d383a917b22f8401c8be5028a11740b38119123e2a74299892680872f6402a80150056271c0218a9d123e3a9413a805b08ce143c14784191325016e0218a9d1d4a247c02a802b089e143a021c02717ba2e64230802717ba005c5eb83130bf218dc1c78055173200ac58b80030086022c0f0805b062a2e2a02dc13f02361fca02acb99004e2f740158b1717c2051422e8dab00732f6400b8bd70c6a17a418980cb1539009e5cc80a50029005e0158b17002e2ba401380390009009e07d8014802f0b041bc803f05e2005c00a897106560c945ee8be30752017200bc01512e20cac0018379143e3a5c049803f00de33b40838054802b01c400a802715d20de45eb837717ba0d8c5ef802b162e2f6476286930d6207b45cc401580562c5c00b8bd7074e00545c5802715d22f7c02d801300660d6454e8407062e2af45cc405b802e2f5c0138ae9000601bc08c8b9900562c5c5ef8015171602644f58619027e184c5ee808102b6029a02ac02b0a1d005e00a802715d200ac0018a1f0a1e252a00ac02715d2000c02d8be10832055c02a81191bb2044c00a800f002e02c4037806d12663adc1bd826d115a375c30e405580aa2f745ef802715d2016c5f083a7083233b45eb802b162e00bc05c8b491732118c72c40b980b62f840138ae91d8e39ac0138ae900b62f847638b99025e10644ea80ab074e33b45eb800300aa2f745ef803301720d8c1bd80cf1266398c4568806819f0c440158b17005e0adc1688bd90d261ac40f640b9804e2ba4019805b17c2106405583a702ae3a941ae8a4708b101564e489c70006009c574805500e3016c5f0405586ee10640ab8259097e3b0c009848f025e01c428f8eb508d23672013c02b162e01540138b99024a016c5f080b91716033c5a48e5908aa113a067c41901ea3b1a05ccb9900b62f840158b17024a00145ef8099027e029c0ad80810c3227ac0678bd70c6611346908264810318d4040405b80122f7a01cc125173100261f28bd8800b001454e817d0e510016002800917ba000c367828c80132f2c0e88bdd00562c5c01380590c0634fc05c8be3000a047c01c805b0012000c02982fb065a2e645ef8bd908c6241c1c782f90286051425c8bd5115a2f8205cc11f000a000c482405b97ba016c5ef82370172062454e40b997ba02e400282c102420d8c01c80f905d504860158b17004e20fa07cc32f051902e65ee802b162e009c5ed8369107d016e02d8a9d17ba00ac58b802700aa2f6430b830880b700145ee802b162e00e41968b9901ae2d245ec838f01722f6c160805b0282367c44e405b97ba115422e8be1074e113c5c583b500562c5c013800300b6355c07c81e10afe2f5205cc14106d2118444e400597ba00ac58b802717ae23444118a9d0c061864002831117be048405c400597ba2f5c0158005162d04860158b17012e074a002c8230c0618644f580090009047e54e8445179503ee1ba80a5173103d67b289d481a70d8c1ba837701ea2f5c57486050c6e03ec0698b8a81f700ac58b809911c610942a840d381a6055c20c8d4881a72f64065c0a317c102961d08003014a2a7419983cc814b02945ec802b162e000c06585f90c6e034c08c812515d23b0c55c841917c20fbc5a48153123a26bc339826d1c81034e1d08003079e11542328167028a2f82065c02b162e00841d0800300960bec1e640a597b200ac58b8b8b0132046c09f80a5153a008406986350c6617a4690804b01f6032c53640d397b2029454e802b162e2e2c09f811b0742000c0b3845507960bec2128abc814b2e2c1d0802b00060ccc6f383cb17c202945748033047601ba067c02b162e046c04c8bdf019e27ac54e80d317ad03d60158b1706c60ddc073cd7f15d1020609f80030ce602045f28bd9027e0b52040c1fb0101034e16080390652360a067c02b162e04fc4018bdd0c222f5c2268bd9080e0c3455e40cb880e1132053c02b07e6039a052c02b162e009c1cd8455029604845cc88e3120e1fcc3198d210bee06dc5e940a387ca0fbc0e98bde808700ac58b815b02ae2d245cc8b8b023618ea01dc31307621532015cbd9005600ec5748043023e2d22021c0a707d22f7a01dc0a717be032c051800b00762f741e0804300aa029c5ef8bd705fe033c0698a9d17b60e1c1ca851d124e12d405240d3814e)))) (q (q (q (ReplayFast.packedGroup 6 0x29c65885b90016398416d8470803b124c0d58f270b1a083c2d6894d1bc600dc024819308be007401e84910252054c2488beb08be094c110880b01c624ec11e85ff180219ec1454153899629bc1298221073a0c0c0a98be9047a07345a98941101504a654f8aa105720dcc094860905ad054e1108bff125e202a0a6c5431d0904ce22885b71dc1045e7028e7e82230ff400540dd83a207344d1400f982a003c0488c1f01ba308c182878681bb003c0488c1f071e2e9464e8af501ae03745ac8b2102820fbc6138a5d02a6250449d82a3054a08842ff8c070d4e37440f48c2a801f003c613815f1829003e60a8c9d1e7e014c0078035029a04446068a2102b2307c0b08c231bce119474881331cee1b640ab85bf022e10641c3416185fe1e1a0a6c14d1641044660a80531e7e303400e800f193a2bd415c8161171a055c0888dd9080e30641ca836d04260d1a0b0cc9d15ea014c01a8b21174a026424f8d3c82bf0f9461180d707de2d620accf3f181a0bf43c34153993a037457a8a011b262c8209fc58b028d04de2e88ef90386128a098c06b1d3504be24481a8825b0fac664412b8ae6002a090c37712e5047e249811d8b22002208dcc730d963aea08ac1bb19a2014a089c5130e36145a087c915122e1702058c24f0b9e02c4005410d87e6002c0d985950dd231dc37885ed05761e7a083c7bd026a1f02082c275051d03fe33386ed1c52015c2ca40fb8506171a019c3bd006503e62c98acc81eb09bc08240f389ca157a039c08f00e503b624684ce81cf161c3f040d38b7e122a067c5870785032e06d82b4818b122441240b98b9a02c62d384010b462eb42378841066a208432f800f1aed02b612782c6815716a42d5800706bd01362d7804c814f09bc61d40a580461d6c2cc409b8b2a1bc42f6853318fa3824728842d0135028e0548594813b168c005409b82a20e440f38c9a81270a64136884681130b74529403980723ac2040c8cf00ff297c1818a4880fb0ebc1fb40778a8604d2038cccd03b101be2408d4d07a2019e74684ac80bb1214258405b852638e202ac5c10ada0982021c52d0a4a019a01dc5910cea051a01cc48303ae063c0c8810d06ae006a019c5210b56161c53f80f3032e22c43c8402f8d6a130a015c9b70046363a013c27d08a5002600b85d90012391474240179cce38da00ac4550015002674284e50bb10016402860680072e64002800317ba117400a8bdb072e05140158b170012049c3f9400980662d24004800317ba2f6401384bb060a005a013c5e900562c5c0138dc115390026001800517ba11740a2863501fd000e00480331692035c12b802b162e000c5eb802f002a2f6c0028397028a2a7408a8d46806702b4002400980122f7a013c0a30009005e06b8bde800700140df8017002a2f6c0028397028a33540198b8b02a6009c00184350fe500260048004804f2f6466a8033171600e400a8bdb004e0bec00b8005072e05143f98d1308aa384c4fd8363079100e60a980038006078404583a503d22f92019ca9d00562c5c00a8bdb000a104c5a04027802e009c5ef8033171600e40a9803b01ae2a7201dc01517b600141cb814500562c5c0018021009617cc2fc86990d1a056431b81e102ce022c1d28be517b20afc77684350a820d2a01cc1bf000900ce0138bdf000a00545ed802b162e104c55e8a9d01ae06fa013c017000a05140158b1708b604b401088370095005e0158b17023204944c68ae8800b00545ed8005072a2f62002c005002e009c12a8bdc804f00145ef8017033e2a740138cd517ad009e0028bdf002e0bfc5ec4017802e2f540a1802b162e009c54e802103ce339a013c01717aa07c400b8bd5028600145ef802b162e000c6a386a70d2618c40138ae9006600e408c806f06c60a940b5846300a62f741948bd91d8a2f5a01cc1430759009e0a1802b162e049441a4017800a00ac0768be10006005c4568be4802f009c5f08017074600545ed8bd30a062f5c0018039066a1ae45e589b70cae01f4509815e807315645f14027802e04b40028bdf033e00ac58b802117c2005c5e9804b0bea35940138ae9024a24da013c5f31b0e17a40018bd304ee005438b88ad1d9e07245f28a6503c222f40e289b7027e35ca00bcbdd17c2000c456825c800b2f8401380170076001401c84ba80772f840138003038d00e664e8ae8802f2f84013802b162e000c00b8039153a008402585f51aca00ec1d1846507960d8c1bf80e6807700ac58b8be100722a74010804b0be601dc486801517b62f641ca80431692025c0a080c50d4e00ec0ab815d17162f5414085f680872f8400b800515d200fc5ec801517b60e5415f802b162e00e454e8021009617cc34c82f907e6000c4e389c902b600ec09f81b902862e2c5ea80ab135e22b411f8be5058612f400d816f0baa026c04e856307b500ee00a8bdb072a0afc34c82f900061a9c0f0808b075601fa01cc017004e000c79f400580562c5c0928004802f00545ed8bd9072a0afc0138bd70076005c2fa803905f23abc54e81eb096a078429b897917c900ee5eb801517b62f641ca802b162e11542328bdd06ca00ec1dc8a9d0d5e1acc6b286371afe2ba40c0811901ae18ec5a44039804e00545ed8bd9057e0e5434d8d3f0d62005c22a846517ba0d941dc40179c2600545ed8003002e) (ReplayFast.packedGroup 6 0x12d40ca81c901020bec2de85b50b76008448d8903004a03e412882a305621974038890e81f3088411980f9121d00862c28587012613e425a808106620bec07285871b7a044c0108110822716f42da858504a23ecc15841118442092c119822f01f21dfc4e582a512f5033604080930b0e22ec46783311b7a231c1f4889b07ca232c0ad80cd049608bc4508f590efd02063c38f270101024e0498a0f021b01142c385bd0b76065417982f106fe0772049c5870b0a065445780250126288427e84f905f612d4508810d0006012c2f98d290dee27b2086c4d115aa289207cc1e51f3e012a049c58501f2024c05487a0812716143d08559144a16142c38eff0ada16f40d985490d7e19840498a0a81f316f42da82b481d7062c780407f89fa29ea023c04701d601fa076c025004626aa040c08101d703ac18c88ba81d70c0418788b681d3161c2c280b481cf11cc00540e38b7a16d42dd88cf133623f45108dbb01be049404340d389ae3bfa020c5870b0a0102067c5851dfd031e79887868167111c2d88702815f14b403d408584fa089a01dc005007501ee3808e2c80df0744101406d830a0212007c00f0d2d019e0098cd707b23a8a02dcdb50ef5012643681a4807b048c12d402f999237541cf827f040e1a2c33585ef054e38a465a81451a05007629984dd08ee0884051802f1c1236bc22986f10b321b142f68d79098239441c78a04803713bc2c4873a8033050c0f383ac800b163405186eb198a161c24080490b5a083c2c18019039200140a38185043e02dc0318d11095d00162c680490032150c00285210b5a161c240820f0b06006c258865105ce10ac30581c9041e0f8c0598cb104de1c7a00dc005009200640e4807b003614842d6858709021634107858319ae253425383e300de00cc036860b007a0e1c1a6841b0b1a016c71c822d0a7900660338005003a01ec290858d009216b42c38481041e160c00580190e2602bc253862300da182c01e8389070e0f14063406d8b1a00440d5853d00da0e241c380c78742106c02d40af8b5a161c240858d041e160c1f0852109620b9c21580ce8033163402485ad0b0e1204107858304de00cc5d78c850032039a00ec0670092028c3758cc5028e061410f80b70e623444288401b8b22006c00e40678b1a120405780490b0e083c069860b00ce02a406382ef04ee1bec63e843b0a7d034e0c7842a818f09b42d68587018d019e024820f0b5a001424085870b1a043403386c904da031e61e81d704ce38c42934067800a01242a185048093012424080a30dd6331403385210eea36d40c284b10016031c719804900ce29fc3ac40c7998a20e405b867704e615cc74d83790896089a037c4810b0e16a43118d8c80cf028c3758cc5028e0614030cdb50ee9012605186eb198a01240a381851b6a1c9c414404980c20122026c04d1e7501862908481030a12c416f82e70b0e1c24214858d0856182c3cb404981461bac6628db50b1a120402480af043208142c38061031e182c41640618092120405780a30dd633146da8587105a028c3758cc50b1a086410280608093028c3758cc51b6a08641028049105a148424084b105ce161c2c680608093028c3758cc51b6a001410c856100f6148424086f10bda33ec05484a7009206a441888550a5a0ebc43c85068093028c3758cc51b6a20b2002c0670092120409f80051c0a01bc2d6820f099a092c66b894d07c6031c65881091c3d031e240813f000a3814024806f049609bc70f406f81461bac6628185049614d2024c04900cf028c3758cc5090204fc0c2821f016e086410284f10152163429180f90c3e1334240813f031e02bc70285870456182c059850f084501260248e0509e2002c240851b01461bac662813f030a086410285a9099a16346788db50b0e23ec0378165083627c402d8774809304341518481027e25342788e0500ce028c3758cc5030a0864105820505f6161c2c680a90442002c1ff8c67150a031c62680e900922aec32c8be6818f0dac42440af832237a40a340958e7a20ba044c201030a146c2d4858701121c0400585dd0a5202bc0cb80950b8e083c13789a0815f217424181a9095d02560548cc70ee5022637680a280eb0eac0fa40678da60ea466b835a800b019c24084f100ea3b9425585b708a200140548089006e3a14156823d1bc6038a044c4f1018d01d6278858d02220b7400282e51c3216342c3848109e203b430580a9022d019e002885b05ba161c24085451c3213c409980a91c0a1634076860b1cfd00162788e050902161c2c6800501da019c099885b159a151478782dd14f238640698075039e1f92033c4f1025202241d280670539022624084f1103200dc0338c1501da04a40448338800b04a42948481027e13c40768819182a0014033808901d60ebc4fe408989e212a40448c1907520b22044c4f105f612d4776869f195608442788a23099a29e41108095015e02cc5ac8d051719019e278848101da38142c3858d0a36019c04482110c16044a002c4f10902206409f8037035a30540768a230b0e16341f9833b05ba0b940028a79015e0fa45ac412989e21b4a00ec58d041e090c13b848118fd006e27e8787003a13f40a6814709660b9c26386510b5a083c2c68f270b0606ac00d860b0166091414a814705ce14840d681ab041e)) (q (ReplayFast.packedGroup 6 0x21c00b84db00aa004c78b803f00e600a404082fb0032008c02580710bf218dc08c808f131618347658a2d1d9e296a00cc119011e020417d89ad072a25dc02780190bf226a431b8ecf1d9626ea043c087007e01cc010801700aa022c4d688df003e01c2045c2fb0046012c2fa8d6500e223b421b8119095d01c62c3858500e22512043c03f00e6008400b80550052020417d801309b60d8c1dd837f067a04f404389ad11be0e5400f8ce7128a07a40f384b507ca27044d488971375021e011804b0be617d43468d651ac223b44a28395057e12d425b83490aaa23fa01fc07300aa0bec010803f06c60dd41bf89b101f223c201fc0730042005c02a802901020bec00984db0b0e021c0478f171e3a00fc08c8a5113620bc4011804b056e17cc2fc86990c6e06d453983a5079e022c22a813d02ce263a043c0730042015417d84af0232020c4d888f111de377c21b40838b0e16f41608ca1027501ce00b80290102161c2de8073117e0b0478e8375194204ec257408189b615a42b281f909a6024a039c073002e0154009808709b616d4040808f1e2e1c5c1e7808b0232072422a88a108de0d140ae88b2810301cc02a88bb0042229417d80170b0e161444a84af023210dc3018d3f00e23bb2039c05511760afc1ca8013010e0084452802905f6005c1b1837f112a358430185ff1a7e1a344d98eed0692234c25a84ff03f2153a02ac0e9002d004e00b85870b0a02d401085bd0b760764014808103f20e9429483f3004216f42dd88ab00aa020c047807312ea048404580130bce040c4274055802e16f42b385b50b76027c0548c7b019a09dc02a40cd8b0e161463d8e8f026a041c14187c8813f16143b1408381ba237c0e588e48103005c26d80758b0e15a42b28585008f134c77f402b8126005a014c081002f011c17d80170662233c01089bf14be00a40158a9515221ce44f381f71d9e023c07181d111f900ae1988a5f15160fbc4ab80d91441005e00b8047077e002a00bc0470042161c2c28017150626e407b84f8802f020c02380290042027c01583270062005c17d804b0be61a6469480df05f63c8406789cf05720f9417c89e3073a03344f440178042011c0148083013e00ac193803105f60a6c2de85bb03b207dc19382fb0d32037c00b89f313ee0f9415c89ff05f205741ce8c8100ea281a06fc2fb135a26ac15c83e505f226ec1ce80cd1381005e17d858703c6072c02585fb19ca080c151801680570bec4df833b14be008c02585f30d323bb4538802b1cad027e02380df067612d40148f15078203f473c87cf013d037e25a80de810716142c388cf1e5a020a043c8bb118e0e8c1f288ca8107011c46788bb0042229446380290b0e15a42b28585010622a46ee81fb0d420bec77683e51e2a22fc46583c702ba19ca041c0470042229401485870b7a16142dd8083078222bc11681d901d60942041cf15118d011e3c380210b0e161404384fd137e011c2c382e906fe0d8c04188fc810f161c2c284fd119d00a60148087119e0cc479340878052021c07682fb066223bc2fd8ce501ca266a076c0871e4e28e40f385870b7a16d4158899b002e0a940e48a2a819f3c844e94087805200842c385850e8a26fa014c0cf096a008401482fb010e22944df89ad064e00c44d582b9009617cc34c8d2905f20e744e084cb133e1bdc4d14087810e00a44678327019e22ec07b82fb00420ebc08680ed07ca0f4a086c8bb064e22dc15c88b305f612d426588d3073a0be469f81131975021e01482fb0b0e16f42da8023010e28b402585fb19ca0ac44c586e7002d021e014810d064e021c51c410d8046033c01480f705f612d419d810d1452012c2f98d291e42273c2658a4d073a3e8c4c3410d8572008c17d84b5075e012c2f9869907ca0be41ce83d281ef0bec25a8a83118e29641938023148a012c15c85f30d3234a417c839d150e132c4ef817119e500a601085870b0a1e1c086802909fa2a0a014c7870b0e044445988bb03ce0bfc45b82e906ea0dfc1b188bf112a0e5401481d101ee044e0a188a082231e1c2c38317061a28fc174837f06c6020c476410d914a26b418689b88057280c27f802a81f30aac6b040ed916e22ec45282d91151033e06f88cf004226fc51c80cf006203b44cd40e581ca28e2076c047009617ec67280e5924a280a06fc5870b0a13e2018c0ed116e00c445240cf8b0e1614067832709ed033e01089bf1472297c043c8cf0046079c2c385bd0b6a16ec4cd8143019e0e545388f1d05820dd447e8ca10342021a067cd27119d00860868020813f3d247a8408189b6161c2b485650b0a034a010c081013e0082066c5b503f605742988074813f136c04f833a8127161c0674071896a3bfa010c08105f6024c2de85b50b760334010833b01be021c03880d912ad034630e819480e301c41108b89133501c652f807101a236e44f340d19b8217cc1f78a8b121a025c39c819b1522225c51c40718ad2159471a88d709ad008604085870b0a0cc427c80210182024c07285871b7a06542b485650ada16f42da85850b76252451384d903ba29fc1d2808f079e265c45682491e5100862c28587012613e425a8195039236f42b485650b7a16d42dd80211292289c06884d91272077453f8931074a197404783cf132e0a944568942804316142c3809309f2) (ReplayFast.packedGroup 6 0x1c2c2198529004710bc214879303fa1e8a008c27f0021008610d80198cc631dc2ac85c6802f1564703401398fa373c663853b005a072c37a401189c220ea000c01307e616d400084731e29000600c80170026000400885870b0a0cd471a8eff14be0fa44ab4019802e004c1f980110b6a006419a80e68033000400885870ad215942c280d5008e288200bc011002e33542c385851e4e02d43c3801314920bfc52f401780021e1c00985870b0a3c9c71a80c914be0c1453d40138b0e161400b84fd002e004c008833701aa286a00bc001002e00640088333000200a40008074802f004c00880d70b0e161401140138b0e161400980170042008e05a8a8280433c9c00bc00100262a1c0088021066a005a010c0130002006654385591505004e00980010022161c2c280191c6a008477f800100510086048846511cd006600883371e4d004e009801101c2253c54083ef128d004e0008021003200442c3858500260ccc0158a828027004c010c0110032024419a86b90022161c2de85bb193a014c0ef8035004a038401089b911f2008c4ca40258b7616f40ef85870b6a269c08788e91302008e09d8f24803300442c385850046006401280010b0e161452f802b9c6a3bfa011c02300560044018832d01c20004512893f143a288450781e9029e1052018c5b50b0a11c4202402b8022161c2c28019004b0cdc27e401980022a1c00bc55b14ed0006008801701aa038400089470032008e4a783ef1501006600b801101c203540008953128d000600880170b7616f400c8587032a036c0ee80d5011a00dc00085650ada22b412480228033005c00880e10032005c00885870b7a16142dd80d5126a07647804021802203840104001802216f42dd80250f160002012cf23002100060088c9d0022005c06d80190b7a161409d809f000200944bb88df024a1d2a012c0190b0e16147804001921607440004019803214a421980251949008e0088051002e035407085bd0b6a16140114025804a006400b80110b7a16d42c280a900a222b47944025803210cc294878707f217c2011c8ad05622b2a010c0db124500660058017002216d4070846e802f002c00b8a1700321e1c01083071421008600c85870b0a0fd200cc017002216d400c8a21066e11ca00cc0170aba285a00bc0110b0e15a42b2858500320cd451080d30022006419a8a210652283c01b8017134d00662c385850891004e2c2858702fd00462c28021096a006400985870b7a16ec01181950c3a05bc015801113b63c7c69485f3009e0bec435807e802300c43c385bb0b7a161c0ca861d02de00440ee82f31b7a12d402785f31a523c7c01240318b0e161417d84fd063d00ae2dd85bd0b0e008c0ca861d02de07742c28021096a006400988c31152157478f88cf0c9613f435182fb0061009617d84b5004a273c18985f30d3206f44e940258b0e3c747a789d313ae01ac52180bf0d46243c2fe8dc08047161400c8021096a004c2c385bd0b7600ac01188c31152157479088cf0c9613f401286a305f6077c018c8bb1dda06f47aa40238042161400c802b096a004c2c385bd0b76008c4ed855d13ce13f401282fb03be274c47785f30d32290c0de89d71e3a273a011c0210b0a00ac01184b50b0e3c8469485f3009621ac01f402b896a006400988a5133e00c44da4025804212d42c3858509fa0bec012801909b612d42ad802b114a267c018c553135900ae2c385851e0231f465281e70722054468188a90046339a012c0190026230c4ed89b505ea3c82010c0190026161c2c284f91dfe233c4f380c705f616142c38eff09f229ec2ad8a9103ca280c0108175004a061401587b50f622644363866b006208847cd40319e8e0a8c6da8342805716142c384f91dfe280c010854b09fe35a443840258042161c2de85850b7626fc0ec818d1e02029400482210269006600985870b7a16142dd819d003213e477f8a7b004200944df81d91e021d7c3ae855b03e500962c385bd0b7605e406840218b0e07240ca89bf0396280a00cc0190026009400c803f0042004c018802a807f004c2c3858505f613f479840318b0a161c0048195006214a42658a7b14be01044df838f0382008c1b184390f8d00c62c2858700120a8c0ca84b50062156c71d89c0806329f452a89b503d2008c02585f30bf61a646728eed00de299c78e88f48057161c0108195003212d40098031099600ac01f8a5480633cc419c8786805700c425a85870ad215942c284d309fa0bec2ad8a63008a2932014ca7b0ab62a42010c01900260084012c8cf1186132c2ad88d280430064009802114aa297c265855b14c5008600c84b5002616f42dd8025099629ec7988787067200a40ef89bf1e3a008c025802114e1009625a80130b0e15a42b2858509a613f417d802b007e156c5268025008b24840de403f94fa2b54520402b8b7a16ec01481df1e3a00ac4da8a6700461084025402b8ab627045398023009600863008a428033136c25a80130032157452a830f0f0e0ce40108029808a3d4a010c5870b7a16142dd89b5004625145338f1d11ea077c0e882471e010066009855d1185005e24a85870f35004e02a8019002e004c26d833a8033004c00c8029004229aa014cf1d06ea020c25740218026006446380211372008c52c8017128a12d401540198042))) (q (q (ReplayFast.packedGroup 6 0x9ac43783b7038206cc0c28d691dae1dc2009c01105461c2400381010eda06cc01887aa80231dfc348879100220c740088013005e1c1a009c69100221e4427f80030042009c3b2801300ae005a013c26700721a52010c27f040e03fc01086890f4d00463c880030b221dbc004820700061e0400882750ae209fc00c8219030a076a00ec0a30dd231dc22388568007009c00e80030afa04d401b877f101a1df4299852912aa21ca013c01d0142000c2be802700fe2182013c77509ca007409a877f0b2a1ba463b80a1000615f428f858f00da323200ec0370006016401f8829003a21d42968027095e00d43bf401d803a14a402f401d80b200dc00e887312aa000a02fc00300b200dc01f882901461ba463b86f10bda072401384530b8a03cc0f3815119d100fe00e887301461bb4001826d041e02bc43a82ef007e255202cc05900be109c3cb820f000609d4738405f8eea028c3758cc50cee0164001800b000e1dfc13a808480b300dc2574049841e150c72081551cc2174a01bc0370186028c375800301521bc42f6852504c500de3cf80c301461bac0548003092601240c28d45093602dc1668dbd00b200dc001826d041e01dc72081551332169202cc5cb152601a40cc404980063ac401bc04909fe1dfc3ba80c301461bac66280a9000607246da8187006d01262d4807b0005011e13980708007047c09a80a30dd231dc3758cfb04420a8c023800308f214b473a850912fa10f4219815102ee0cfc2f183d5081e0162001c11f026a092c249811f026a062c02380a30dd619dc66286e900060b8c00e85430ea21d7c024805f1071012608f813500060b8c249818b0a3a011c05186e918ee1bc42f680a91e260d44097852917da1e5c07985c502e610fc0f183910bb5000e249811f026a062c0ca804701461bac36080a90b2212645e7847509f2012400184cb13ca1d82024c11f026a124c0ca80a30dd61b044c88047044201245e6405f805a0884001887112a21034077809904ee0d045d1847b1dbe3af41ee879680b310743cb4047823e132409a4045823209f46e78cb91b4e02146968099141216e4219862f08de19541f986f9136d00860108aaa8087109c3c7401f8016001e13980ad0086001c023801f103a102c022401f800e010c02382e90ba202b422a81c904e6046415180b509fa2ed40b686350c6617a46b2805f1d362be402c801f01962aba02fca4b193a01445578dfd17a1001e02187870ba2148c79d8a7f030601ac09b851500be019464e8081000e1f4c17583cd0fb902061258114808702b4040804303661e82040c3ff13ea02042b58f3a81030ffc4fa86fd075e167c0568043010613540404083830a07043d040818f6224b4446407f8212042c79a850b06aa0a4203dc00b00a7149402940759c6e1d9c3c086690f050006000810480e70004147407180021ada037c001111d01ae000861a80ab0004648405380022ac2028c0010fed013e0008582809b01343b5804510ee16543748c77009e002c1db812d0efd013e022804d10ba120c0d48146809b000402281470a421e7c3c8876b01fe14b4005870101f6186c3ba4045809a1e1c0258045009e02dc02884e91aaa1cfa028c0450f22012c0508787009a013c05e851f0176031405b84e90b2a1bac37486c1198a31dc0288cc90a523ad2028c0c309d2203410d8561092d013e027805109d215c2028c0a104ea1e442748e450b2a06143758eb1198a19dc04287f0809f13a439f80a109d21e4427f859501861bac37486c10cee19b402782cf15ca125c24e8561084e1e5c6888661012a08947b68c72809f13a42ca86eb0c7e1f5a006cda100190136022877e809701143c3877f023a1e4427f804b105e13ac009404b8f22204c2758f411ad1011609a8789008a1e1c025804d026a267441784eb0fb2002c00085d107261eba026c04b0f0e10cc68f85970de21ba42f6866d09d6002c2e88471075e110c2208e510abe07a42e1821502e22002025c135102501160c5800b0002011402389670366174413885950dd63314026804f1dae000405b8967026a012c40d404f800216b402385d104e204ec3fb81c0809b000402289670366011c2e8804d016e3d7c28a82770fa6357c21983cd08e10136000804512ce06cc2ca86eb198a011c09a8dcf0fea012e312821c808f00044b385d104e214940988c9100d61464408870d1cfa06640ef40458002010c0228271095e14944088858808b06cc09a87210e9a081c2ca86eb0dd231dc25780010cee17441388525005220443958797146a2afc141820d0a021042021c00112cd00e62018038808300ac715403f84ee0a8201bc5950dd231dc375867719ba32e46968027029607bc1cf85da802709f40098cb8805f03fc3808d63199200bc2ac89a4806b04d405186eb0d8202a451980430c4900c62ca86e918ee1bc42f6897d10aa394c144828719d100ae3318c771d263752014c0010eed009602684ae804714b451986c300f50046008827f04421e4427f80a10b22009401480231baa058c66586ff0e0219dc3388eff0bb21ea40e4851f1e2600ac6e88a3d02361de2011c2210f2202840128029004638fc21987a904fe156463d802b8b2202d41f9846d078212ba011c27f0d0a29841108029014210cc011402981421c2a012c27f044202843c88c7d1abe) (ReplayFast.packedGroup 5 0x36c00d4037806e006a00fc01f00350136733802e800b00e400240498cde1b541d78044803701240054013802601d2001c01b0005012e39d8002809302e400140478362000a022c8930005010e11a800280832774001403f8026198201ece81000500ee4c180028073100400140378b36000a01ac5cd000500ce2c480028063004c3b3402f80261dfa015c0130531009e2778002804b13cc001402189ea000a00fc59d00050066384800b0032000c009877f0b9a1e6c00d879d01661a443ba842f00521e3a00cc01300061dfc00e85cd0032100402087588033004c001877f003a173420084af005600a451b80190ee9007600b876a8033049c01e4017813a000a00ac479002a157c6fd86d706d6093200ac36f0481004e0588002802328dc13f8018801f0c8c3c3400989ce1e1a002c33b0009000e00187a0800f38a43d9400586161e1a001c015000e1c2400780090006004405186eb198a001437885ed0cee02a421781230eea1e74728809b19ba369c4a88db507660a142f0400f8022028c3758cc5001220e43ba4009800e12bc00780030012001c00880a30dd231dc37885ed01521e7c4be885504ee0ebc348885d069e00a410b8704801f000c00882670076000c00880890eb100262d6800304d604ac00384ae8007000c3cd40078022028c3748c770dd619dc66280030b22003c0038781001209d453f8793084e1e5c042877902160acc43d87ae800f000c007800b002202a413985d1000e062c02383f0801f002c008800f076e174413980a90a8d003e008800f04ea004c1078e710f2e003c53f80428027003c53f8147030a004405186eb198a0182007c011000a003c0a38013028e061400880a30dd6331402d801d0a69004e0098109034d004e137813902f5003e00580110a42004c137820f0066003c70282e112320f04154801f129a005c0a4401f8a4212c402e8487014d005e10785ad19ae018c0c984a11c823954130836700f208c40378ca90cde137a007c011000a14842c884fb00ce1e1c0088013006621bc107826f0b5a02a407a83e707c6257c0278261009208c400740138022002c71980a30dd231dc3758677198a02a43a98751008a36d2008c0110026005c012800b0ba2007c1db81b308fe008431081c1030a35a43b540258022004c005847f0042167c25740218f0e013427581851ad5007e0018020802f0044001801700160094025859f004d005e00f8010802700440018017039200bc08c800700261ea2017c0170022002c2d68053095d009e001868e802f004400180170016008413585ad0ae612ba00bc0110016000c00b80218096167c0c540178ba2)) (q (ReplayFast.packedGroup 4 0x9fc00282a7162a0b1413c86870d121a1466286710d4a31dc51b896d199200b404b853b19f2003469485f305ee0fb41f785e308f60af4007802500421eb2002c20704fe00dc00f84db0016004c2398433075e18ac2f586d51e0a050429c8d02800300040178cbd0866004a000c0310002080400b874e8003000c01b84db000200143ba826d005201cc003879b002a1e7a003c7690f261e541078022800b002c0178db50cc631dc01b801f04fa0072000c00b0032000c0138021006e29fc00080430a9619bc07880170155000e005804d006a000c0c28005000e00a425740078072005c0088006800b012c2b7803500a2002402a827505e604ec7a7801b0009001e01a80070cc631dc00ece930b91004600b803e8013012c2b7804280070044001800909ba002c01e879c802700ec0054011805e013c3cd8d3b000619bc00e8011199202dc3808671001625b401a803901821d540234003802e000c017827f0ed5000e001800b009600cc01a8017009a00a401540038006002c0258033002e01242578041008a004c1d7820107ad000e005804b006634ec024800b005e09fc00b8003008a00ec299807c809f00cc025800a805700ac01f80190082152c3378c428007002c0018814802b14b400a400d82e20032018c0170061003e6fe800e8037) (ReplayFast.packedGroup 0 0xb802f0002000c3b584db040e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28281 : (runProg 6 (evenMask 217) (s28281,get4 s28281 0) p28281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h8 h20 h24 h28 h30 h42 h46 h56 h64 h76 h80 h84 h85 h90 h99 h106 h107 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u88 := (R u24 Z1182 24)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u3 := (R (R (R (R Z4149 u20 20) u42 42) u84 84) u106 106)
  have u67 := (R (R (R (R Z4150 u20 20) u42 42) u84 84) u106 106)
  have u5 := (R (R (R (R Z4151 u20 20) u42 42) u84 84) u106 106)
  have u69 := (R (R (R (R Z4152 u20 20) u42 42) u84 84) u106 106)
  have u26 := (R (R (R (R (R Z5078 u20 20) u42 42) u84 84) u90 90) u106 106)
  have u43 := (R (R (R (R (R Z5148 u20 20) u42 42) u84 84) u106 106) u107 107)
  have u63 := (R (R (R (R (R Z5156 u20 20) u42 42) u84 84) u106 106) u127 127)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have good : Claims4 f s28281 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5435,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u56 (R u24 Z1197 24) 56),(R Z6484 u85 85),(R u56 (R u24 Z1197 24) 56),(R u56 (R u24 Z1197 24) 56)⟩,⟨(R u76 Z2287 76),(R (R Z7734 u28 28) u99 99),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3373⟩,⟨⟨(R u71 Z321 71),(R (R Z5766 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1564,Z6690,Z1564,Z1564⟩,(R u121 Z2535 121),Z3611⟩,⟨⟨Z628,Z6100,Z628,Z628⟩,⟨Z1821,(R Z7021 u99 99),Z1821,Z1821⟩,Z2732,Z3883⟩,⟨⟨(R u65 Z853 65),(R (R Z6310 u28 28) u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,Z7290,Z1966,Z1966⟩,(R u121 Z2963 121),(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5513,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1341,(R Z6562 u28 28),Z1341,Z1341⟩,⟨(R Z2345 u110 110),(R Z7762 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3427⟩,⟨⟨(R u1 Z402 1),(R Z5970 u80 80),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1605 u127 127),(R (R Z6841 u28 28) u99 99),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2590,Z3649⟩,⟨⟨Z657,Z6152,Z657,Z657⟩,⟨Z1838,(R Z7135 u28 28),Z1838,Z1838⟩,(R u126 Z2815 126),Z4960⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6352,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u71 Z2007 71),(R (R Z7448 u28 28) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3119,(R (R (R (R Z5155 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5588 u42 42) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1387,Z6610,Z1387,Z1387⟩,⟨(R u63 (R u43 Z2418 43) 63),Z7793,(R u63 (R u43 Z2418 43) 63),(R u63 (R u43 Z2418 43) 63)⟩,Z3498⟩,⟨⟨Z493,Z6008,Z493,Z493⟩,⟨(R u65 Z1692 65),(R Z6886 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2634 u59 59),Z3776⟩,⟨⟨(R u7 Z710 7),(R Z6196 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1879,(R Z7193 u80 80),Z1879,Z1879⟩,Z2838,Z4998⟩,⟨⟨(R Z1044 u5 5),Z6398,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2067,(R Z7479 u80 80),Z2067,Z2067⟩,(R u126 (R Z3210 u110 110) 126),Z5220⟩⟩,⟨⟨⟨Z288,(R (R Z5670 u42 42) u106 106),Z288,Z288⟩,⟨(R Z1495 u85 85),(R Z6648 u99 99),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2469 46),(R Z7831 u99 99),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3550⟩,⟨⟨(R u76 Z592 76),Z6048,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1750,Z6927,Z1750,Z1750⟩,(R u56 Z2671 56),Z3837⟩,⟨⟨Z761,Z6244,Z761,Z761⟩,⟨(R Z1923 u69 69),Z7260,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 Z2946 57),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨Z1129,Z6436,Z1129,Z1129⟩,⟨(R u121 Z2128 121),(R Z7594 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3324,(R (R Z5272 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5449,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z6492 u85 85),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u46 Z2297 46),(R Z7740 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3380⟩,⟨⟨(R u71 Z332 71),(R (R Z5775 u42 42) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 Z1572 63),Z6700,(R u63 Z1572 63),(R u63 Z1572 63)⟩,(R u121 Z2544 121),Z3616⟩,⟨⟨Z635,(R Z6112 u80 80),Z635,Z635⟩,⟨Z1825,Z7044,Z1825,Z1825⟩,(R (R Z2741 u54 54) u61 61),(R (R (R (R Z4911 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u26 Z882 26),(R Z6320 u80 80),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1976 u110 110),(R Z7303 u80 80),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z3046 121),(R (R Z5132 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5532 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1368,Z6570,Z1368,Z1368⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7767 u28 28),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3443⟩,⟨⟨(R u65 Z422 65),Z5978,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1639,(R Z6847 u28 28),Z1639,Z1639⟩,Z2605,Z3663⟩,⟨⟨(R u46 Z670 46),Z6162,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1857,(R Z7154 u99 99),Z1857,Z1857⟩,Z2825,Z4971⟩,⟨⟨Z956,Z6366,Z956,Z956⟩,⟨(R u71 Z2019 71),(R (R Z7454 u80 80) u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5172 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R Z5610 u42 42) u106 106),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1393,Z6622,Z1393,Z1393⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7801 u99 99),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3505⟩,⟨⟨(R u76 Z525 76),Z6016,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1704 65),(R Z6891 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2644,Z3784⟩,⟨⟨(R u7 Z719 7),(R Z6208 u99 99),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1894 u5 5),(R Z7217 u28 28),(R Z1894 u5 5),(R Z1894 u5 5)⟩,Z2864,(R (R Z5015 u42 42) u106 106)⟩,⟨⟨Z1076,(R Z6412 u28 28),Z1076,Z1076⟩,⟨(R Z2077 u120 120),(R Z7485 u80 80),(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z5229⟩⟩,⟨⟨⟨Z292,Z5698,Z292,Z292⟩,⟨(R Z1499 u85 85),Z6656,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2488,Z7843,Z2488,Z2488⟩,Z3568⟩,⟨⟨(R u76 Z596 76),(R Z6062 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1759 u106 106),(R Z6961 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2680,Z3858⟩,⟨⟨(R Z782 u8 8),Z6264,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1928,Z7271,Z1928,Z1928⟩,(R u121 Z2951 121),(R (R Z5091 u20 20) u84 84)⟩,⟨⟨(R u24 (R u7 Z1139 7) 24),Z6446,(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨(R u43 Z2198 43),(R (R Z7644 u28 28) u85 85),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3331,Z5288⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5466 u42 42) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1276 121),(R (R Z6542 u28 28) u99 99),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,(R (R Z7749 u28 28) u99 99),Z2308,Z2308⟩,Z3386⟩,⟨⟨(R u71 Z367 71),Z5855,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1582,Z6710,Z1582,Z1582⟩,(R u121 Z2551 121),Z3633⟩,⟨⟨(R Z647 u69 69),Z6120,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1829,(R (R Z7075 u80 80) u99 99),Z1829,Z1829⟩,Z2766,Z4924⟩,⟨⟨Z909,(R Z6328 u80 80),Z909,Z909⟩,⟨(R u7 Z1986 7),(R Z7381 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3071,(R (R Z5140 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5547 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1374,Z6580,Z1374,Z1374⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z7778 u99 99),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3469⟩,⟨⟨(R u65 Z430 65),(R Z5992 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6864 u99 99),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,Z2611,Z3691⟩,⟨⟨Z695,(R Z6174 u80 80),Z695,Z695⟩,⟨Z1861,Z7166,Z1861,Z1861⟩,(R u56 Z2829 56),(R (R Z4981 u42 42) u106 106)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6378,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2035,(R Z7464 u80 80),Z2035,Z2035⟩,(R u126 Z3197 126),(R (R Z5181 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5625,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6630 u99 99),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7821 u99 99),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3521⟩,⟨⟨(R u76 Z575 76),Z6024,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1734 u42 42),Z6895,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2657,Z3805⟩,⟨⟨(R u7 Z725 7),Z6220,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1903,(R Z7248 u28 28),Z1903,Z1903⟩,(R (R Z2875 u120 120) u127 127),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u24 Z1088 24),Z6420,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R Z2081 u120 120),Z7544,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3306 126),Z5242⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5711 u42 42) u106 106),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u126 Z1541 126),Z6666,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2504 u80 80) u110 110),Z7851,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3575⟩,⟨⟨Z605,Z6078,Z605,Z605⟩,⟨(R Z1763 u106 106),(R Z6996 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2695,Z3862⟩,⟨⟨(R u1 Z814 1),Z6280,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z7277 u99 99),Z1937,Z1937⟩,(R u121 Z2955 121),(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R u7 Z1146 7),(R Z6460 u85 85),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u43 Z2212 43) u59 59),(R (R Z7668 u85 85) u99 99),(R (R u43 Z2212 43) u59 59),(R (R u43 Z2212 43) u59 59)⟩,Z3341,(R (R Z5421 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5471 u42 42) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6552 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z7757 u28 28),Z2336,Z2336⟩,Z3415⟩,⟨⟨(R u1 Z392 1),Z5960,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1601 u127 127),(R Z6738 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R Z2582 u54 54) u58 58),Z3642⟩,⟨⟨Z652,Z6136,Z652,Z652⟩,⟨Z1834,(R Z7117 u85 85),Z1834,Z1834⟩,(R Z2771 u85 85),Z4952⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6340 u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z7413 u28 28) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z5150 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5568,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1379,Z6594,Z1379,Z1379⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7787,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3475⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z6000,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u1 Z1663 1),Z6876,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2620,Z3742⟩,⟨⟨(R Z703 u110 110),Z6182,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1867 u99 99),Z7179,(R Z1867 u99 99),(R Z1867 u99 99)⟩,(R u63 (R u56 Z2833 56) 63),Z4991⟩,⟨⟨Z1032,Z6386,Z1032,Z1032⟩,⟨(R Z2052 u8 8),(R (R Z7470 u80 80) u99 99),(R Z2052 u8 8),(R Z2052 u8 8)⟩,(R u126 Z3203 126),Z5209⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z5659,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6638 u99 99),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2459,(R Z7825 u99 99),Z2459,Z2459⟩,Z3545⟩,⟨⟨(R u76 Z582 76),Z6032,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1738 u42 42),Z6899,(R Z1738 u42 42),(R Z1738 u42 42)⟩,(R Z2665 u99 99),Z3829⟩,⟨⟨(R u71 Z748 71),Z6228,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1919 u69 69),(R Z7255 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u56 (R u24 Z2885 24) 56),(R (R (R (R Z5063 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R (R Z1124 u85 85) u88 88),Z6428,(R (R Z1124 u85 85) u88 88),(R (R Z1124 u85 85) u88 88)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R (R Z7590 u28 28) u99 99),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3319,Z5263⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5743,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1554,Z6680,Z1554,Z1554⟩,(R u57 Z2512 57),Z3596⟩,⟨⟨(R Z620 u5 5),Z6086,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1788 u3 3),Z7014,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R (R Z2714 u84 84) u120 120),Z3875⟩,⟨⟨(R u65 Z840 65),(R Z6296 u80 80),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1957,Z7285,Z1957,Z1957⟩,(R u121 Z2959 121),(R (R Z5109 u20 20) u84 84)⟩,⟨⟨(R u71 Z1174 71),(R (R Z6468 u85 85) u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2250 43),(R Z7678 u85 85),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3355,Z5429⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5439,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 (R (R Z1203 u8 8) u20 20) 24),(R Z6486 u85 85),(R u24 (R (R Z1203 u8 8) u20 20) 24),(R u24 (R (R Z1203 u8 8) u20 20) 24)⟩,⟨(R u76 Z2288 76),(R Z7736 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3375⟩,⟨⟨(R u71 Z322 71),(R (R Z5768 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u63 Z1566 63),Z6694,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u121 Z2538 121),Z3613⟩,⟨⟨Z629,Z6102,Z629,Z629⟩,⟨Z1822,Z7027,Z1822,Z1822⟩,Z2735,Z3886⟩,⟨⟨(R Z859 u85 85),(R (R Z6312 u28 28) u80 80),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1971 u110 110),Z7291,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2964 121),(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5517,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1358,(R Z6564 u28 28),Z1358,Z1358⟩,⟨(R Z2346 u110 110),(R Z7764 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3428⟩,⟨⟨(R u65 Z415 65),(R Z5972 u80 80),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1606,(R Z6843 u28 28),Z1606,Z1606⟩,Z2596,Z3651⟩,⟨⟨(R u46 Z659 46),Z6154,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1842,(R Z7145 u99 99),Z1842,Z1842⟩,(R u126 Z2816 126),Z4966⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6354 u85 85),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z7449 u28 28) u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3120,(R (R Z5166 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5598 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1389,Z6612,Z1389,Z1389⟩,⟨(R u63 (R u43 Z2420 43) 63),Z7796,(R u63 (R u43 Z2420 43) 63),(R u63 (R u43 Z2420 43) 63)⟩,Z3500⟩,⟨⟨(R u43 Z509 43),Z6010,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u65 Z1694 65),Z6887,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2635 u59 59),Z3778⟩,⟨⟨(R u7 Z713 7),Z6198,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1885,(R Z7197 u80 80),Z1885,Z1885⟩,(R u63 Z2839 63),(R (R Z5002 u42 42) u106 106)⟩,⟨⟨(R Z1046 u5 5),Z6400,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z2069,(R Z7480 u80 80),Z2069,Z2069⟩,(R u63 Z3231 63),Z5222⟩⟩,⟨⟨⟨Z289,Z5688,Z289,Z289⟩,⟨Z1496,(R Z6650 u99 99),Z1496,Z1496⟩,⟨Z2472,(R Z7832 u99 99),Z2472,Z2472⟩,Z3563⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6052,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1751,Z6928,Z1751,Z1751⟩,(R u56 Z2672 56),Z3839⟩,⟨⟨Z774,(R Z6248 u85 85),Z774,Z774⟩,⟨Z1924,Z7263,Z1924,Z1924⟩,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u24 (R u7 Z1132 7) 24),Z6438,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7595 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3325,(R (R Z5273 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5450,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z6534 u28 28),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u46 Z2299 46),(R Z7744 u28 28),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3382⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5777 u42 42) u106 106),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1574,Z6702,Z1574,Z1574⟩,(R u121 Z2547 121),Z3619⟩,⟨⟨Z641,Z6114,Z641,Z641⟩,⟨Z1826,Z7048,Z1826,Z1826⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u26 Z884 26),(R (R Z6322 u80 80) u99 99),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1977,(R Z7322 u28 28),Z1977,Z1977⟩,(R u121 Z3048 121),(R (R Z5134 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5534,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1369,Z6572,Z1369,Z1369⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z7768 u28 28),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3445⟩,⟨⟨(R u65 Z424 65),Z5980,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6856 u99 99),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,Z2607,Z3670⟩,⟨⟨Z683,Z6164,Z683,Z683⟩,⟨Z1858,(R Z7156 u99 99),Z1858,Z1858⟩,(R u56 Z2826 56),Z4973⟩,⟨⟨Z958,Z6370,Z958,Z958⟩,⟨(R u71 Z2023 71),(R Z7456 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z5174 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5612 u42 42) u106 106),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R u76 Z1426 76),Z6624,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2449 u107 107),(R Z7802 u99 99),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3506⟩,⟨⟨Z531,Z6018,Z531,Z531⟩,⟨(R Z1706 u99 99),Z6892,(R Z1706 u99 99),(R Z1706 u99 99)⟩,Z2646,Z3789⟩,⟨⟨(R u7 Z720 7),Z6212,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1897 u5 5),(R Z7233 u85 85),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R (R Z2872 u120 120) u127 127),(R (R Z5019 u42 42) u106 106)⟩,⟨⟨(R u24 Z1077 24),Z6414,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2078,(R Z7491 u28 28),Z2078,Z2078⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),Z5231⟩⟩,⟨⟨⟨Z293,Z5700,Z293,Z293⟩,⟨(R u126 Z1530 126),Z6658,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2497,Z7844,Z2497,Z2497⟩,Z3570⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6068,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1760 u106 106),(R Z6981 u85 85),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u56 Z2683 56),Z3859⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z6268 u99 99),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u46 Z1929 46),(R Z7273 u99 99),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u121 Z2952 121),(R (R (R (R Z5092 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u7 Z1141 7),Z6448,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2200 43),(R (R (R Z7645 u28 28) u85 85) u99 99),(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3333,Z5303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5467 u42 42) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1277 121),(R (R Z6544 u28 28) u99 99),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,(R (R Z7750 u28 28) u99 99),Z2310,Z2310⟩,Z3388⟩,⟨⟨(R (R Z386 u80 80) u88 88),Z5864,(R (R Z386 u80 80) u88 88),(R (R Z386 u80 80) u88 88)⟩,⟨Z1590,Z6712,Z1590,Z1590⟩,Z2560,Z3635⟩,⟨⟨(R Z649 u69 69),(R Z6124 u85 85),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1831,(R Z7077 u80 80),Z1831,Z1831⟩,(R Z2767 u85 85),(R (R Z4927 u42 42) u106 106)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6332 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R Z7382 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5142 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1375,Z6584,Z1375,Z1375⟩,⟨Z2401,(R Z7780 u99 99),Z2401,Z2401⟩,Z3470⟩,⟨⟨(R u65 Z431 65),Z5994,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6865 u99 99),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2612,Z3692⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z6176 u80 80),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1862,Z7168,Z1862,Z1862⟩,(R u63 (R u56 Z2830 56) 63),Z4983⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6380,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u56 Z2036 56),(R Z7465 u80 80),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R u126 Z3199 126),(R (R Z5183 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5643,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1447,(R Z6632 u99 99),Z1447,Z1447⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7822 u99 99),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3522⟩,⟨⟨(R u76 Z576 76),Z6026,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1735,Z6896,Z1735,Z1735⟩,(R Z2660 u99 99),Z3823⟩,⟨⟨(R u71 Z742 71),Z6222,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1905,(R Z7249 u28 28),Z1905,Z1905⟩,(R (R Z2876 u120 120) u127 127),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨Z1119,(R Z6422 u99 99),Z1119,Z1119⟩,⟨(R Z2082 u120 120),(R (R Z7568 u28 28) u85 85),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3315 u120 120) u127 127),(R (R Z5248 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5712 u42 42) u106 106),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u126 Z1542 126),Z6670,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2506 u80 80) u110 110),Z3579⟩,⟨⟨Z609,Z6080,Z609,Z609⟩,⟨(R Z1764 u106 106),(R Z6997 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2700,Z3864⟩,⟨⟨(R u1 Z817 1),Z6284,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u46 Z1942 46),Z7281,(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u121 Z2956 121),(R (R Z5102 u20 20) u84 84)⟩,⟨⟨(R u7 Z1148 7),(R Z6462 u85 85),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,(R (R Z7671 u85 85) u99 99),Z2242,Z2242⟩,Z3351,Z5423⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5495,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z6554 u28 28),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2339,(R Z7759 u28 28),Z2339,Z2339⟩,Z3422⟩,⟨⟨(R u1 Z395 1),Z5962,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1602 u127 127),(R (R Z6783 u28 28) u80 80),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R Z2584 u58 58),Z3644⟩,⟨⟨Z653,Z6138,Z653,Z653⟩,⟨Z1835,(R Z7129 u28 28),Z1835,Z1835⟩,(R u126 Z2803 126),Z4953⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6342 u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z7433 u80 80) u85 85),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3115,(R (R (R (R Z5151 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5573,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1381,Z6596,Z1381,Z1381⟩,⟨(R u63 (R u43 Z2413 43) 63),Z7788,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3489⟩,⟨⟨(R u76 Z467 76),(R Z6002 u99 99),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1666 1),Z6879,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2623,Z3756⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z6184,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1868 u99 99),Z7183,(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u63 (R u56 Z2834 56) 63),(R (R Z4992 u42 42) u106 106)⟩,⟨⟨Z1034,Z6390,Z1034,Z1034⟩,⟨Z2057,(R (R Z7471 u80 80) u99 99),Z2057,Z2057⟩,(R u126 Z3204 126),(R (R Z5212 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R (R Z5665 u42 42) u106 106),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6642 u99 99),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2461,(R Z7826 u99 99),Z2461,Z2461⟩,Z3546⟩,⟨⟨(R u76 Z586 76),Z6040,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1739,Z6900,Z1739,Z1739⟩,Z2666,Z3830⟩,⟨⟨(R u71 Z749 71),Z6232,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1920 u69 69),(R Z7256 u28 28),(R Z1920 u69 69),(R Z1920 u69 69)⟩,(R u56 (R u24 Z2888 24) 56),(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R (R Z1125 u85 85) u88 88),Z6430,(R (R Z1125 u85 85) u88 88),(R (R Z1125 u85 85) u88 88)⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z7591 u28 28),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3320,(R (R Z5269 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5761 u42 42) u106 106),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1555,Z6682,Z1555,Z1555⟩,(R u57 Z2515 57),Z3606⟩,⟨⟨(R Z621 u5 5),Z6092,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1818,(R Z7017 u99 99),Z1818,Z1818⟩,(R (R Z2717 u84 84) u120 120),Z3880⟩,⟨⟨(R u65 Z845 65),(R Z6298 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1960,Z7286,Z1960,Z1960⟩,(R u121 Z2960 121),(R (R Z5110 u20 20) u84 84)⟩,⟨⟨(R u71 Z1175 71),(R Z6472 u85 85),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,(R Z7683 u85 85),Z2259,Z2259⟩,Z3357,Z5431⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5441,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1235,(R Z6488 u85 85),Z1235,Z1235⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z7737 u28 28),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,Z3376⟩,⟨⟨(R u71 Z330 71),(R (R Z5770 u42 42) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u63 Z1569 63),Z6696,(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R u121 Z2541 121),Z3614⟩,⟨⟨Z631,Z6104,Z631,Z631⟩,⟨Z1823,Z7030,Z1823,Z1823⟩,Z2738,(R (R Z4904 u20 20) u84 84)⟩,⟨⟨Z864,(R Z6316 u80 80),Z864,Z864⟩,⟨(R Z1974 u110 110),Z7292,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5123 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5519,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z6566 u28 28),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z7765 u28 28),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3430⟩,⟨⟨(R u65 Z418 65),Z5974,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u24 Z1614 24),(R Z6844 u28 28),(R u24 Z1614 24),(R u24 Z1614 24)⟩,Z2598,Z3654⟩,⟨⟨Z663,Z6156,Z663,Z663⟩,⟨Z1855,Z7148,Z1855,Z1855⟩,(R u126 Z2818 126),Z4968⟩,⟨⟨(R Z943 u3 3),(R Z6356 u85 85),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2013 71),(R (R Z7451 u28 28) u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3121,(R (R Z5168 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5601,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1390,Z6614,Z1390,Z1390⟩,⟨Z2429,(R Z7798 u99 99),Z2429,Z2429⟩,Z3501⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6012,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u65 Z1695 65),Z6888,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2640,Z3780⟩,⟨⟨(R u7 Z714 7),Z6200,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1888,(R Z7200 u80 80),Z1888,Z1888⟩,(R u63 Z2842 63),(R (R Z5013 u42 42) u106 106)⟩,⟨⟨(R Z1047 u5 5),(R Z6404 u85 85),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨Z2071,(R Z7482 u80 80),Z2071,Z2071⟩,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z5225 u42 42) u106 106)⟩⟩,⟨⟨⟨Z290,Z5693,Z290,Z290⟩,⟨(R Z1497 u85 85),(R Z6652 u99 99),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨Z2485,Z7836,Z2485,Z2485⟩,Z3564⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z6054 u85 85),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1754,(R Z6942 u80 80),Z1754,Z1754⟩,(R u56 Z2677 56),Z3840⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z6256 u28 28),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1925,Z7264,Z1925,Z1925⟩,(R u121 Z2949 121),(R (R Z5088 u20 20) u84 84)⟩,⟨⟨(R u24 (R u7 Z1135 7) 24),Z6440,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u43 Z2194 43),(R Z7596 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3326,(R (R Z5275 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5454 u42 42) u106 106),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u57 Z1248 57),(R Z6536 u28 28),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u46 Z2304 46),(R Z7746 u28 28),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3384⟩,⟨⟨(R u71 Z361 71),(R (R Z5784 u42 42) u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1580,Z6704,Z1580,Z1580⟩,(R u121 Z2548 121),Z3620⟩,⟨⟨Z644,Z6116,Z644,Z644⟩,⟨Z1827,Z7064,Z1827,Z1827⟩,Z2748,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R Z887 u20 20),(R (R Z6324 u80 80) u99 99),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1981 7),(R Z7360 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3059 121),(R (R Z5136 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5543 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1372,(R Z6574 u99 99),Z1372,Z1372⟩,⟨(R u62 (R u46 Z2364 46) 62),(R Z7769 u99 99),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3446⟩,⟨⟨(R u65 Z427 65),(R Z5984 u85 85),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1654 u88 88),Z6859,(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2608,Z3689⟩,⟨⟨Z684,Z6168,Z684,Z684⟩,⟨Z1859,(R Z7157 u99 99),Z1859,Z1859⟩,(R u63 (R u56 Z2827 56) 63),Z4975⟩,⟨⟨Z961,(R Z6374 u99 99),Z961,Z961⟩,⟨(R Z2024 u99 99),(R Z7457 u80 80),(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z5178 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z5613 u42 42) u106 106),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R u76 Z1430 76),Z6626,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7813,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3517⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6020,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨Z1712,Z6893,Z1712,Z1712⟩,Z2648,Z3795⟩,⟨⟨(R u7 Z722 7),Z6216,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1899,(R Z7236 u85 85),Z1899,Z1899⟩,(R (R Z2873 u120 120) u127 127),Z5043⟩,⟨⟨(R u24 Z1079 24),Z6416,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R Z2079 u120 120),(R (R Z7502 u28 28) u85 85),(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u126 Z3302 126),(R (R Z5237 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5709 u42 42) u106 106),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u126 Z1535 126),Z6660,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2502 u80 80) u110 110),Z7845,(R (R Z2502 u80 80) u110 110),(R (R Z2502 u80 80) u110 110)⟩,Z3572⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z6074 u99 99),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1761,(R Z6993 u28 28),Z1761,Z1761⟩,(R Z2690 u20 20),Z3860⟩,⟨⟨(R (R Z784 u8 8) u12 12),Z6272,(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1931,(R Z7274 u99 99),Z1931,Z1931⟩,(R u121 Z2953 121),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),(R (R Z6454 u28 28) u85 85),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2202 43),(R (R Z7650 u28 28) u85 85),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3335,Z5419⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5468 u42 42) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1279 121),(R Z6548 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,(R (R Z7752 u28 28) u99 99),Z2332,Z2332⟩,Z3390⟩,⟨⟨Z387,Z5954,Z387,Z387⟩,⟨Z1591,Z6713,Z1591,Z1591⟩,Z2576,Z3637⟩,⟨⟨(R Z650 u69 69),(R Z6130 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1832,(R Z7078 u80 80),Z1832,Z1832⟩,(R Z2769 u85 85),Z4929⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6334 u80 80),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z7383,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5144 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5561,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1376,Z6588,Z1376,Z1376⟩,⟨(R u43 Z2402 43),(R Z7781 u99 99),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3471⟩,⟨⟨Z436,Z5996,Z436,Z436⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z6867 u99 99),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2613,Z3696⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z6178,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1863,Z7169,Z1863,Z1863⟩,(R u56 Z2831 56),Z4986⟩,⟨⟨(R Z969 u67 67),Z6382,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u56 Z2044 56),(R Z7466 u80 80),(R u56 Z2044 56),(R u56 Z2044 56)⟩,(R u126 Z3200 126),(R (R Z5185 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z5653 u42 42) u106 106),Z247,Z247⟩,⟨Z1458,(R Z6634 u99 99),Z1458,Z1458⟩,⟨Z2454,(R Z7823 u99 99),Z2454,Z2454⟩,Z3524⟩,⟨⟨(R u76 Z580 76),Z6028,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1736 u42 42),Z6897,(R Z1736 u42 42),(R Z1736 u42 42)⟩,Z2661,Z3826⟩,⟨⟨(R u71 Z745 71),Z6224,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1911,(R (R Z7250 u28 28) u99 99),Z1911,Z1911⟩,(R Z2877 u127 127),(R (R Z5061 u20 20) u84 84)⟩,⟨⟨Z1121,(R Z6424 u99 99),Z1121,Z1121⟩,⟨Z2083,(R Z7588 u28 28),Z2083,Z2083⟩,Z3317,Z5253⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5713 u42 42) u106 106),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u126 Z1546 126),Z6672,(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2507,Z3589⟩,⟨⟨Z615,Z6082,Z615,Z615⟩,⟨Z1771,(R Z6999 u28 28),Z1771,Z1771⟩,Z2706,Z3866⟩,⟨⟨(R u1 Z823 1),Z6292,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,Z7283,Z1951,Z1951⟩,(R u121 Z2957 121),(R (R (R (R Z5105 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u7 Z1149 7),(R Z6464 u85 85),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2247 43),(R (R Z7672 u85 85) u99 99),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3352,Z5425⟩⟩⟩,⟨⟨⟨⟨Z35,Z5509,Z35,Z35⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6558 u28 28),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R Z2342 u110 110),(R Z7760 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3424⟩,⟨⟨(R u1 Z396 1),Z5964,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1603 u127 127),(R Z6808 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R Z2586 u54 54) u58 58),Z3645⟩,⟨⟨Z654,(R Z6144 u99 99),Z654,Z654⟩,⟨Z1836,(R (R Z7130 u28 28) u99 99),Z1836,Z1836⟩,(R u126 Z2806 126),Z4955⟩,⟨⟨Z917,(R Z6348 u80 80),Z917,Z917⟩,⟨(R u7 Z1996 7),(R (R Z7445 u28 28) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3117,(R (R (R (R Z5152 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5577,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1384,Z6600,Z1384,Z1384⟩,⟨(R u63 Z2415 63),Z7791,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3491⟩,⟨⟨(R u76 Z477 76),(R Z6004 u99 99),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u1 Z1669 1),Z6884,(R u1 Z1669 1),(R u1 Z1669 1)⟩,Z2625,Z3763⟩,⟨⟨Z705,(R Z6188 u85 85),Z705,Z705⟩,⟨(R Z1869 u99 99),Z7186,(R Z1869 u99 99),(R Z1869 u99 99)⟩,(R u63 Z2836 63),Z4995⟩,⟨⟨Z1038,Z6392,Z1038,Z1038⟩,⟨Z2058,(R (R Z7472 u80 80) u99 99),Z2058,Z2058⟩,(R u126 Z3206 126),Z5216⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z5666 u42 42) u106 106),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6644 u99 99),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,(R Z7828 u99 99),Z2463,Z2463⟩,Z3547⟩,⟨⟨(R u76 Z587 76),(R Z6044 u80 80),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1741,Z6912,Z1741,Z1741⟩,(R u56 Z2667 56),Z3833⟩,⟨⟨(R u71 Z751 71),(R Z6236 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1921 u69 69),Z7257,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u56 (R u24 Z2897 24) 56),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R (R Z1126 u85 85) u88 88),Z6432,(R (R Z1126 u85 85) u88 88),(R (R Z1126 u85 85) u88 88)⟩,⟨(R u57 Z2100 57),(R Z7592 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3321,(R (R Z5270 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R (R Z5763 u42 42) u106 106),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8)⟩,⟨(R u63 Z1557 63),Z6686,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u57 Z2518 57),Z3609⟩,⟨⟨(R Z623 u5 5),Z6094,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1819,(R Z7018 u99 99),Z1819,Z1819⟩,(R (R Z2718 u84 84) u120 120),Z3881⟩,⟨⟨(R u65 Z847 65),(R Z6300 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1962,Z7288,Z1962,Z1962⟩,(R u121 Z2961 121),(R (R Z5111 u20 20) u84 84)⟩,⟨⟨(R (R Z1177 u85 85) u88 88),(R Z6476 u85 85),(R (R Z1177 u85 85) u88 88),(R (R Z1177 u85 85) u88 88)⟩,⟨Z2285,(R Z7684 u85 85),Z2285,Z2285⟩,Z3359,Z5432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5444 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z6490 u85 85),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2295,(R Z7739 u28 28),Z2295,Z2295⟩,Z3378⟩,⟨⟨(R u71 Z331 71),(R (R Z5772 u42 42) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u63 Z1571 63),Z6698,(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u121 Z2542 121),Z3615⟩,⟨⟨Z632,Z6108,Z632,Z632⟩,⟨Z1824,Z7032,Z1824,Z1824⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u26 Z873 26),(R Z6318 u80 80),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1975 u110 110),(R Z7298 u80 80),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 (R u121 Z2996 121) 126),(R (R (R (R Z5128 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5522 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z6568 u28 28),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z7766 u28 28),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3441⟩,⟨⟨(R u65 Z421 65),Z5976,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6846 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2602,Z3661⟩,⟨⟨(R u46 Z665 46),Z6160,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1856,(R Z7153 u99 99),Z1856,Z1856⟩,(R Z2821 u120 120),(R (R Z4969 u42 42) u106 106)⟩,⟨⟨Z954,(R Z6362 u28 28),Z954,Z954⟩,⟨(R u71 Z2018 71),(R Z7453 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3123,(R (R Z5170 u20 20) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5609 u42 42) u106 106),Z141,Z141⟩,⟨Z1391,Z6620,Z1391,Z1391⟩,⟨Z2431,(R Z7799 u99 99),Z2431,Z2431⟩,Z3503⟩,⟨⟨(R u76 Z522 76),Z6014,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1703 65),(R Z6889 u85 85),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2643,Z3783⟩,⟨⟨(R u7 Z716 7),(R Z6206 u99 99),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1893 u5 5),(R Z7201 u80 80),(R Z1893 u5 5),(R Z1893 u5 5)⟩,Z2863,(R (R Z5014 u42 42) u106 106)⟩,⟨⟨(R Z1049 u5 5),(R Z6410 u28 28),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨Z2074,(R Z7484 u80 80),Z2074,Z2074⟩,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z5227⟩⟩,⟨⟨⟨Z291,Z5696,Z291,Z291⟩,⟨(R Z1498 u85 85),Z6654,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2486,Z7838,Z2486,Z2486⟩,Z3566⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z6056 u85 85),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1757,(R Z6945 u80 80),Z1757,Z1757⟩,(R u56 Z2678 56),Z3854⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z6260,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u46 Z1926 46),Z7267,(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R u121 Z2950 121),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R u24 (R u7 Z1137 7) 24),Z6442,(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u43 Z2196 43),Z7628,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3328,Z5287⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5456,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1274 121),(R Z6538 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2306,(R Z7747 u28 28),Z2306,Z2306⟩,Z3385⟩,⟨⟨(R u71 Z364 71),Z5828,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1581,Z6708,Z1581,Z1581⟩,(R u121 Z2550 121),Z3632⟩,⟨⟨(R Z646 u69 69),Z6118,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1828,(R Z7074 u80 80),Z1828,Z1828⟩,Z2757,Z4922⟩,⟨⟨Z897,(R Z6326 u80 80),Z897,Z897⟩,⟨(R u7 Z1984 7),(R Z7378 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3069 u107 107) u127 127),(R (R (R (R Z5138 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5545 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1373,(R Z6576 u99 99),Z1373,Z1373⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z7777 u99 99),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3447⟩,⟨⟨(R u65 Z428 65),(R Z5990 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1655 u80 80),Z6861,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2610,Z3690⟩,⟨⟨Z686,Z6172,Z686,Z686⟩,⟨Z1860,Z7163,Z1860,Z1860⟩,(R u56 Z2828 56),Z4979⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6376 u99 99),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2030,(R Z7458 u80 80),Z2030,Z2030⟩,(R u126 Z3195 126),(R (R Z5179 u20 20) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z5615 u42 42) u106 106),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R u76 Z1439 76),Z6628,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2451 u127 127),(R Z7818 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3519⟩,⟨⟨(R u76 Z574 76),Z6022,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1724,(R Z6894 u99 99),Z1724,Z1724⟩,Z2652,Z3803⟩,⟨⟨(R u7 Z723 7),Z6218,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1902,(R Z7237 u85 85),Z1902,Z1902⟩,(R Z2874 u120 120),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z1082,Z6418,Z1082,Z1082⟩,⟨(R Z2080 u120 120),(R Z7529 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u126 Z3303 126),Z5239⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5710 u42 42) u106 106),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u126 Z1536 126),Z6664,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2503 u80 80) u110 110),Z7850,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3574⟩,⟨⟨Z599,(R Z6076 u99 99),Z599,Z599⟩,⟨(R Z1762 u106 106),(R (R Z6994 u28 28) u99 99),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2694,Z3861⟩,⟨⟨Z811,Z6276,Z811,Z811⟩,⟨(R u46 Z1935 46),(R Z7276 u99 99),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u121 Z2954 121),(R (R Z5096 u20 20) u84 84)⟩,⟨⟨(R u7 Z1145 7),(R (R Z6456 u28 28) u85 85),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2207 43),(R (R Z7660 u85 85) u99 99),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3339,Z5420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5469 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1280 121),(R Z6550 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,(R (R Z7753 u28 28) u99 99),Z2334,Z2334⟩,Z3413⟩,⟨⟨(R u1 Z389 1),Z5956,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1600,(R Z6721 u28 28),Z1600,Z1600⟩,(R (R Z2581 u54 54) u58 58),Z3641⟩,⟨⟨(R Z651 u69 69),(R Z6132 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1833,(R Z7097 u28 28),Z1833,Z1833⟩,(R Z2770 u85 85),Z4933⟩,⟨⟨(R Z913 u84 84),(R Z6336 u80 80),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1992 7),Z7388,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z5149 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5562,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1378,Z6592,Z1378,Z1378⟩,⟨(R u63 Z2404 63),Z7782,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3472⟩,⟨⟨Z440,Z5998,Z440,Z440⟩,⟨Z1659,Z6874,Z1659,Z1659⟩,Z2619,Z3722⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z6180,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1864,(R Z7173 u80 80),Z1864,Z1864⟩,(R u56 Z2832 56),Z4987⟩,⟨⟨Z1025,Z6384,Z1025,Z1025⟩,⟨(R u56 Z2047 56),(R (R Z7469 u80 80) u99 99),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R u126 Z3201 126),Z5208⟩⟩,⟨⟨⟨Z267,Z5656,Z267,Z267⟩,⟨Z1461,(R Z6636 u99 99),Z1461,Z1461⟩,⟨(R u46 Z2456 46),(R Z7824 u99 99),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3525⟩,⟨⟨(R u76 Z581 76),Z6030,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1737 u42 42),Z6898,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R Z2663 u99 99),Z3827⟩,⟨⟨(R u71 Z746 71),Z6226,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1914,(R Z7252 u28 28),Z1914,Z1914⟩,(R u56 Z2884 56),(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R (R Z1123 u85 85) u88 88),Z6426,(R (R Z1123 u85 85) u88 88),(R (R Z1123 u85 85) u88 88)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7589 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3318,(R (R Z5258 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5715 u42 42) u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1553,Z6674,Z1553,Z1553⟩,(R u57 Z2509 57),Z3591⟩,⟨⟨Z618,Z6084,Z618,Z618⟩,⟨(R u43 Z1773 43),Z7012,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R Z2713 u120 120),Z3868⟩,⟨⟨(R u1 Z828 1),(R Z6294 u80 80),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1954,Z7284,Z1954,Z1954⟩,(R u121 Z2958 121),(R (R Z5107 u20 20) u84 84)⟩,⟨⟨(R u71 Z1172 71),(R (R Z6466 u85 85) u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2248 43),(R Z7673 u85 85),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3353,Z5427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5511 u42 42) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6560 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u110 110),(R Z7761 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3425⟩,⟨⟨(R u1 Z398 1),Z5968,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1604 u127 127),(R Z6840 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2589,Z3647⟩,⟨⟨(R u46 Z656 46),Z6148,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1837,(R Z7132 u28 28),Z1837,Z1837⟩,(R u126 Z2807 126),Z4958⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z6350,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u7 Z1997 7),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3118,(R (R (R (R Z5153 u20 20) u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5582,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1386,(R Z6602 u99 99),Z1386,Z1386⟩,⟨(R u63 Z2417 63),Z7792,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3495⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6006,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u1 Z1672 1),Z6885,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2632,Z3775⟩,⟨⟨(R u7 Z707 7),(R Z6194 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1871,(R (R Z7192 u28 28) u80 80),Z1871,Z1871⟩,Z2837,Z4997⟩,⟨⟨Z1041,Z6394,Z1041,Z1041⟩,⟨Z2061,(R (R Z7473 u80 80) u99 99),Z2061,Z2061⟩,(R u126 Z3208 126),Z5218⟩⟩,⟨⟨⟨Z287,(R (R Z5668 u42 42) u106 106),Z287,Z287⟩,⟨Z1485,(R Z6646 u99 99),Z1485,Z1485⟩,⟨(R u46 Z2467 46),(R Z7829 u99 99),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3548⟩,⟨⟨(R u76 Z588 76),Z6046,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1744,Z6916,Z1744,Z1744⟩,Z2668,Z3835⟩,⟨⟨(R Z754 u80 80),Z6240,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1922 u69 69),(R Z7258 u99 99),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R Z1128 u88 88),Z6434,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u121 Z2126 121),(R Z7593 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3322,(R (R Z5271 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5764 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u63 Z1560 63),Z6688,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u57 Z2525 57),Z3610⟩,⟨⟨(R Z625 u5 5),Z6098,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1820,(R Z7020 u99 99),Z1820,Z1820⟩,Z2719,Z3882⟩,⟨⟨(R u65 Z851 65),(R (R Z6304 u80 80) u85 85),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1963,Z7289,Z1963,Z1963⟩,(R u121 Z2962 121),(R (R (R (R Z5117 u20 20) u42 42) u84 84) u106 106)⟩,⟨⟨(R u56 (R u24 Z1191 24) 56),(R Z6482 u85 85),(R u56 (R u24 Z1191 24) 56),(R u56 (R u24 Z1191 24) 56)⟩,⟨(R u76 Z2286 76),(R Z7733 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3372,(R (R Z5433 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28281 ok28281)
