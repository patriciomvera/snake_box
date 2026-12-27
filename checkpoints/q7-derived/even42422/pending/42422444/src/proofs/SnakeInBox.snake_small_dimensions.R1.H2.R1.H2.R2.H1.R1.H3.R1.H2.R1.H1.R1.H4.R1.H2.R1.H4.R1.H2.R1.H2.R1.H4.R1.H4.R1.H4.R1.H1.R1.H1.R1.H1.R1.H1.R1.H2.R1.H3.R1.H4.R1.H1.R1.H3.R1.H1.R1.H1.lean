import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s32400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 1035953265466703883) (lf 1318945) (lf 1318945)) (node (lf 105015911309487) (lf 9150503904843137646664) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076870067985174806694) (lf 7969849213937586257956) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 102263641554955) (lf 1155211) (lf 1155211)) (node (lf 1035923583015338118) (lf 864785690750451752) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 828752500516749320) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13651122103079349665842) (lf 15570960568) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027202705) (lf 981879286095626284) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 7379562415175108132908) (lf 4228243499) (lf 4228243499)) (node (lf 16040730831) (lf 7453250294686092181516) (lf 16040730831) (lf 16040730831)) (lf 3252619)) (node (node (lf 50029725442067) (lf 918836583665713163) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015777091735) (lf 9150422830154240180278) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376087631) (lf 7305631313796454940698) (lf 6376087631) (lf 6376087631)) (lf 3244331))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 2617548835) (lf 85765396955164) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 1035947767908483158) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407546245323) (lf 909828290939273254) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 112711552868493) (lf 900805696709787676) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267570048622602) (lf 900819985864507432) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 972891882211819656) (lf 8191147077034557440008) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7986798647) (lf 999913479773864006) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 105557411659787) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737416622125) (lf 8486484153190006341676) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 675621312529612820) (lf 6107619411) (lf 6107619411)) (lf 3260685)) (node (node (lf 8043618172539944263818) (lf 105562176667712) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 136902151184567) (lf 1035927976699150390) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778806339) (lf 8781415875692177211418) (lf 6778806339) (lf 6778806339)) (lf 3522869))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 29139809902627) (lf 981870486713958428) (lf 29139809902627) (lf 29139809902627)) (node (lf 1597507) (lf 114358605488140) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 909828291207708714) (lf 15906676909) (lf 15906676909))) (node (node (lf 81605370723245044590002182) (lf 100059182333963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26941055131661) (lf 1116998268757737512) (lf 26941055131661) (lf 26941055131661)) (node (lf 129206375243971) (lf 1071971069651173384) (lf 129206375243971) (lf 129206375243971)) (lf 136904835801273)) (node (node (lf 10256777044239291965446) (lf 126450682724363) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105564995944592) (lf 900822184887795764) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106488855) (lf 127557308678164) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 103914386186389) (lf 109960491614280) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221098) (lf 8633977048683239768122) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1603345245796859940) (lf 7305676353091263610912) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3440961))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 125355399856260) (lf 9150485866255372320796) (lf 125355399856260) (lf 125355399856260)) (node (lf 11953832472922519257092) (lf 999907976779907142) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1076488969238724782) (lf 8191246178216592326704) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187857) (lf 128651921014824) (lf 1187857) (lf 1187857)) (node (lf 130304007577765) (lf 1117012562409111592) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306155323533) (lf 8191020978444014092300) (lf 130306155323533) (lf 130306155323533)) (lf 16577847519)) (node (node (lf 12416360585) (lf 981884780365135883) (lf 12416360585) (lf 12416360585)) (node (lf 1387172460461703188) (lf 112155958018100) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 50033349713947) (lf 1044926383081701398) (lf 50033349713947) (lf 50033349713947)) (lf 3244321)) (node (node (lf 6375596059) (lf 125353386082390) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211759) (lf 8633977051981774651456) (lf 35738356211759) (lf 35738356211759)) (node (lf 128108608643239) (lf 6494019616045590200356) (lf 128108608643239) (lf 128108608643239)) (lf 3195211)))) (node (node (node (node (lf 155659) (lf 3539291) (lf 155659) (lf 155659)) (node (lf 4362346525) (lf 1117018060974129252) (lf 4362346525) (lf 4362346525)) (node (lf 12819325087) (lf 1117002666804428872) (lf 12819325087) (lf 12819325087)) (node (lf 136904835899593) (lf 6494019617145101828134) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1155085) (lf 136348770959367) (lf 1155085) (lf 1155085)) (node (lf 26940786663461) (lf 1026915279751708712) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964805) (lf 1044925282630533128) (lf 48933166964805) (lf 48933166964805)) (node (lf 1859795) (lf 130857454469230) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 1035922479140667403) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 9150449846254446313516) (lf 7449600047) (lf 7449600047)) (node (lf 14966972615) (lf 1044931879968833548) (lf 14966972615) (lf 14966972615)) (lf 3482023)) (node (node (lf 85231410240267290920763402) (lf 981886982408585274) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841255) (lf 8043645207327418089526) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070927) (lf 6493992588950267789338) (lf 14967070927) (lf 14967070927)) (lf 3391789))) (node (node (node (lf 1335435) (lf 3408231) (lf 1335435) (lf 1335435)) (node (lf 3422871587) (lf 85767678656540) (lf 3422871587) (lf 3422871587)) (node (lf 106115557171377) (lf 1117019159478976598) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407411962027) (lf 127555698212902) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 1035913683047514123) (lf 112711552966797) (lf 112711552966797)) (node (lf 129204227498147) (lf 1035927976698888232) (lf 129204227498147) (lf 129204227498147)) (node (lf 1044953874766045320) (lf 114361558433800) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16712130743) (lf 127557846040664) (lf 16712130743) (lf 16712130743))) (node (node (lf 1243008891726479364) (lf 109960491499572) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 4362477613) (lf 9150620983040286703660) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 828753600833699860) (lf 1728707) (lf 1728707)) (lf 3211535)) (node (node (lf 18143888236565) (lf 981890277923356683) (lf 18143888236565) (lf 18143888236565)) (node (lf 1531963) (lf 9150566945342316298294) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 127555698114586) (lf 15369789635) (lf 15369789635)) (lf 3391803))) (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (node (lf 29140078370853) (lf 7379517370382741323804) (lf 29140078370853) (lf 29140078370853)) (node (lf 5570650179) (lf 792721503199559712) (lf 5570650179) (lf 5570650179)) (node (lf 7449960551) (lf 1044953872214982698) (lf 7449960551) (lf 7449960551))) (node (node (lf 1433745) (lf 105562176487464) (lf 1433745) (lf 1433745)) (node (lf 11068262641749675245580) (lf 1026930672914726952) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8043708269824413548682) (lf 5903624713299868942348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1121531562716496056)) (node (node (lf 10805764245) (lf 136348502523956) (lf 10805764245) (lf 10805764245)) (node (lf 3557187603) (lf 900825483422728244) (lf 3557187603) (lf 3557187603)) (node (lf 103367511432038939215151126) (lf 828747003898052630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195163)) (node (node (lf 720662262378037388) (lf 1026930675532202056) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 1035930175722405946) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 127558718603428) (lf 7305766425083811184672) (lf 127558718603428) (lf 127558718603428)) (lf 3547567))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 30239321546787) (lf 1035913683047989276) (lf 30239321546787) (lf 30239321546787)) (node (lf 56630687899719) (lf 936825697433911304) (lf 56630687899719) (lf 56630687899719)) (node (lf 24696963120) (lf 8191327243009885143088) (lf 24696963120) (lf 24696963120))) (node (node (lf 2214731785) (lf 136348770959400) (lf 2214731785) (lf 2214731785)) (node (lf 6936768500368374268044) (lf 819749693805723692) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756131049612) (lf 7453160222693544607756) (lf 129756131049612) (lf 129756131049612)) (lf 140753999085790)) (node (node (lf 14563942537) (lf 1026920779927552054) (lf 14563942537) (lf 14563942537)) (node (lf 34638307680295) (lf 125351037157428) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558295504352788506) (lf 101165136642070) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 86441664369572614550798358) (lf 126450683002891) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 96111964126363120197550110) (lf 981890277923536960) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 135805324288199) (lf 7305703376888051138596) (lf 135805324288199) (lf 135805324288199)) (lf 3375437)))) (node (node (node (node (lf 548883) (lf 3375457) (lf 548883) (lf 548883)) (node (lf 106113677910173) (lf 1053968765970890854) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 9150620998433449492552) (lf 1581121) (lf 1581121)) (node (lf 136355080093896) (lf 7453277330577507614758) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 42334217805837) (lf 85770967089180) (lf 42334217805837) (lf 42334217805837)) (node (lf 1333091880732508196) (lf 109955995041832) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 119311039013063) (lf 7969741112153366380552) (lf 119311039013063) (lf 119311039013063)) (node (lf 991349) (lf 1044953873557159998) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 100059182432263) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 8486403088396713525292) (lf 16040468655) (lf 16040468655)) (node (lf 114912724066449) (lf 114361558466572) (lf 114912724066449) (lf 114912724066449)) (lf 3211529)) (node (node (lf 120407194837147) (lf 1035930175722176523) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802505322647) (lf 8043681236124437119030) (lf 135802505322647) (lf 135802505322647)) (node (lf 23623090264) (lf 828753601236353050) (lf 23623090264) (lf 23623090264)) (lf 3178801))) (node (node (node (lf 1597603) (lf 3391851) (lf 1597603) (lf 1597603)) (node (lf 15235063971) (lf 774704901304713244) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 9150621008329054142554) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071986469458690218) (lf 7969885243834116915238) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7527046286980976582794) (lf 1116978477548142603) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167022243) (lf 981886979388424232) (lf 129205167022243) (lf 129205167022243)) (node (lf 58829979623499) (lf 114358336651272) (lf 58829979623499) (lf 58829979623499)) (lf 2039929)) (node (node (lf 1286293) (lf 5771788299) (lf 1286293) (lf 1286293)) (node (lf 91880723694654925561987088) (lf 900819985864507444) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564352149) (lf 936845489448812564) (lf 14564352149) (lf 14564352149)) (lf 3326223)) (node (node (lf 1279039888305635348) (lf 1035933476472012864) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 9150639002936354357302) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007331) (lf 8191264180520473935898) (lf 15504007331) (lf 15504007331)) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3391859) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 7379535384781250838556) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161633475) (lf 114360350318630) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833839) (lf 999900284157935664) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1695883) (lf 9060401192) (lf 1695883) (lf 1695883)) (node (lf 97318390292645) (lf 119852807929896) (lf 97318390292645) (lf 97318390292645)) (node (lf 8634058124478159274122) (lf 6493920523659648335884) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1941693)) (node (node (lf 10805764233) (lf 837769595577647158) (lf 10805764233) (lf 10805764233)) (node (lf 12550856883) (lf 1035933474257109044) (lf 12550856883) (lf 12550856883)) (node (lf 8120901705) (lf 7969714098252183502870) (lf 8120901705) (lf 8120901705)) (lf 3375389)) (node (node (lf 846764701413179532) (lf 1117002668079775816) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953559213) (lf 8634103149472806371386) (lf 12953559213) (lf 12953559213)) (node (lf 56631493189671) (lf 1044943975939096608) (lf 56631493189671) (lf 56631493189671)) (lf 3342661))) (node (node (node (lf 9740205152083120300038) (lf 3441021) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 88859811084653856798556166) (lf 8634058096983858167836) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 98531217785703672605851654) (lf 6493929528659879837704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958563) (lf 13960151108) (lf 958563) (lf 958563))) (node (node (lf 10805715085) (lf 819749699509993516) (lf 10805715085) (lf 10805715085)) (node (lf 8707709974640019669132) (lf 981879282806980652) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989323) (lf 6493947545257412608012) (lf 6375989323) (lf 6375989323)) (lf 135255903944894)) (node (node (lf 972865490509791368) (lf 1053942377691824182) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11437512784544503578662) (lf 1026940568519524404) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 999881586957123606) (lf 120410684874907) (lf 120410684874907)) (lf 3309863)) (node (node (lf 14966595743) (lf 136347495612427) (lf 14966595743) (lf 14966595743)) (node (lf 106115691405495) (lf 1116998268757917760) (lf 106115691405495) (lf 106115691405495)) (node (lf 131407143526567) (lf 8191147092427720228900) (lf 131407143526567) (lf 131407143526567)) (lf 3539277)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 1117021359509012586) (lf 106113677893777) (lf 106113677893777)) (node (lf 175926222913568) (lf 9150611993433217990732) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545429098570) (lf 8781442903887011250214) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 81000834017453136196747268) (lf 819740903416971292) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32438613270563) (lf 126450682724392) (lf 32438613270563) (lf 32438613270563)) (node (lf 128107668971721) (lf 792708305771692040) (lf 128107668971721) (lf 128107668971721)) (node (lf 8121147495) (lf 15570960452) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013723795) (lf 102263641554996) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 1026915279752052780) (lf 12819226791) (lf 12819226791)) (node (lf 114912791199888) (lf 7453376395475658784780) (lf 114912791199888) (lf 114912791199888)) (lf 3326217)) (node (node (lf 120409073901723) (lf 1116994970222805003) (lf 120409073901723) (lf 120409073901723)) (node (lf 9076626847213796245654) (lf 8412634131997808754742) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 23623041056) (lf 7010528444612839030810) (lf 23623041056) (lf 23623041056)) (lf 3391797))) (node (node (node (lf 2483101701) (lf 3539307) (lf 2483101701) (lf 2483101701)) (node (lf 12013887651) (lf 9150359765465805717532) (lf 12013887651) (lf 12013887651)) (node (lf 9445602264933595545760) (lf 9150639029324633423974) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726117) (lf 127557308825638) (lf 15906726117) (lf 15906726117))) (node (node (lf 647185) (lf 9060122664) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 900825483422728232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99740291233317385788735498) (lf 936859782294880264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 206716307144792)) (node (node (lf 47832447049751) (lf 119856096297012) (lf 47832447049751) (lf 47832447049751)) (node (lf 105564995961004) (lf 1026920777309929524) (lf 105564995961004) (lf 105564995961004)) (node (lf 1720468) (lf 127553281490964) (lf 1720468) (lf 1720468)) (lf 3277077)) (node (node (lf 88521223397525) (lf 1116998269764829248) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 900822185827434554) (lf 105015911276715) (lf 105015911276715)) (node (lf 1876069) (lf 7969732118148251156512) (lf 1876069) (lf 1876069)) (lf 3309887))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 125905692565637) (lf 8043645193033766928412) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505150531) (lf 101166881873968) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040943823) (lf 114361021005872) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 125353654517800) (lf 1433759) (lf 1433759)) (node (lf 95119232770189) (lf 136347495612456) (lf 95119232770189) (lf 95119232770189)) (node (lf 182524098199564) (lf 7305577262904345001996) (lf 182524098199564) (lf 182524098199564)) (lf 17249001663)) (node (node (lf 14563860617) (lf 100064618528822) (lf 14563860617) (lf 14563860617)) (node (lf 12550824083) (lf 981894675969933364) (lf 12550824083) (lf 12550824083)) (node (lf 2040025) (lf 8191093041535610290198) (lf 2040025) (lf 2040025)) (lf 3522845)) (node (node (lf 4228128799) (lf 1053954470104891403) (lf 4228128799) (lf 4228128799)) (node (lf 1564735) (lf 900825484362317888) (lf 1564735) (lf 1564735)) (node (lf 13208400242012121219110) (lf 828753601907441700) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3260743))) (node (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 127005338427555) (lf 9150638988642703196188) (lf 127005338427555) (lf 127005338427555)) (node (lf 127007486189767) (lf 1044917586049024008) (lf 127007486189767) (lf 127007486189767)) (node (lf 974899) (lf 114362766786634) (lf 974899) (lf 974899))) (node (node (lf 11879456905) (lf 900814492534374444) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 8043600165833586163756) (lf 3288719399) (lf 3288719399)) (node (lf 7449862223) (lf 7305631306099873546252) (lf 7449862223) (lf 7449862223)) (lf 3162371)) (node (node (lf 972878685320413320) (lf 864793392096739386) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 105015777091763) (lf 1117019159478976564) (lf 105015777091763) (lf 105015777091763)) (node (lf 120410617757850) (lf 999913476552638486) (lf 120410617757850) (lf 120410617757850)) (lf 3457321)) (node (node (lf 12819095703) (lf 1117012563415990362) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372703) (lf 9150566950839874437184) (lf 106115691372703) (lf 106115691372703)) (node (lf 9076870068535266394278) (lf 114361558663204) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 35736342749213) (lf 1035953267949748324) (lf 35736342749213) (lf 35736342749213)) (node (lf 105015911309471) (lf 1026930672914841672) (lf 105015911309471) (lf 105015911309471)) (node (lf 136904835916005) (lf 936857585150640164) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1269899) (lf 105562176487435) (lf 1269899) (lf 1269899)) (node (lf 1035927981061849222) (lf 900814488306286632) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035941177416278150) (lf 7305649318299359805448) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2023651) (lf 130855843856494) (lf 2023651) (lf 2023651))) (node (node (lf 7674638256168252833928) (lf 1026915282100977708) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 864785692227010604) (lf 7449468971) (lf 7449468971)) (node (lf 13893198023) (lf 828759097855049740) (lf 13893198023) (lf 13893198023)) (lf 3293443)) (node (node (lf 50031738724379) (lf 102263641784378) (lf 50031738724379) (lf 50031738724379)) (node (lf 101717107859607) (lf 7379562420672666271798) (lf 101717107859607) (lf 101717107859607)) (node (lf 6376054863) (lf 7453205266386399789082) (lf 6376054863) (lf 6376054863)) (lf 3260715))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 2885984291) (lf 819740897712603164) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744825) (lf 1117012562409111638) (lf 141300197744825) (lf 141300197744825)) (node (lf 131407546245291) (lf 114361558679590) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 95118293049477) (lf 85767678558219) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267569981440010) (lf 100061329932328) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1044949476249747592) (lf 1044931879700398088) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7986667575) (lf 127557309087814) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 105562444922932) (lf 1220629) (lf 1220629)) (node (lf 4362477615) (lf 8634058105779951190060) (lf 4362477615) (lf 4362477615)) (node (lf 5839151171) (lf 936831195797438484) (lf 5839151171) (lf 5839151171)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 105558888153099) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16711622839) (lf 1116992771199778870) (lf 16711622839) (lf 16711622839)) (node (lf 7181492323) (lf 7453277323980437848090) (lf 7181492323) (lf 7181492323)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 3375473) (lf 2483200005) (lf 2483200005)) (node (lf 55528088969251) (lf 1026906483658752028) (lf 55528088969251) (lf 55528088969251)) (node (lf 4765294659) (lf 114359142359060) (lf 4765294659) (lf 4765294659)) (node (lf 15906480301) (lf 114361558712362) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187979) (lf 102263641554984) (lf 1187979) (lf 1187979)) (node (lf 24741897609229) (lf 918844280247222312) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314784459) (lf 8191327221019652587528) (lf 129207314784459) (lf 129207314784459)) (lf 1153058410315186392)) (node (node (lf 84023517546408279781031942) (lf 126453166161972) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 102260353220660) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 1071971070456479764) (lf 47834326425623) (lf 47834326425623)) (lf 3293463)) (node (node (lf 103914386186381) (lf 981894678989979720) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221082) (lf 9150485882748046737466) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130307766132901) (lf 7305703374689027883040) (lf 130307766132901) (lf 130307766132901)) (lf 3473729))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 1026915284114751620) (lf 9150503880653881835548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926681079912863791333380) (lf 118761215402072) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 3014766) (lf 1044943977012838448) (lf 3014766) (lf 3014766))) (node (node (lf 1140957193) (lf 128652189450280) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 1117018059967332392) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756332400842) (lf 1044916486805815308) (lf 129756332400842) (lf 129756332400842)) (lf 16577847487)) (node (node (lf 14563844233) (lf 981884783653765174) (lf 14563844233) (lf 14563844233)) (node (lf 11363716796102272647188) (lf 1026932871938015284) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1558297154224275530) (lf 828755799991205910) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277089)) (node (node (lf 4228112407) (lf 125351037157387) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211743) (lf 9150485886046581620800) (lf 35738356211743) (lf 35738356211743)) (node (lf 135805726957799) (lf 828755800930730020) (lf 135805726957799) (lf 135805726957799)) (lf 3244363)))) (node (node (node (node (lf 286731) (lf 3277151) (lf 286731) (lf 286731)) (node (lf 4362346513) (lf 1117018059967332363) (lf 4362346513) (lf 4362346513)) (node (lf 12819292335) (lf 8412697192288196706376) (lf 12819292335) (lf 12819292335)) (node (lf 1117020816129425608) (lf 828755801064947750) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 24740957921293) (lf 136348502523915) (lf 24740957921293) (lf 24740957921293)) (node (lf 22542605918217) (lf 1116987273641295912) (lf 22542605918217) (lf 22542605918217)) (node (lf 40136939708425) (lf 828753600028393480) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859763) (lf 936857586895470654) (lf 1859763) (lf 1859763))) (node (node (lf 5570207763) (lf 1053936877918584843) (lf 5570207763) (lf 5570207763)) (node (lf 11879702699) (lf 900814489246040108) (lf 11879702699) (lf 11879702699)) (node (lf 16040714439) (lf 855785093665898508) (lf 16040714439) (lf 16040714439)) (lf 3547567)) (node (node (lf 85232590831888008332066826) (lf 981886979388424203) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015642841239) (lf 8633941017687197483062) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967070879) (lf 828752501724708890) (lf 14967070879) (lf 14967070879)) (lf 3440941))) (node (node (node (lf 1597579) (lf 3424615) (lf 1597579) (lf 1597579)) (node (lf 11208532131) (lf 981870486713860124) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171361) (lf 1117021358502264918) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407411765419) (lf 1071957877524906022) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 1053928084040663068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129205167038635) (lf 1116992771199516712) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 127555697967112) (lf 1663051) (lf 1663051)) (node (lf 2023655) (lf 127558248693854) (lf 2023655) (lf 2023655))) (node (node (lf 10537312403) (lf 112155286732811) (lf 10537312403) (lf 10537312403)) (node (lf 4362477609) (lf 9150638997438796218412) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 747678906567671828) (lf 1728659) (lf 1728659)) (lf 3244303)) (node (node (lf 18143888236557) (lf 981890281211904064) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 8486529194683838267446) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789603) (lf 7453340374375221149722) (lf 15369789603) (lf 15369789603)) (lf 3440955))) (node (node (node (lf 11074084997) (lf 3482023) (lf 11074084997) (lf 11074084997)) (node (lf 55528357437477) (lf 8043600157037493141532) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 792723702222815268) (lf 13624729795) (lf 13624729795)) (node (lf 7449960527) (lf 891813893100847152) (lf 7449960527) (lf 7449960527))) (node (node (lf 1695889) (lf 105557411561483) (lf 1695889) (lf 1695889)) (node (lf 1351106279510458380) (lf 1053952271081603112) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 8634004080183119200394) (lf 6051198665889813790732) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3113076)) (node (node (lf 10134659209) (lf 136347495333899) (lf 10134659209) (lf 10134659209)) (node (lf 3959873587) (lf 105558888153140) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 6051252714582900473878) (lf 1777753) (lf 1777753)) (lf 3244315)) (node (node (lf 846764701413228692) (lf 1035937874518523976) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559227) (lf 1116994970223034426) (lf 12953559227) (lf 12953559227)) (node (lf 129757741858980) (lf 891800691847757856) (lf 129757741858980) (lf 129757741858980)) (lf 3178821))) (node (node (node (lf 9740205138888510980100) (lf 3375485) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540153895) (lf 1116978477548617756) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630687883331) (lf 936830095480487944) (lf 56630687883331) (lf 56630687883331)) (node (lf 24696963120) (lf 1044953872617635888) (lf 24696963120) (lf 24696963120))) (node (node (lf 3288473609) (lf 94567060111404) (lf 3288473609) (lf 3288473609)) (node (lf 8707709976289488486564) (lf 864785690750517292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 129756332400780) (lf 6051225687487578062860) (lf 129756332400780) (lf 129756332400780)) (lf 140753999085758)) (node (node (lf 14564139169) (lf 1035927976698888203) (lf 14564139169) (lf 14564139169)) (node (lf 34638307581975) (lf 126450683002932) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 891813891356016662) (lf 122610245066955) (lf 122610245066955)) (lf 3211559)) (node (node (lf 10805829787) (lf 128652189450326) (lf 10805829787) (lf 10805829787)) (node (lf 11732417495893935505438) (lf 1026926274868330560) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135805324288167) (lf 7453277329477995986980) (lf 135805324288167) (lf 135805324288167)) (lf 3391821)))) (node (node (node (node (lf 548899) (lf 3408225) (lf 548899) (lf 548899)) (node (lf 12953329823) (lf 1117019160485757030) (lf 12953329823) (lf 12953329823)) (node (lf 35738356162593) (lf 9150639012831959007304) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080077512) (lf 7969786164642314584102) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 80999653353768227677749252) (lf 85765396856843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1333091880732491784) (lf 5771788328) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 128107132035271) (lf 1044926382142177288) (lf 128107132035271) (lf 128107132035271)) (node (lf 958565) (lf 114362497417284) (lf 958565) (lf 958565))) (node (node (lf 12013707411) (lf 100064618266676) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 9150485875051465343020) (lf 11745452199) (lf 11745452199)) (node (lf 114912791199944) (lf 999900281742016524) (lf 114912791199944) (lf 114912791199944)) (lf 3227913)) (node (node (lf 102814874558611) (lf 1035930178205564986) (lf 102814874558611) (lf 102814874558611)) (node (lf 7010591510958326464662) (lf 8412616117599299239990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520355442720) (lf 7453232287984164061210) (lf 193520355442720) (lf 193520355442720)) (lf 3244337))) (node (node (node (lf 7158066364012550996100) (lf 3441003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11476983971) (lf 774704903586414620) (lf 11476983971) (lf 11476983971)) (node (lf 141300197630113) (lf 9150639022727563657306) (lf 141300197630113) (lf 141300197630113)) (node (lf 1071986469458493610) (lf 8191246172719034187814) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7527046286980775231620) (lf 1116978478823964700) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 6862972516324592599178) (lf 1035930175722176552) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 936857583271591944) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1693419988264583256)) (node (node (lf 1220741) (lf 9328836660) (lf 1220741) (lf 1220741)) (node (lf 106114751783085) (lf 918834384642424884) (lf 106114751783085) (lf 106114751783085)) (node (lf 1769682) (lf 114361558532116) (lf 1769682) (lf 1769682)) (lf 3178773)) (node (node (lf 1279039888305635340) (lf 1035933474257109003) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11584834533905444192282) (lf 864793388808405050) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15772442819) (lf 1044946174559731738) (lf 15772442819) (lf 15772442819)) (lf 3162431))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 8043618171436002656284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 999890384593862694) (lf 15235375299) (lf 15235375299)) (node (lf 13503516619794991923246) (lf 127555698294832) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302663) (lf 5771689995) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 125351037157416) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 828743704692031500) (lf 1679437) (lf 1679437)) (lf 17181802684)) (node (node (lf 12416458903) (lf 864791193073483830) (lf 12416458903) (lf 12416458903)) (node (lf 12282388643) (lf 1053947873035026484) (lf 12282388643) (lf 12282388643)) (node (lf 1549304248486510664) (lf 6125057705276382412822) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 3440925)) (node (node (lf 1302559) (lf 112159514869836) (lf 1302559) (lf 1302559)) (node (lf 12953559197) (lf 9150611983537613340730) (lf 12953559197) (lf 12953559197)) (node (lf 65428391780423) (lf 972891879459455008) (lf 65428391780423) (lf 65428391780423)) (lf 3162439))) (node (node (node (lf 13490069641) (lf 3473789) (lf 13490069641) (lf 13490069641)) (node (lf 88859811120685952419553286) (lf 9150566931048665137180) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 98531217821735768226848774) (lf 7305586267904576503816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958547) (lf 15570763844) (lf 958547) (lf 958547))) (node (node (lf 11879456909) (lf 837764092583575563) (lf 11879456909) (lf 11879456909)) (node (lf 8707709976289488437388) (lf 1116987273641361452) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731147) (lf 7010456379322219577356) (lf 7449731147) (lf 7449731147)) (lf 2105593)) (node (node (lf 972878685320429716) (lf 1116992772206690358) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11437512784544503578646) (lf 1035947767908483124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122060489244874) (lf 936857584211116054) (lf 122060489244874) (lf 122060489244874)) (lf 3326247)) (node (node (lf 10671579287) (lf 1035947767908483083) (lf 10671579287) (lf 10671579287)) (node (lf 106115691405487) (lf 8412697187890150195264) (lf 106115691405487) (lf 106115691405487)) (node (lf 135805726941383) (lf 1044931881579446308) (lf 135805726941383) (lf 135805726941383)) (lf 3359063)))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 1204357) (lf 1204357)) (node (lf 12953329809) (lf 1117021358502264843) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421881) (lf 9150621000632472748108) (lf 106115691421881) (lf 106115691421881)) (node (lf 1630363545429098538) (lf 855785095410728998) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 86321394720901) (lf 837755296490422283) (lf 86321394720901) (lf 86321394720901)) (node (lf 58827831877675) (lf 128649974415400) (lf 58827831877675) (lf 58827831877675)) (node (lf 119311039013001) (lf 7305703361494888349704) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121147479) (lf 999917870841004100) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161207443) (lf 102258474123275) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 1035922479141011500) (lf 16040452263) (lf 16040452263)) (node (lf 114912791167120) (lf 936857583540027404) (lf 114912791167120) (lf 114912791167120)) (lf 3178765)) (node (node (lf 120409073868947) (lf 1116994971498381370) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651826838) (lf 9150503894947532996662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 7305676349792728727578) (lf 1859683) (lf 1859683)) (lf 3424565))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 15235113123) (lf 819740897712701468) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595480224) (lf 114358337052680) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15906726093) (lf 8191327237512327004198) (lf 15906726093) (lf 15906726093))) (node (node (lf 253963) (lf 3489988619) (lf 253963) (lf 253963)) (node (lf 8633913991695749628042) (lf 105558888153128) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410416455883) (lf 972891877848842248) (lf 120410416455883) (lf 120410416455883)) (lf 141303956300009)) (node (node (lf 10256632915856606773254) (lf 125353386082356) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97318457409680) (lf 1035927976698888244) (lf 97318457409680) (lf 97318457409680)) (node (lf 1769620) (lf 936857584076898324) (lf 1769620) (lf 1769620)) (lf 3162391)) (node (node (lf 88521223397517) (lf 1116998268757737483) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 8043681238323460374586) (lf 105015911276699) (lf 105015911276699)) (node (lf 55531981545509) (lf 828753601639006240) (lf 55531981545509) (lf 55531981545509)) (lf 3350935))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 94569074278532) (lf 9150449837458353291292) (lf 94569074278532) (lf 94569074278532)) (node (lf 55530505183301) (lf 114361021407280) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040943791) (lf 972874282441408560) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 126452897726504) (lf 1695903) (lf 1695903)) (node (lf 130303739125925) (lf 1026940568519524392) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 7453151215494289850380) (lf 130306155323595) (lf 130306155323595)) (lf 17248936159)) (node (node (lf 14564139159) (lf 100061329932299) (lf 14564139159) (lf 14564139159)) (node (lf 837769598262853778) (lf 1026930672914726964) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16711885001) (lf 6494001593950499291158) (lf 16711885001) (lf 16711885001)) (lf 3490079)) (node (node (lf 6375612447) (lf 1117004865827602443) (lf 6375612447) (lf 6375612447)) (node (lf 35738356244535) (lf 8043681241621995257920) (lf 35738356244535) (lf 35738356244535)) (node (lf 13208400242012120989734) (lf 7305658340891777351716) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3293511))) (node (node (node (lf 221195) (lf 9060024331) (lf 221195) (lf 221195)) (node (lf 127005875298467) (lf 94561490010152) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486173379) (lf 936833394015420424) (lf 127007486173379) (lf 127007486173379)) (node (lf 811091) (lf 127556906319946) (lf 811091) (lf 811091))) (node (node (lf 14026940553) (lf 900814492802809900) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 8412535047308448284716) (lf 4228259887) (lf 4228259887)) (node (lf 14027448523) (lf 828752500785184780) (lf 14027448523) (lf 14027448523)) (lf 3187075)) (node (node (lf 1269787) (lf 864793387331960843) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 1117021358502264884) (lf 101717107957927) (lf 101717107957927)) (node (lf 999919527894007962) (lf 8191327228716233981974) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522857)) (node (node (lf 14966579351) (lf 1117012562409111563) (lf 14966579351) (lf 14966579351)) (node (lf 12953575607) (lf 9150611986836148224064) (lf 12953575607) (lf 12953575607)) (node (lf 8781695141208057757862) (lf 999900283352629284) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277145))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 286725) (lf 286725)) (node (lf 4362346527) (lf 1053967666190827620) (lf 4362346527) (lf 4362346527)) (node (lf 12819325111) (lf 1035937872303800392) (lf 12819325111) (lf 12819325111)) (node (lf 128108608659657) (lf 1044943976207532068) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1400971) (lf 109960223064075) (lf 1400971) (lf 1400971)) (node (lf 1035927981531652230) (lf 94563771711528) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035941177349128326) (lf 936838891573641224) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023635) (lf 127557845844056) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 1026915279751708683) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 8043645201829859950636) (lf 4228243495) (lf 4228243495)) (node (lf 14966972619) (lf 7305703363693911605260) (lf 14966972619) (lf 14966972619)) (lf 3318163)) (node (node (lf 50031738740763) (lf 102260353220619) (lf 50031738740763) (lf 50031738740763)) (node (lf 135802102669479) (lf 7527136373262611120182) (lf 135802102669479) (lf 135802102669479)) (node (lf 6376054815) (lf 6125057707475405668378) (lf 6376054815) (lf 6376054815)) (lf 3309867))) (node (node (node (lf 1597575) (lf 3539301) (lf 1597575) (lf 1597575)) (node (lf 3422855203) (lf 837755296490520604) (lf 3422855203) (lf 3422855203)) (node (lf 106115691323553) (lf 1035953265466703958) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307900137643) (lf 972878685722574886) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 112710479093893) (lf 981870486713761803) (lf 112710479093893) (lf 112710479093893)) (node (lf 102816082665643) (lf 981884780365135912) (lf 102816082665643) (lf 102816082665643)) (node (lf 1044953874296258696) (lf 855785093397463048) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 2040055) (lf 8191327255104513048646) (lf 2040055) (lf 2040055))) (node (node (lf 29139004465171) (lf 109960223064116) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605737) (lf 9150566939844758159404) (lf 35737416605737) (lf 35737416605737)) (node (lf 5839151123) (lf 936836693355659284) (lf 5839151123) (lf 5839151123)) (lf 3326221)) (node (node (lf 8043618172539877081226) (lf 105562445103168) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 8412697182392592056374) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 909828290133966874) (lf 15504023779) (lf 15504023779)) (lf 3522871))) (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338083) (lf 1053928081825628188) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033730115) (lf 765696606900404250) (lf 5033730115) (lf 5033730115)) (node (lf 1067481769849749676) (lf 127555698245674) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1187975) (lf 102258474024971) (lf 1187975) (lf 1187975)) (node (lf 26941055082509) (lf 109956934729768) (lf 26941055082509) (lf 26941055082509)) (node (lf 129207314800843) (lf 5534689831825006821388) (lf 129207314800843) (lf 129207314800843)) (lf 1153058410315186360)) (node (node (lf 12282224791) (lf 128649974415371) (lf 12282224791) (lf 12282224791)) (node (lf 3691421747) (lf 981886979388424244) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1044953870738587668) (lf 52232641372183) (lf 52232641372183)) (lf 3326231)) (node (node (lf 103914654638221) (lf 981894679258415176) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844155546) (lf 8412634134196832010298) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 129757943210210) (lf 891813892027105312) (lf 129757943210210) (lf 129757943210210)) (lf 3506497))) (node (node (node (lf 1122313) (lf 3539321) (lf 1122313) (lf 1122313)) (node (lf 125355869642884) (lf 981870486714236956) (lf 125355869642884) (lf 125355869642884)) (node (lf 1630279) (lf 1071978764957499486) (lf 1630279) (lf 1630279)) (node (lf 24696963120) (lf 972891880533196848) (lf 24696963120) (lf 24696963120))) (node (node (lf 2214731789) (lf 136348502523944) (lf 2214731789) (lf 2214731789)) (node (lf 103915460010125) (lf 1117019159478976552) (lf 103915460010125) (lf 103915460010125)) (node (lf 114362968260748) (lf 8781316788803793485836) (lf 114362968260748) (lf 114362968260748)) (lf 16577716415)) (node (node (lf 14564139157) (lf 1026920779659116598) (lf 14564139157) (lf 14564139157)) (node (lf 1387172460461588500) (lf 1117004865827602484) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1558297154224275482) (lf 8191147084731138834454) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195173)) (node (node (lf 6375596055) (lf 125353654517846) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 918839882871832640) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407277777095) (lf 1044928583044513828) (lf 131407277777095) (lf 131407277777095)) (lf 3260747)))) (node (node (node (node (lf 548875) (lf 3318163) (lf 548875) (lf 548875)) (node (lf 10625612834976808796176) (lf 1117018061242564708) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12819292319) (lf 9150566955237920948296) (lf 12819292319) (lf 12819292319)) (node (lf 136355080093924) (lf 828759099599880230) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 42334217707533) (lf 774704900767711243) (lf 42334217707533) (lf 42334217707533)) (node (lf 26940786663433) (lf 100059182432296) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933166964745) (lf 7305658325498614562824) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 8191246185913173721150) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1116987273641295883) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 8043681230626878980140) (lf 11879702695) (lf 11879702695)) (node (lf 16040845519) (lf 891813890684928012) (lf 16040845519) (lf 16040845519)) (lf 3383707)) (node (node (lf 85232590957989897410068490) (lf 1026922976333217803) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015642742935) (lf 9150449851752004452406) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177917086) (lf 7453223280784909303834) (lf 122610177917086) (lf 122610177917086)) (lf 3457325))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 11476967587) (lf 1026906483658653724) (lf 11476967587) (lf 11476967587)) (node (lf 106115557105825) (lf 8486529214475047567450) (lf 106115557105825) (lf 106115557105825)) (node (lf 129207851638955) (lf 114360349917222) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 1116978477548142599) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129204361715875) (lf 900822184887795752) (lf 129204361715875) (lf 129204361715875)) (node (lf 50033081294923) (lf 1071957875511640072) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023607) (lf 130857454665838) (lf 2023607) (lf 2023607))) (node (node (lf 1220755) (lf 5771788295) (lf 1220755) (lf 1220755)) (node (lf 3288670225) (lf 837769590141796404) (lf 3288670225) (lf 3288670225)) (node (lf 14698569923) (lf 936839991890591764) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 15944730714125) (lf 1026926277217255488) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 9150611981338590085174) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15772475619) (lf 936857584479551514) (lf 15772475619) (lf 15772475619)) (lf 3473723))) (node (node (node (lf 10000375941) (lf 3539313) (lf 10000375941) (lf 10000375941)) (node (lf 55528894308389) (lf 8412535038512355262492) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 792724801734443046) (lf 14161600707) (lf 14161600707)) (node (lf 7449960495) (lf 909828291610361904) (lf 7449960495) (lf 7449960495))) (node (node (lf 1302667) (lf 109960223064104) (lf 1302667) (lf 1302667)) (node (lf 1351104630041640972) (lf 1117002666804314152) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8634058124478226456714) (lf 6124985642184786214924) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2105581)) (node (node (lf 12416376981) (lf 136348770959412) (lf 12416376981) (lf 12416376981)) (node (lf 3691405347) (lf 981890277923356724) (lf 3691405347) (lf 3691405347)) (node (lf 5973401673) (lf 828750302432985110) (lf 5973401673) (lf 5973401673)) (lf 3277083)) (node (node (lf 846764701413228684) (lf 1053952273296474184) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107373) (lf 8412697184591615311930) (lf 12685107373) (lf 12685107373)) (node (lf 129757943210148) (lf 114359947264032) (lf 129757943210148) (lf 129757943210148)) (lf 3195205))) (node (node (node (lf 79791760605864921497911300) (lf 3391869) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540137507) (lf 8412697168098940895260) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687948871) (lf 6051207670890045292552) (lf 56630687948871) (lf 56630687948871)) (node (lf 3014704) (lf 891817192172601406) (lf 3014704) (lf 3014704))) (node (node (lf 3288604689) (lf 94561490010123) (lf 3288604689) (lf 3288604689)) (node (lf 8707655931444491223180) (lf 900814488306352172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1695823) (lf 6125012663782550487052) (lf 1695823) (lf 1695823)) (lf 140753998954686)) (node (node (lf 14564139145) (lf 1035927979182309430) (lf 14564139145) (lf 14564139145)) (node (lf 65425170161703) (lf 128649974693940) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066907) (lf 127555698081814) (lf 122610245066907) (lf 122610245066907)) (lf 3227943)) (node (node (lf 10805829783) (lf 136347495612423) (lf 10805829783) (lf 10805829783)) (node (lf 11732417495893667069982) (lf 1035933474257289280) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108608413863) (lf 936845490522554404) (lf 128108608413863) (lf 128108608413863)) (lf 3457357)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 1117019159478976523) (lf 10805813393) (lf 10805813393)) (node (lf 175926223028272) (lf 1117004865827684428) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925227) (lf 8191147093527231856678) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 85771235524636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 119852807651368) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 936842190108573704) (lf 114912455614601) (lf 114912455614601)) (node (lf 958517) (lf 114362765885508) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 100059182432267) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 9150503889449974857772) (lf 12819226795) (lf 12819226795)) (node (lf 941365585509941392) (lf 127555697999884) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260681)) (node (node (lf 120407060603027) (lf 1053944576715079738) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076653869361651925158) (lf 8486403093894271664182) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 23623090208) (lf 6494019610548032061466) (lf 23623090208) (lf 23623090208)) (lf 3309873))) (node (node (node (lf 872488965) (lf 3457387) (lf 872488965) (lf 872488965)) (node (lf 12013854883) (lf 8043555121041219354652) (lf 12013854883) (lf 12013854883)) (node (lf 7121298999747529801888) (lf 9150621013826612281444) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1062978719843958954) (lf 972891879862108198) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 253969) (lf 94567060045864) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 1053944574500093992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99740291179273090748661770) (lf 8191246156226359771144) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 206716307161204)) (node (node (lf 10537312389) (lf 119855827861556) (lf 10537312389) (lf 10537312389)) (node (lf 106114751766673) (lf 100061329932340) (lf 106114751766673) (lf 106114751766673)) (node (lf 14497235092) (lf 127555698065428) (lf 14497235092) (lf 14497235092)) (lf 3195157)) (node (node (lf 1279038238836817932) (lf 1053947874981527616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 8043645209526441345082) (lf 105016045559979) (lf 105016045559979)) (node (lf 15772442787) (lf 1044953871141240858) (lf 15772442787) (lf 15772442787)) (lf 3244351))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (node (lf 88255274378863047984037892) (lf 9150422815860589019164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1017928978064261315) (lf 792727000757698602) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 16040943847) (lf 7305766433879904206896) (lf 16040943847) (lf 16040943847))) (node (node (lf 1433735) (lf 125353386082344) (lf 1433735) (lf 1433735)) (node (lf 130304007577771) (lf 126450683002920) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 7010429357724455305228) (lf 42336231399437) (lf 42336231399437)) (lf 17249001711)) (node (node (lf 14563942551) (lf 864791188308672523) (lf 14563942551) (lf 14563942551)) (node (lf 12282388627) (lf 1116998268757737524) (lf 12282388627) (lf 12282388627)) (node (lf 16711885001) (lf 6493992586751244533782) (lf 16711885001) (lf 16711885001)) (lf 3473693)) (node (node (lf 2214846491) (lf 1026932871938015243) (lf 2214846491) (lf 2214846491)) (node (lf 12684992669) (lf 9150620990736868098106) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 127557308776480) (lf 61029808136231) (lf 61029808136231)) (lf 3211591))) (node (node (node (lf 900799099506311300) (lf 3506557) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88859811120685952352403462) (lf 9150611967044938924060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 936831194992132104) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 114362498351174) (lf 974947) (lf 974947))) (node (node (lf 14026940557) (lf 837764098019508268) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 7379517379178834346028) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 7305604284502109274124) (lf 6375989319) (lf 6375989319)) (lf 2105537)) (node (node (lf 972878684649324680) (lf 1116992771199516683) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 11437512780695877238806) (lf 1117012562409111604) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 8191246163922941165590) (lf 122060489244826) (lf 122060489244826)) (lf 3408169)) (node (node (lf 12819095707) (lf 1053962168901124186) (lf 12819095707) (lf 12819095707)) (node (lf 106115691405471) (lf 8486484164185122619456) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143297191) (lf 891813892295540772) (lf 131407143297191) (lf 131407143297191)) (lf 3424599)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 864779649745649808) (lf 1117021359777448042) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691421857) (lf 9150639015030982262860) (lf 106115691421857) (lf 106115691421857)) (node (lf 1630363545428901930) (lf 101166210383910) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 95118293082253) (lf 864776894657298443) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 136347495333928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128107132035209) (lf 936845488643506184) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121147447) (lf 936859786455629894) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 102263909990452) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 1116987273641639980) (lf 16040583343) (lf 16040583343)) (node (lf 114912656949392) (lf 8191264172823892541452) (lf 114912656949392) (lf 114912656949392)) (lf 3195149)) (node (node (lf 6862900449933387776138) (lf 900825487650652224) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 981884780365398070) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 7453250302382673575962) (lf 6913040483) (lf 6913040483)) (lf 3473717))) (node (node (node (lf 1409392645) (lf 3260783) (lf 1409392645) (lf 1409392645)) (node (lf 8338730055520019054755) (lf 900805692213329948) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 9445602264933327044768) (lf 666609718516678668) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726061) (lf 7305703380186586021930) (lf 15906726061) (lf 15906726061))) (node (node (lf 647199) (lf 9328558120) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 981890277923356712) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 999913475613114376) (lf 129206509478091) (lf 129206509478091)) (lf 136905775456441)) (node (node (lf 10256777031044682629126) (lf 125351036878859) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864788446912544912) (lf 1053942375476805684) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775721031) (lf 936859783100186644) (lf 52232775721031) (lf 52232775721031)) (lf 3211543)) (node (node (lf 103914654638235) (lf 918844284475113544) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911211163) (lf 8412616119798322495546) (lf 105015911211163) (lf 105015911211163)) (node (lf 1603345245797105732) (lf 7305658338692754096160) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3375425))) (node (node (node (lf 1122439) (lf 3424633) (lf 1122439) (lf 1122439)) (node (lf 125355869642914) (lf 900805693153017884) (lf 125355869642914) (lf 125355869642914)) (node (lf 55530505150469) (lf 13960151157) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040911055) (lf 936857585955946544) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 126450682626059) (lf 1695919) (lf 1695919)) (node (lf 130303739125901) (lf 1035947767908483112) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082829) (lf 936830095748923404) (lf 114912724082829) (lf 114912724082829)) (lf 17248936127)) (node (node (lf 12416458901) (lf 100064886964278) (lf 12416458901) (lf 12416458901)) (node (lf 1387137825643986964) (lf 1035937872303685684) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794139) (lf 828753600967917590) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 2080595991) (lf 1117004867103031372) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244527) (lf 8412616123096857378880) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777123) (lf 7969741127546529169444) (lf 131407277777123) (lf 131407277777123)) (lf 3342663))) (node (node (node (lf 352267) (lf 9060122635) (lf 352267) (lf 352267)) (node (lf 127005875364007) (lf 819749693805658152) (lf 127005875364007) (lf 127005875364007)) (node (lf 927851487757353094) (lf 936836692550352904) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 811059) (lf 118761215950936) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 918828887084204043) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 9150404810258172526636) (lf 7449485359) (lf 7449485359)) (node (lf 14027448519) (lf 828753600296828940) (lf 14027448519) (lf 14027448519)) (lf 3195139)) (node (node (lf 32437673631771) (lf 900822189115768890) (lf 32437673631771) (lf 32437673631771)) (node (lf 101717107957911) (lf 8043618185729653817398) (lf 101717107957911) (lf 101717107957911)) (node (lf 1826911) (lf 1044957169407737878) (lf 1826911) (lf 1826911)) (lf 3162411)) (node (node (lf 14966841503) (lf 1117012563684425818) (lf 14966841503) (lf 14966841503)) (node (lf 12953575599) (lf 9150620994035402981440) (lf 12953575599) (lf 12953575599)) (node (lf 9076843046387410583718) (lf 127555698196516) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342681))))) (node (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 2214830097) (lf 1053967664244621323) (lf 2214830097) (lf 2214830097)) (node (lf 12819325103) (lf 1053952271081717832) (lf 12819325103) (lf 12819325103)) (node (lf 136904835915977) (lf 127557308809252) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1663115) (lf 9060401163) (lf 1663115) (lf 1663115)) (node (lf 8486322024707295297670) (lf 981879282806915112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 7969732104954111623176) (lf 1646665) (lf 1646665)) (node (lf 2023603) (lf 127558248497246) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 1035922481355735084) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 8412580083304722071596) (lf 7449468967) (lf 7449468967)) (node (lf 16040714443) (lf 7453277316283856453644) (lf 16040714443) (lf 16040714443)) (lf 3449251)) (node (node (lf 50031738707987) (lf 102263910219834) (lf 50031738707987) (lf 50031738707987)) (node (lf 135802102669463) (lf 864791189785149494) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913148743045081579550) (lf 6272631660065350516762) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3375405))) (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 900805692213231644) (lf 2886000675) (lf 2886000675)) (node (lf 141300197744801) (lf 1117018059967332438) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407411962059) (lf 999900283486847014) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112711552835717) (lf 981870490002604060) (lf 112711552835717) (lf 112711552835717)) (node (lf 102815948431523) (lf 1026920777309929512) (lf 102815948431523) (lf 102815948431523)) (node (lf 8560262142083443769480) (lf 891813890416492552) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712130791) (lf 999917878491463768) (lf 16712130791) (lf 16712130791))) (node (node (lf 10182836931262867980292) (lf 109955995041803) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3288703017) (lf 9150611975841031946284) (lf 3288703017) (lf 3288703017)) (node (lf 1794259) (lf 936838892378947604) (lf 1794259) (lf 1794259)) (lf 3162383)) (node (node (lf 1286173) (lf 981890280943468608) (lf 1286173) (lf 1286173)) (node (lf 136352328261814) (lf 8486484158687564480566) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772459235) (lf 114361558581274) (lf 15772459235) (lf 15772459235)) (lf 3359035))) (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275619) (lf 1116978477548339228) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 999883787524096026) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 936857585553293354) (lf 1957999) (lf 1957999))) (node (node (lf 1302673) (lf 102263909990440) (lf 1302673) (lf 1302673)) (node (lf 1351106279510458404) (lf 981894675969933352) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 129207314768067) (lf 5682263784414951669772) (lf 129207314768067) (lf 129207314768067)) (lf 1153058410315055288)) (node (node (lf 819742003734659206) (lf 136347495333895) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 1116994970222805044) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 6051225692985136201750) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162395)) (node (node (lf 103914386137229) (lf 1026930675263766600) (lf 103914386137229) (lf 103914386137229)) (node (lf 846779546229620890) (lf 1026922976333447226) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1062977070778040484) (lf 127555698163744) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3522881))) (node (node (node (lf 40134926016521) (lf 3187075) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 1026906483659030556) (lf 1368103) (lf 1368103)) (node (lf 47834058006599) (lf 5460866824533992112136) (lf 47834058006599) (lf 47834058006599)) (node (lf 24696963120) (lf 999913478297468976) (lf 24696963120) (lf 24696963120))) (node (node (lf 3288473613) (lf 136347495235595) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 1117021358502264872) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062963875027697804) (lf 5682272791614206427148) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16040845503)) (node (node (lf 12416458889) (lf 1026920777309929483) (lf 12416458889) (lf 12416458889)) (node (lf 1499191) (lf 119852807929908) (lf 1499191) (lf 1499191)) (node (lf 1558297154224209946) (lf 855785094336987158) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309861)) (node (node (lf 6375858207) (lf 126452897726550) (lf 6375858207) (lf 6375858207)) (node (lf 34638576148511) (lf 9150503900445091135552) (lf 34638576148511) (lf 34638576148511)) (node (lf 131407277777063) (lf 828759099465662500) (lf 131407277777063) (lf 131407277777063)) (lf 3342667)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 10805829789) (lf 1053968763756265483) (lf 10805829789) (lf 10805829789)) (node (lf 7084410014100092207262) (lf 9150611991234194735176) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 128108541542600) (lf 7305703377987562766374) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 42334217674757) (lf 774704907143184412) (lf 42334217674757) (lf 42334217674757)) (node (lf 26940786647049) (lf 105557411659816) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 936839991085285384) (lf 48933166948361) (lf 48933166948361)) (node (lf 135255098540210) (lf 972891881472720958) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10134659219) (lf 1116987274916986924) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 8412616112101741101100) (lf 12819243183) (lf 12819243183)) (node (lf 114912858317001) (lf 909828289194442764) (lf 114912858317001) (lf 114912858317001)) (lf 3178761)) (node (node (lf 102815008792731) (lf 1026922978950807610) (lf 102815008792731) (lf 102815008792731)) (node (lf 135802505322663) (lf 900819986804178998) (lf 135802505322663) (lf 135802505322663)) (node (lf 6376071201) (lf 6272640667264605274138) (lf 6376071201) (lf 6376071201)) (lf 3522861))) (node (node (node (lf 1597587) (lf 3359083) (lf 1597587) (lf 1597587)) (node (lf 12013838499) (lf 1116978477548240924) (lf 12013838499) (lf 12013838499)) (node (lf 106115288670369) (lf 9150612001129799385178) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071986469458690250) (lf 936857585284857894) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 7527046280383705464964) (lf 1116978478555529244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167055019) (lf 102260353220648) (lf 129205167055019) (lf 129205167055019)) (node (lf 50032947060803) (lf 936853185225015304) (lf 50032947060803) (lf 50032947060803)) (lf 16577781943)) (node (node (lf 10537312403) (lf 9060401204) (lf 10537312403) (lf 10537312403)) (node (lf 4362477585) (lf 864791188308672564) (lf 4362477585) (lf 4362477585)) (node (lf 14698569875) (lf 792714902841458708) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 18143888187405) (lf 1026926274868150283) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814629402) (lf 9150620988537844842550) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 7969903251635556663322) (lf 15504007363) (lf 15504007363)) (lf 3506491))) (node (node (node (lf 11074117765) (lf 3359091) (lf 11074117765) (lf 11074117765)) (node (lf 55528088969221) (lf 9150404801462079504412) (lf 55528088969221) (lf 55528088969221)) (node (lf 15235342531) (lf 101166210785318) (lf 15235342531) (lf 15235342531)) (node (lf 7449927727) (lf 114361558761520) (lf 7449927727) (lf 7449927727))) (node (node (lf 1433739) (lf 112155286634507) (lf 1433739) (lf 1433739)) (node (lf 1351106279510409228) (lf 1117004865827602472) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8634058123378647646346) (lf 6272559594774731063308) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2105533)) (node (node (lf 14563860629) (lf 837769590141796363) (lf 14563860629) (lf 14563860629)) (node (lf 3691405331) (lf 1026926274868150324) (lf 3691405331) (lf 3691405331)) (node (lf 8120901719) (lf 7305631311597431685142) (lf 8120901719) (lf 8120901719)) (lf 3293467)) (node (node (lf 846763051944411276) (lf 1117002667811340360) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 1892455) (lf 7969885240535582031904) (lf 1892455) (lf 1892455)) (lf 3227973))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 88858040197222780681601030) (lf 8486484144393913319452) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98530627489893313900199942) (lf 6124994647185017716744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974965) (lf 127556101013566) (lf 974965) (lf 974965))) (node (node (lf 9731940489) (lf 819749693805658123) (lf 9731940489) (lf 9731940489)) (node (lf 8707709976289488486540) (lf 94563771777068) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5302214727) (lf 6272586616372495335436) (lf 5302214727) (lf 5302214727)) (lf 140753462083774)) (node (node (lf 828750302433935496) (lf 1053942375476805643) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 11437260579116744491030) (lf 136347495612468) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122610245001371) (lf 114359276175382) (lf 122610245001371) (lf 122610245001371)) (lf 3260711)) (node (node (lf 12819112095) (lf 136348502523990) (lf 12819112095) (lf 12819112095)) (node (lf 11732412989545260630046) (lf 1053947873035206720) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407143526599) (lf 7969786163542802956324) (lf 131407143526599) (lf 131407143526599)) (lf 3490125)))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1106053) (lf 1106053)) (node (lf 12953329821) (lf 1117019160754192486) (lf 12953329821) (lf 12953329821)) (node (lf 175926223028256) (lf 9150566957436944203852) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030076604459) (lf 1044931881713664038) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017446539126980612) (lf 819740903148535836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 125351036878888) (lf 32438747504683) (lf 32438747504683)) (node (lf 128106595147913) (lf 828759097586614280) (lf 128106595147913) (lf 128106595147913)) (node (lf 2023543) (lf 118761215164484) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 100064886702132) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 981879282807259180) (lf 16040452267) (lf 16040452267)) (node (lf 941365585509941392) (lf 1071957875780075532) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293449)) (node (node (lf 120409073885339) (lf 1116994971229945914) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651925142) (lf 9150485880549023481910) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520355442720) (lf 828755800259641370) (lf 193520355442720) (lf 193520355442720)) (lf 3375413))) (node (node (node (lf 1409359877) (lf 3506539) (lf 1409359877) (lf 1409359877)) (node (lf 15235080355) (lf 8412490002516081475612) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595545776) (lf 9150639028225121796196) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071985919098699946) (lf 999913477626380326) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385041) (lf 94560953106443) (lf 385041) (lf 385041)) (node (lf 8633913991695816810634) (lf 1116994970222805032) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291233317385855918090) (lf 1044943974328483848) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1693419988264583256)) (node (node (lf 47832446984211) (lf 119852807651339) (lf 47832446984211) (lf 47832446984211)) (node (lf 864788446912544912) (lf 981884780365135924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14497235092) (lf 114359141957652) (lf 14497235092) (lf 14497235092)) (lf 3227925)) (node (node (lf 1279039888305586188) (lf 1116998268757737479) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 103916399648923) (lf 9150449853951027707962) (lf 103916399648923) (lf 103916399648923)) (node (lf 8634112179769926238370) (lf 7305649331493499338784) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277119))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 864776896133988380) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336097181763) (lf 114360618754090) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407411994831) (lf 891809487940780080) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695879) (lf 125351036780555) (lf 1695879) (lf 1695879)) (node (lf 103915460059301) (lf 128649974693928) (lf 103915460059301) (lf 103915460059301)) (node (lf 182524098199620) (lf 666609715228344332) (lf 182524098199620) (lf 182524098199620)) (lf 17249001695)) (node (node (lf 12416376969) (lf 900819990092513334) (lf 12416376969) (lf 12416376969)) (node (lf 12550824099) (lf 109956934729780) (lf 12550824099) (lf 12550824099)) (node (lf 1777865) (lf 828752501456273430) (lf 1777865) (lf 1777865)) (lf 3490077)) (node (node (lf 2214846487) (lf 1035940071326973963) (lf 2214846487) (lf 2214846487)) (node (lf 864795044787617948) (lf 9150639005135377612858) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13208400242012121219142) (lf 6494001601647080685604) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227975))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (node (lf 100617059360931) (lf 9150620974244193681436) (lf 100617059360931) (lf 100617059360931)) (node (lf 127007083520195) (lf 8191029983444245594120) (lf 127007083520195) (lf 127007083520195)) (node (lf 974931) (lf 127556637884486) (lf 974931) (lf 974931))) (node (node (lf 10805715081) (lf 864785690750451723) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 819749695953223724) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 7453178237092054122508) (lf 7449731143) (lf 7449731143)) (lf 17249018049)) (node (node (lf 972878685320429704) (lf 1116992772475125814) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11437512784544503480342) (lf 1117018059967332404) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122060489179290) (lf 972891878788366358) (lf 122060489179290) (lf 122060489179290)) (lf 3424553)) (node (node (lf 14966579355) (lf 1117012562409111559) (lf 14966579355) (lf 14966579355)) (node (lf 12953575611) (lf 8634058116775067467840) (lf 12953575611) (lf 12953575611)) (node (lf 9076870068535266394310) (lf 909828290805055524) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178841)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 1335331) (lf 774704900767809564) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 1026940568519524438) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630361895557480490) (lf 891813892429758502) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 112710479126669) (lf 900805696441352220) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884478223274941366282) (lf 864791188308672552) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107668906121) (lf 7969786148149640167432) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798679) (lf 972891882009591878) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 105562176487476) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 8412697176895033917484) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1044953870201716748) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 8043492070650799079562) (lf 918839882200645643) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526455) (lf 1026920777310191670) (lf 12953526455) (lf 12953526455)) (node (lf 7181475939) (lf 936842191316533274) (lf 7181475939) (lf 7181475939)) (lf 3506485))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 1351717) (lf 85767678754844) (lf 1351717) (lf 1351717)) (node (lf 9445602263833815416992) (lf 792710508083281932) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906676941) (lf 7453277332776530870314) (lf 15906676941) (lf 15906676941))) (node (node (lf 647215) (lf 100064618266664) (lf 647215) (lf 647215)) (node (lf 26941055131685) (lf 1026926274868150312) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 127557308579848) (lf 120410282221763) (lf 120410282221763)) (lf 141303956185273)) (node (node (lf 10256777044238822162438) (lf 126452897726516) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105564995960976) (lf 1116992771199516724) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775720983) (lf 972891878654148628) (lf 52232775720983) (lf 52232775720983)) (lf 3227927)) (node (node (lf 86322065875085) (lf 109960223178824) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 8486403096093294919738) (lf 102816351084699) (lf 102816351084699)) (node (lf 1603345245797105700) (lf 7969741125347505913888) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3408193))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 1026915284114751620) (lf 8412616103305648078876) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940561512800755778) (lf 114362497802310) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16040911023) (lf 7969885249331675054128) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 126453166161960) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390243469) (lf 1053962166686400552) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 7969660049559096819724) (lf 130305886871693) (lf 130305886871693)) (lf 17248805055)) (node (node (lf 14563942549) (lf 981884783385329718) (lf 14563942549) (lf 14563942549)) (node (lf 1387172460461703204) (lf 1117002666804314164) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 52232909840411) (lf 8191102048734865047574) (lf 52232909840411) (lf 52232909840411)) (lf 3211553)) (node (node (lf 4228112411) (lf 119856096297046) (lf 4228112411) (lf 4228112411)) (node (lf 35738356244511) (lf 8486403099391829803072) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108608643271) (lf 1044926384021225508) (lf 128108608643271) (lf 128108608643271)) (lf 3162443))) (node (node (node (lf 614411) (lf 100064618266635) (lf 614411) (lf 614411)) (node (lf 819750800901554310) (lf 837764092583575592) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8486430125394151096454) (lf 6493992579054663139336) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 679987) (lf 122059750834270) (lf 679987) (lf 679987))) (node (node (lf 14027071633) (lf 94563771711499) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 9150422824656682041388) (lf 3154468903) (lf 3154468903)) (node (lf 14966989007) (lf 828755799320117260) (lf 14966989007) (lf 14966989007)) (lf 3227907)) (node (node (lf 32437539397651) (lf 900822189384204346) (lf 32437539397651) (lf 32437539397651)) (node (lf 105015777091751) (lf 8412553067204515938358) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087639) (lf 6272613645666841002010) (lf 6376087639) (lf 6376087639)) (lf 3195179)) (node (node (lf 8191210140627843104918) (lf 1035953267681312868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 9150639008433912496192) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266164902) (lf 1071957877390688292) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p32400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe188833e8e7320fc39c472b80aa030402a872b10ae1cfc7fb813aa04712c4563502180fa3eda80fc7d30e1d407642687c90f8e106280dc7490fa9406678e8600a02f018424985ed09053fe62238ff89f233e440604f7185fe3dc2809c101202540563ea87e190d21f82809c0850616037a266c08709991c9e02a80c10e4e219c387806d000a3dca7c9c0c11f2604f2268c08709a14046030830d01bd403e06580dd067540361b58770a0171a8c76b5009806a025a803c0cb067d40163898780a003400406050038ed2024a800c72b0e2601b2398c73101813ffe15e833a9ffb015409e4ffb818e036419d4ff98c2e12e27fbc36704fd1c0602a87009feb1c9c0604f739ee609c2428c86f10a21a027f9c055051600e403447938e261e4a7cfc0e9051a0be43b84f7f83a6031c06c83ed08220cfa3b8c0551f3e20343b8826f001e00147bf4f9f80aa1c5c3a18f9e9f233e4413947b7907e1eda7f8c2bd066d3e0600a80c11f021bf23c2c80d0f091f3e42b87ce9fdf08b417747dd8f761f723b4c76901813fb602782d91fd708b412d47298e5203027f4c0f3066d3e1e1158f869fcf0154071809300d63f96389871e9fc7043409d429d87560a727f0c5210afe15927ecc0d91fb13f7e03e829c9fbb03f42178fd28f5321bc3d4473b8e76219c39981289fb7015407481d7041a04ec7ca87609fb3031c19f4fd781fa0cfa7eac785101a1c8a7e9c30d067d3eb604080f305be3eb27e8c85d0f813f3e186827e9f9b1ad47e5c6cb10b621bc4364fc98f3a1de642587789f8f14742c9480190de20023dec4930a2d1e9e3d388790f7a3f1619584149e9b3d343d3485d90be2172397c72f01813f0e34a834706c11c3638687a69f830d1c1af4fbf8d220d1c1d787a710f2216435a4fbd8a02037a382c0ef0e093db606380cd1ed93ed634a83471f691dfe0608f810efd1df6433877c9f77089c2ea82749f73215c3b6471390ae1c4a7d7c059051a3eba7dbc05701823e4c0a14fb586be3cf41d74fb390f21e9a7d8c69506be3d6435a4faf806e01a238ec8690e393b5e34086cb1dae213a7d6c04f01553e8e03e8059044e3e8c14f876b1f5721a43bf4f919f221db27d4c0591f453e360ea81ab018202543b4c72710ce1c6a382c081009202aa37dc7690ee21bec382870f0fb63e323ebc72b01811c0606087270e561bec380870f0fae3e367c6806c9f4f215c3eb4fa58ee220343ed4fa3844e09c27d0c4470a8a11d27cfc069000604ea7cec04b1de93e6e0438f9989f6037a7cbcf9301813e3e7c780c09f2b215c39f4f938e7e3e4642b872a9f1f1cb4787813a8f2b1c143ca4f8d800e11c27c5c8670e753e2602b803901d23dbe03480c11ede1c3a7c3c31900c20dfc13f474d907e1d327bdcf7b0ed13e160ee813a9f07219c3b4474990d21d223e9c8670fa53e0643487288343020c0d047418e8220fc3b74f7f827601a47bec73b1ef7219c3874f7990d21cd2132c08504c93bfe0438efe9eef1c143b8483190de20c27bac0f306753dce3b880c10e0a1cba132c315056d097612e801d04c9069604181a49ee3089c13741a5822e06923c8c33101821e447b7c8670e4d3db602680aa9ed7018418c822b04fd212633287098e1221227b4c01f0062096a435c86b0d953d9e07c833a9ecb020c0d247a58aa23c92385c70b0f493cf679e87a69ec708d411b868e9ec3155430386c286bb048c11f835c9ebf027c2754f5d830606c27adc12302e13d6642d879990de1e627abc5270a651c1e42e87070f8210527aac69f08d2151a7a9c5270a693d1636585951e8a21b27a8c6a90dee0e843634f4f9e0600ca386c70d0f793d3638687bd082d3d2e20b83731e931ef43d1c8790f453d1e1958ee49e8b21bc4094f438412105a79fc2151e7d3d061008f3f8262072a79ec8790f2d3c161b0879b8d963c143cd4f3b868a09ac1b8485390a61a023ffc7ff10f21d4279cc6a50dd53cde40388190f5d3cd643c87fe8fe721e43f94f3387860f141ab82b49e631d4c797c85f0f353cb611d831705693cae18a82b29e530c4c15a4f278c7e138a792c6b30b22147642e885f1029144e28980cb0a393c8e37986c4845f08bc11683c69e430f0c1e38085045a0c5415a42d7845a0b5c1594f1f87ee0f0a774c44b1dd13c7604385030896134278dc3cd078d3c6606380cb0b193c5e0fd858c8f67219c3d94f158dea3c4e1e886d288fb018c23e4f118fb23c3e41f87409e1b11fc785c5df0bd21a3a784c0d101ae00ca783c6cb10423c1642f88709e0708bc118868e9e03018c281847c9dff14142684efd8a1a037a77dc4ff1df307c42c64ef7818a034c10e4ef580ba127403a4ef38d4a1b1a778c4ff0a353bbe19f80d904393bb602e80f900e93bae07e842f067d3ba6043850309913b9e27e849508f93b96365841510da21bc3df4ee38c863b861ea86d29dbf0f4c3694edd89623b6e2b18ed98d961ffc76bc87910d53b563118ed3862e0ada768c23305653b3e258861c9d9b1a4435a85bf1d97216c40fc86f103d3b261638ec78d961e3442588729d8b190c3694ec3896215a2760c11f033d1ade348869d0d6d3afe294852b00653af6194866c9d770d2c1ed83ac9d7308cc18982869d6f15fc29085629d6b153c2a88bd89d672fc42a68be29d630ca41634eaf84d60a42359c6910d65) (ReplayFast.packedGroup 6 0x206286bc35b21ab006c12d475f841a1d7c04950d387560fba868c05104c1433e238901f00d943360f880ff1fed432e02b854510e23c440a150c9835e024a863c2fb08260fa2862c5ad0c5d430e17d84130e5e1db41f450c181ce135402080968ed3039c26a80410ed142fe01d848b08e2407c03550bd8916123472d50bb809202b285cc64309d142de2b68ec0a16b078c1b5813aa0e318e483850b3833a068408f8572893f012c24f8074a163040419d503f8b6a40fa428c55d0b1917462e88850a15f00bc0898115090a17be2f785f30d1d42b629385788eff113c226868e8ecf01f418083ab0efd00563b38014a1570c3c20f909ca153173c24050a7a14e10b6219842d0da5429e19f834101ba02a428c50a589fa11fa270c2e309c1428e1ea82f0a14308847f98f7b04dd427e81e82c6a13b040419f508381fa420a84dc1ab0419426602f81f901bd425e21486d2a12b01ac849cfe50129424631d8634a11f3d2420a508d8b4e1712845c1f9061e107c1c0840ea1130c4419d508787560faa842c55d0319420e212833ea10307f4207507f8756077c0c4507d861e07f48124efd83fa3bf283dc44308dd41e631e82f0a0ef043c0a3504583f2017c822475f8e3a1d7a83ac50909093bf618e8efca0e7142424150718b4e18d2837c50908f93e8e01a80e31f4541b61a383aca0d70d9c2074ef581f63bd2834c03500d1419e27e847ca0cb0d7c3cc87bf0829418e2f28484a0c304f43a08274a0bf13f428a42e785ce0b94369505d9f6621aa82dc6c10b9e184282cc4230da5415e2a28142a0ab1cdc3eb505383fa16327fecffd081d4146011825aa09f0ea4207504d9e06098a825c1a7025140a67d79027806e1cd2804c7030f2d3ff618e86e89ff3037420744e189c202ba7fac63d05d50bb63e386ca85d30bb436882e89fcf18ec3694fbf8e6a01aa7ddc63d05dd3e8e0498fd5053d1cde39b81289f431b2c3e384169f3f01a47be8f849de71bcc7794f9190da205c2c8439b8fde21b21c9c3930d0e0e6a7c6cfa508e11cae030872a8ed301e43b44f7380b23dca7c4c0591f213c3634e8fbe9ddf03947c64eb380c63c3237dc05b0df521e60eb8f88853b01f414e487780fe3fe243ac4f90b0d21ce02d8fba90e313c47d0486f80f23f9a434c0fd1ddd219e75a8eb290bf018c814485780c6409a42ac1d71ff9214e0eb8f9e909701e4804484185fe3e8a41fc05104b501b602a806c80d30154034406f80aa01ba035c05500d501c602a8070831301ec0c4426f80b209ba04bc079012d026603c8098853f01f414f418b80f6062a0c6c07b031911c602d8470812701e404944b580fe12d2237c05b08dd11d602d847488e7016c239427580b209d2138c05904e109ce02c82728287015c0a1413d80ae04f209fc057027d050602b81408277015c09d44b380fe12ca25bc07f096d025603c809486c71a541b143618d2a0d821b2c69506c90d7e34a835e854701f415144b980fe12e235ac6910d691ae634886b8854301f415045c18d2617022dec6930b7916fe34985be9077217c429482b90be20aa3fac85f0fe91dde42f87769043217c410483590de21523f5c86f0fd51e2643787888dff215c37f47f990ae1fe239bc8570e6d20664338ff48df3219c37c47df90ce20ea3e4c8670fbd1f1e3e487c68f631f243d847a18f921e823c7c7c90f1d1dee3e4877a8eb31f243ac41e9903207a240bc819102d201e40c88068fdf20643f7475790321d5a417c84b106920b6425882c8fdb212c3f648239096208a381c8790e05209e43c882e901f21e441347bb8f76203a3fec7bb0ff91f463dd87d0901b20344204767901a1d9a405c83f10151fee41f87fa8ec720fc3b146fd90d21bf23e6c8690f991d9643487648d9721dc365486d90ea1b2a42ac86d0d95213e43986ca8eb721c4365468190aa1a02381c84f0d0107a63ad81e8802b1c0c00a46ff8dfe005237ec6fd00291be637c8014a0930eac0ef830107d13dc602c8f709f0b043402b8f84a0830754820501789fa405a7e7c0611f9d3f0634a8fc09ec31a9c7b04f2d810a3cb2794c0851e513cae0428f2a85af021416b4ee780c63b9a823c0ff1de1132604384c88167020405940af810202ba13fc06104fd132e04384ca899f021c267428780c20a1a141c06105050a060308280850b018414242bb810a0aea159c08505650ad604282b4856f021415b4ed1810a3b4215cc08505713b560428ed488ff018c23f414780be051a056c081015902ae04080aa81630204058407580ba01d2760c0831d81067e041819e833b020c0ce41a38106068a240c0630901120e03184829e03112c7804eed80963bb27cec0fb1f393ae60308eb8a08b0c747de47358e2221a439a8128a08718fc36944558b521152820c07b021206a40c4503f8b6600ca81ec79d0f1b212c3c64faf81d63eba81dc2fb01da104c198503987a23b1281bc64309c53f8e0ef805906d63f8a242c063090940d67ca87b48f730f341e2476d901a1ee221ec76d10ae1ed221ac43d0d9e10d23f3c7bb0fcd1d1e4338746a06701e407382c5007e024a818c2f1205f03cc19f502d810607dc812477f8efe0a8a769c0851da540ae02e804b00e915862b08ed68e5b142430040c18e5a0302814c49700e9409e08084fd01bd40960808ff789fe037a3b4c769012d)) (q (ReplayFast.packedGroup 6 0x20c7da890104fe223c478834b0d3a46ac04181831a9236441b587aa9a8f216c3cc8fc2911f46dc44742c3874a351c16191c7237623c28e8c361239b1e8443286b2a38f471c18f8431083e47328e7cfb512c547363488fcd106a1a5c42286650c8e1baa8e5c08100320214014826105e147261e89116a38f0f448e2c081010a0bbc17486412339470e2df91c190461e728dfd1bb12a146f61a28360a31f020404181ce85870e946a382c3231e25428d8c081010646b609881cea31f231c34e891d04923ec61a28fb0a2331a4448b91b1232d33ce7978fc099db12b42578f8099cf339c676836b19e5361e88c86ca8f571eac1d7496d8d3a1a644b64d858f363f02161c3a51a8e36141618d8703063ed48dd89629b0f46ec44c4cf18c761bd43694ceb8f323f02161c2bd003200a4678918f0586096c6754cf1819e0af40618081010a020c67791ad1b0e0b1419d8d948587020404182c3057e33c28ddc69d1f9946e62cf85be9f9b1a447e6518f857a464a3d5c7ab10ba1ad2455d18f115546de10b8131039146d62588618a36712c42b151b18102020c856c123039d351e4cd91ab1a8e3614459818313fa3ed60438083215936260408083039933ae0408085010633ac6c382c11b1136161e980810106085c0e64d479a8e3614474894d04923ed26a3cd8512ee033c0148083236209fc4748d47049225328d8c2bd235b0064014825a9b0b25dc06780190052243c1e891ad04fe23a44a68d8504c246be3208f149b0b0204042808305e21904506824d1a8f36141b58d46a35b0f44040808511d225347da823f049a0bc43208a0ca35703340138146a3531bd437645dd8bba1a3a8d3c6951299469642791a38e12198a8d0c08501060ec4622905ca33f213c41185bca33b00640148260a337250430d48499092213a8c7c18313e90dce34e83728e171e848c7437386e61acc3858864a333146c2735197868e3c124d5c3db0dea26aa7f2c03500d63f944255195863e19a28c9c0cf01860cea8c8c709109d463e43286b4a31b0c4c1198280a3173df409d5189861a45fa8c3c29b10d63ecc1d65185847208ec34751838d1e08ec1e3518180fa0bdc397517f84560a028bec0c70a3145ee277844708ea405425c51798202146237cc05904421be28bbc4f3088e175423a5175821a3e4a8b9c07f09e220628b8c1f5077a06728b7c0fd03de037a8b6c42f067145ae07e916983e2037a8b3c50b09054596185833aa2c70c2c1689161845a0aca8afc1ef061e1094207515da296037c04183c6a2b73f2c35b515986523b928abc66522ab1c2443051538c6e18ec264437781fe03c466e436f86de19e41bb4fd58582024c7ea8fdea2a31d343908094a29f205c436514d808a04a28a5c085062a037a8a4c63b0c61451e18c827e9f7f123c7df5145820e04346635143823a3d927c9c0571f2540168028fdea2830b0489fc2271fbd44f62d7913b8d5e1a3a89cc5cb0c7e1904059513785ee088c15f829ea26b03740658281003a01d2899c1f32263045c0a3511b8a06446a7cbc1d71f2e0502897c1f5077a0c542074341877a3caa19cc34101920ce2896cf2f0f8144ae1f88351078144a605481d0a24f16742df51258dee1b4a891c1110339448634485c4a23f03d428c511d8dee0e94363511b889611fa88cc7590369445e32086d2a22b1a5442751138652444642787090cd9443e07a80aea21b0d143d0835ea21701e403e90f2a213065c0e751078a4e14e2882c84f105e187a881c7ab1e5e3f0a880c2ab1e3528562d3862e941f130c2b949f38eae21b24f4c8130b211fc60cb85748eab1d543f88fb30de62854348886a93af04d429c49918b5616a401947f18eaa264443188170de628543f889e90a9e15f42c849918eaa1bcc50a89e912d71a6c454c54f0d651fc645489f30eaa1bcc50a896b10b61fc42a789e892d701ec4008fe113d11fc645489f313ae1d543798a150d221b3c35b896b0d5a1fc434791011322101437883c10c8e18a4507894121f1440603d807d076219e435947f180f601f41a183510fe1275e3aa86f3142a1a4403d807f0a3e3b642b448a99152283c29387550de62854348807f00f215cc26189d707370e6c26c49b38a4e15ca454c7550de6285434886f5136601ec03f807d10da21ac3ab882721c6187c454867d0762264487fc19721fb149c2ba50fb8d0a15ca87cc07f00fa18727e8cfd1082d43de0988534a1e70ca416550ef8c8643861e686d2928320bc4274909855618c23f8c3b113211d563f890f3136643bc4c887550da523760b281ca8eab01e403e90e1079a1d5448489410f1a0b3412488dca1df43bc03d807d21ed43ce03d807d21e626444a090f58d2a43d287bc94121eb21ac1a38fb3076143ce3f890f187961b4a877c695128143b615583c0a1d30e6c8744a01868e0ec241bc22d05691fc641b87f121d2275c31d863f141e439450050e980fe01e426c47f180fe01f43f687f1140218e4507861f0ce2213a3f8c7f10f1e01e403e90e5141e18f48748908a1cb01fc03e90da906f01fc03c8837105e1fbc872863f140243ae349884ea1d30b3412588dca1cf3f2c35950e589b2275a871c07b00f2437a870c07b00f20f3c45490df841206ca86ecfe11006217435950db8b3e187a3edc0590fb63e9c7bb87d7001609c286cc07f09e6) (ReplayFast.packedGroup 6 0x35406280170046182484e82611ae214646b28d590076110c26980eb1fe6330e38887cd08c132d61d291e2916b478c1d2806100c632842a08e331d42156463b91e301aa034c1d18cb5117e0dac746840f0d4a1bcc37491d91cc2232406b80d5018a15344668f610a321984194863b21c222d265ac06100c638cc06a828d213a398263bc06300be01746618c770a8232d2650d1e300c21a9437986ed194238dc8558e1511a20e9419589a0994323448f18ca1074a0354062828d05160cfc35285590de61b0c00b80231cce37c48d5860904c1328635285590de61b0c37691e300ba32f48d590ab0c0e328446889e7065609ac4d083a112b1478e2ac8ef2a3c3017c03180d7018a146c7538d791d4212342a089bea3bf279c4ac826b11a147761448ca2a2530f5489451db832e072a1f0c6f907c220628ecc0d5018a0cfa8ebc3f723ab0f2c21d51d38b1a1bb28e7c06100be10141a8839c9bcf0a341458de6a38f255c13589ca87c30f841b851bf80c601848dbc5a50bf93d567aa85910fe620428d5c0d7018a146a8d3c06100be0fec1c950c783b2431a8d0c2f91ee51bee37d82709e9707740ef8f4aa2570aec15a835122330f341e14fd5888612242374e418442386618382709c233c2423f4e098a1611fa6fbc5ad0c6d378e2f6917e9b171ab43754d8585fa039c3eb4ced8ada3d92390cf6304fd06261d582c10e420624001800f19d91c863a7874d0f0a1c8414e80050125358e1e786d29a93157c0c64cfb80fa01ec64a83bd18f533b617b8fd499cf07740868142988f114c3474a1185fe09d2501c11b028d264e0778074931f07340e881111ec9261e427882f0c3125de417880492e3209c3cb496d82f60eba4b4c3cb2255258e42d881f0b7925462b281b38ffe06ca4a1c6ab0dd124762aa8532922f19f41b1490f8b3e16f2480c6ad07f646a247ac45b0b7923a60f7914a91bf16944f548d98c92168c30c489587aa190c05482ee852f0b0c14b88d90dee1a9444a48d981161bdc8e448c78d2a361245ecc8b1c3a122c70f48958cce1b1c444c5550c1d0a5e067829701160f4416180d1010e020404288890c1a41c4320866105de0bc418f823f112922667058e210c2e38aa44ac0cf005209fc44a8a1712ee23a450e826b0c9238aa44ac96d0d6a216c43087990ef23f0448b89431d5e22f2444c08b07a20b0c0438081010a2264444889520e218f431a88d905de0bc4319859b063e08fc3238665116616fa44ac8df01a2033c47186610c923a22444c96d01160f4416180d1019e021c04288891c8a39ec35a885b103e22543308a110c2e3a2244ac08701020214838863d0c6a280c178859b047e16fa444c0cf005209fc04583d10586034444a8889118e1982444c0cf005209fc44a88891d11231e444808701020214838863d12d20bbc178831f047e199489388b39042211a444c087010a191c324888912e12266067802904fe0b0c50b897711d222561358e28911318f431946678dee1b1214bc08b07a20b0c0438081010a247414b82e905e20c7c31e8641118e26544c7859f049a16fc6fb8de3103e185c14cc8450ccd0a5e4a882972376266a14bc2c3052e263c06880c300561bdc4c382990c12180c4bf851b08fa264c2348e7485331a943624297803200a42dc8260811b1d6c797835e8117022c04691bf1335098e3488fca811f15f42ca408d8116254416186f712021a94362808d132623d406880cf0186021c04288c70676023c193826b1c2241c470489950cc2185c70c408f931e23d406780c3003200a4463833b04be0c9c125826b1bad023647a80d1019e030c00c80290c0e180c463833b0a36263c12f8327049637b2045c8990696022c1618087010a258c4878fb513fa22cc4ee808d112a2872046c08b12c60b0c44c834b116627747da89fd121e2224043808100ee00640428029010641c4506894d04c609446c58cfb1bee378c0c28187011e023414b829919d922ce0438081116628744fac63b09d122ce48791a705363ed44fe884f230e46843c683d90dea060c45983d30da610dc31f831f129a283412882c693d718142e249e58d42168c76b495d8dee25724efc59d0d263b5a4e9c6610dd126ae04380830aed258e35286f7058625762ac86c69203033c455c02904fd22668e78081010622ac8db889891e3453c2c948ab8306157406880cd010616344ae8fe10afe201c623886c912b0a6c2588e4087cf1bd4821408b8102020c8db808b07ce1a4441a885b0d961e8444a48a989623ada44ac8950d3a3f0c359888f82461eae2a5853a87cf22641e9911881171a44045886b1f6a3cd44b181831fc22572045c691106a216c36587b106963ed404583af03061adc2a789de81173ed4348883510b61a74045818307cd022e7da8691106a216c34e808b07cf22a44ef408b87b23ed48d582c30f56022c348886b1e6a034406780cd010e0204042802901063f842c686f50dda1a0c3558635050e18ec673809113a5022e348808b10d63cd40d38fb507ce27d44558fe113d50f9e435882706960344066829b0b3e461c8d0861b07b2060c32389ab07cb1634377408b8d3a1a44043808100ee0214041886d106a205c42d86b30a9e022c4f5907113c9022e1a5829b230e365c6b18cff1c820f9c1f2808b035645d427885948f570b0c06780810052))) (q (q (ReplayFast.packedGroup 6 0x5ac22b47238652106222bce9f091e3a4a0e2c1c50da50fa68f7842900c6346c6e28d731b860fa48fc82e3212d0fa6031805f1a9e041c0308dbd006e33e407183e908ae1c7c04982bd20a236dc39a8ff288af0fa4031805f1a9e041c01b873687d3018c67c80e300be353c08380611b7a00dc06a80d3018a00840d38cf5033a0ea43918dc903c60c141b590b5201a1d0c145876d1b6e0fa42088337057a0b4422b8dc08e470084069819d075203540628063083e45c46e08ff108af01840318dbd044e0bfc071807900a63f7c3c087850dfe1c8c42584571b9535ce214806300be346c6a7810700c236f48f780d300423ebc17c870f0efa3e2c85a8dc91ae6069c6e88cf919ea45c40ce8dc1075245026e8c42923de346c0318dc51ae6069c02f8d4f020e048c0308dbd1f5e1c3c7c590b51b921c5c3ca87110eca3e0c17c828d01d600dc24380c5002e02ac05682bd0c860cc42088dd100c2018c6de805d00be380c6db82d91b8205c482d8fa89c070af406a80d30442428412a827106ce16e42e7840f0c160f346d6c6f30da535ce031805f1a9e041c03090291b79346e8f68d1b1c0647bc214806300c2017c7178d731cba36b47d74e039a3647b48f7842900c6018402f8e751c5e35cc08391d90822107c8f88fda9b5b041c8134d1ba3da47bc21480e901a60314031806100be008400b81a7035e06a47178d731a3636b40eb80ab033a0af41d48e3d1f5a0b4c7018e471fe6088417f90049c7b0084069819d0752017c0318d7300c238bc72e8e3d1f5e0a34806870f1d161df48b8913f1c8d38f6031802105f20c1417f8e5522e238f290ac05f00ba05ba909c28b1bd1414600b9050a41b06bc906521180fa089c37e520d81ca0252905c54b1ea548263428534a3df121c06b80c50a3647ba8bac5c5110f1a2429c4429890e035c062851b085201746548429110d35a602e8c7c9a5f017465f48879a5e221a2ffc05f00ba31d2214d1ed0bfe10a40318e7502ca34ea69cc36b10a534be0b284289a570b1404b4d218b4a17122ffc48701ae031403191750bfe121c214848b1a4201840b28d2b1a721b048ff920d1a5d348602f8d6902ca34828ffd1c7212f4764218c431212d39f61e7819e9ba71e841b24d778d361aca214c5ff085247b473e92091aee374c02e815d23fd47be031805d196535de031805f1aee47bc9088d731cba14fc905521180c63a7a6bbc06100be123471a8d77241a39927acc6b51eb20d82907c0eb051a0be440c8f930e1e000c034520d8a8a482e14688d0885310a48f6920980c6221c69d848d1a7d221e02e8c6a8853221c8f684291cf947fe2c78c7c885310a48ec4887890e035c06288870a3639f603191ff1cea123473e506580ba3a3c65f48878bfe221c21891d8910f1b4c0ae888723b13a3e2468ea8910f121c8d5805d083e482c4438dd3074a471c9044dd380ba32ea443c4f500c2017c029848d1ba638d46bb8e8f01d215144439064a417121c8d580631d460e948e35209891a32fa903c2271ee548168e085c0a4070bfc7d45201851642828ffc05d195147f614491a0a3f71c2c8de51f981aa031419d51f7832e0d441e151cf8d5a473a8e6d1cd1f8547d63238662a3e719e41b051f186d63a2a8f7c06300c238ba8f6c48723553c8e359870310b117fe24380d7018a01742ff8f230a3631aa8f5c7d91f4e3c3c3eb8009027947a613588e49e4704dc79185ff090e035c062805d23d2146c65451e982ca17fc8f3c05d01ae0314243851b197547962d285c6a3bb477464948af915e08244dc51e18c2618442d285caa38f035406286130c820cea777c07b1ddd17fe8e385ff02ca42fa8efc7e10ed5476e182900c8bff17fc246848b090e035c062851b1d2d17fe09b8f23090e035c06280630a363a7a2fdc5ff0d0617ea8e3c48701ae031403191c70a3634ea8e3c487091646ac69b50bf890e018c8d590bea2eb146c85fce751b03122c7384cf599ea36040d68cf899eb06bc0d48cf4a0cb0dac1828f969e4715442a689ee9d4f190c05484ea9d4b111c2594ea183ba45d274dc85b1d1b1e641af4d479a8e1ae2734c2510b81399e0098005219d39863528f229c6f0f3c8ed4e3388c61f3438843a18d520e843334e15a22e09826f8c6a50d8537b61d28ef29bb71aa41d186f30d8d35f61a290649af70cac20c4d538a82354a6bcc443217d35d648f824d135932166ed828f1c1d04de2ac8c85026d35c6293858c990b035c0698c7f9eae16324ffc54d11a109b64ff8c7f0c0609b263fc54d23bd27fe63f826d802e008c13080d5018a018c02f833f13fe0a2c1468de91aaa37b42a0826d23bd31fe3018609238d27fe06280d5067e017400b802304c227fc63f8c8504da35c4135832b136135c6195895293ff01741448c9d04da35c4126896504d627fa6b8c91304d624fa6b2c2890516327a6afd1271ab347041af4cc388861182650c443198531de1ec839c916b035c06286090a3509b606b80c50c0e146a09bd1e3074a156403188b51d4a018471d805f1af63a9c6508c7723c6035402983a31ab221ec45f8139026e357c35286f30d8647643038e6911b63a6c17c80eb04da11b4235803b1f01357e2ac8ca123c231da6acc28d213a39a245ac559194231dc02f88b51af232d48f0805f18ee35f402f80631aea12340308d5f01ae) (ReplayFast.packedGroup 6 0x15da4cfc197130315d434683c6928b01ec03e8a009283143418b80de9257048c29c42c98d961d64871429985920a62493c687078123f612882cc919f233c48286391215233e320863d140d0b26164869521d120e630186c50bf20c641bf85c90f0f08ac13f461d8d2a2502164c6950d9a01fc03c807d0f0e18e4320863f13b223f44a0861d11b2187c32387550cfa1aac37582c90fd33b1c16542c987b20ca44cf918705911e1e3c386950d9a01e403e89d50c8618ec4828a071d8e0b2c19489af128201ec03f807d0c3a236430f86470eaa19f443586ab1f661bac1d883f713191e1e3f487870c7a190c4ec90e50b3e20cc41083b3119d1fa603e807904a20b343c786950d951e1e47e863b121643942cf883310420ecc45b45c186a20e521d9c24d0b7d0b261fb898085330a641d9892b0c860b221d9c3b3127a0a6403f807909b21fa441390e5128a18f416443b385321904164c8ed064e22ea14cc6cd11760a644a582c9128a18f431c863b1c7e23b449e892b0f16092c41091270b821e1c3aa42c9876620e43c7892705921d52493c3b310622114324866485930ecc41988210532252c36682c911da1904321893d1256167c2de878788b63d8449342c98532252c45d807900fa1e1c1648e610496180c49e43b38532252c03f88d921ca1d5449e86030c8239843c388ec853322ec366807b00fe01f46f08deb0532191c74589150d3a1ad442d87890f5238fc4a286490c3e1d5433e86ab0dd60f641fb83b3123538fe03c807d1ccd0a6603f807900fa0a64332861d11da21144a287890c7238fa745c6cd1b15399e31e863911da38fe49e824b059137ae419885d1c7e1ad434e89149bc337844a28deb1066217435a869b126137ae03f807900fa439430f893d0cea190435a8e6711d91e1e03f807900fa37ac4a582cb0f161e1c42e88270d6a19d430f4e6790b639963c482ca9cab0fdc3754e3f8d9a20c442286650c8e362e1fd8d8a9bd71b3403f807900fa0e9449082cb1c7e1e1c3c688270f86236420a875507b21a9c3754de1917601fc03e863d0c720ce4476893d04ba092c6f086251bd538fe03f807900fa191c14c88ed05961e1c413861d128a188c31083391c7d0a66320863d127a251487288310531391e12591269c7b0c341424e35805a006c1304e2f86f60a0a716c22b050538662d386390b8d380e8a986309ba319b48aa86b887331a341cc4dcd9efa01aa6e4c2bf2075370628383170c56198237dce670df528461138a109b7b03e419f4db7997e3a3c7514d6f91661992676c11f19d935a6110830504dd34be07790ba9a3708b412f4cfb83ee448a660c5b1006532be2f28e08992b08cc7944c85823e15c47b24c7b83ea0e048984a37990a0a349094a2d8c7616cc260862e943f287c5168a31049a28da516c2490496290a50fca1f145a09445104c6985560baa4b1c21707a61bd421c488b8d061a247b18883861a0a02440c7650ed521f634c859d10f921fe1a28ed690fb258c35a45ff8baa38621f4cfcb0d7109b613683e923da17fa22bc1af08ad21ee38780688bff017c2ff848b1add21560dd80ac8ec315d4268475f844247f239bc7070d71119e8a78598885315bc0cf42d7876a0b5a211c1d701da3e4a136d1ed07d2215402e875f193a09b439b84291b8231a443d8d1b05f205ac6b480ed03ae041c069805d0042108c85a836b0e863e543b68761218e08341d481a70352067463d442380ba32c402284431a5e1b040b58d6903ae346c083848700a632bc441839f0846184c30885a5192a0834233805d195e01ec4458cfb10fe21f47868880992b031400b81a701560b9c89c488383ae041c02e80531106119c1068dc91b7a3254908872890f7017442a875f07d23274136873702d635a4209887b09ee13d46608db7195d21ee02e88550ebe0fa464e826d0e6e21ec2144dcb9fbe1e148c04dc386ce44ba43dc16b1ad2104c68d82f901da075c083805d00a632c46578443008a21ec3949211192a370c6e4c05d0042069c0d4917118f521ee195887a9b87041c82a4dc187d2215468d805d0ebe327417c826d0e6e05ac6b480ed03ae10a4083805300f200f40d78467041a104c65790551b7b017427b84f5198236de3738cbc88cf1d843ae8f951032119c09e475f90aa09b439b816b0852121c02e91ed1ad234bc0eb86c1238e47e48ec91e1057a104416f8c69007a06bc072875e9ae73c4423a4d1b80c201746474855a3da0fa4245842904da1cdc0b580611a3621547164d4f89163a6242ac48b1d32075c07484870916041c02986c123fe39647d7828d05f21c3c389887b0fae3e2c23388549a37122c6e64cf9925e11a449f426d885209b41f48037020e1cdc09180d3018a017c02e8cf91a36151439a873d13de05c47bc83a52096087268dc3e919f2121c136848d0852041c39b812300c2017c02e813702e208042cb881b0f8e47b48328e351a3626e48ff8e651f5e1c3c7c590b5082d346e0308e35085e399414688e499f310a413683e9091a048c02f805d0d7205c4431820113ff205c2cc426d87d2018402e91e70a8247b48328c8f0aa21cdc4f783a5074609b44ff4cf58832166440b87c49097048c29d4737a17e01748f68ca882eb017c0ba473583ca151409e43e987d2018c24391ab1ce9115e162809287d30fa48f7806323da)) (q (ReplayFast.packedGroup 6 0x1a349708131257614ec2a58f3f02f64bd279fc131079e073c9478f3f003a02ba97ac6890d0a147c34a92d917160d1441a875b10d61efc7978f3506be08fc2e586cd0dda0f649798bff25ea2fe2979c41525e64bd41948b24a5eb3b0c7f08c14a5e70ca45954b8b97522e8c5cd8bb1170f15fc76e4b8597122e145c38b8b25e312c496a4af78d2a48e4772869b06522bda96cc69507d13c86346868925c20f3c31f849f8b96127c7905221a44213a224fc63f0a524b4c24f84d11e4e13a436ac0f50a35127e098853b22664b0437986890c7e17142e5868525ba032c36a849f25b213a2970c3cf06a2101435692b70782063c97882b525c24612978c40506a20f0406e83170b1a47ba977c527253d4bb618582b49e671bd41fb8f33078a4bae18b86eaa5d30d4420286ad25220e72973c54b254142de346868507820f0c0fb858d01ba143485b86cd0dd54b963468689079e18fc96085cb0dbe3c841e081f7216e4b8e06e858ca5c31a3434283cf080a0f0464a839d0b82056c95052df8782399c34752dd8dea0fdc37652db90d63cd476146d58c7e04c429c86890b8a172c294853b25821bd436a84d12266032c27d849f09d64b660dd922ea5af0d5c2d5868ea5ab15fc4f48eb6a5a704c4968c5570a754b3e10c843aa4e304c4938520d8a3e19fc90652cd82f60f0a93bc3f124ed4b2e124835ea593147c29952c78bfa17e4962c50b08f94b0e31f88dea58318fc6b152bf82464742906d20d0a714af6781825a8f830f3c3c587c1082a10641ec82010782074414a808905954aee2ac92a0a15b1a543ad884f1e5e1e341b182cd011242b236ac35123de48ec28386d508a2134295cc17b256f0d4420283c2a56b0d4420283c0a567092492852b18d3a48e2957c835255b1efc20c52ab8c8e1992954c09109b149ae28392598de649626e0c3cb1b821bd49354e8d9d9a216c33e8e8ca54f19e46ac52a5809a02aa951c3d90e0d4a86098853a922f3cbc48b529f826214e294ec25122194a6e35792998b621a3a94bc251049a2a2a94ac04d01e602aa949ceb7184d4a4664a83c0a51f0f1c1e1831505694a36711828d19514a2e1288a86a49f1a2492752898d22439a8f9c6910eb63cbc29985390a96048c8f99238a50f1a2c1e052859e5e4a0e4958362a503048c8de51c3a3860d92200c35108020f0293fc5570a6949f6293927b80a214e2886c695221949e67979250a16f42dc15a5277873e1702383c7070d69496e18f925aa4eb0c946be5273849a35f2540c251049a2a02487cf07121d49c610b81d0a16f16ac85b526f8f4249ba791c3451e4549be33c835ea4db33642a28ce0811b1a54046526b87ee249a934c01d1f9d499e4078858a4cb167434c8ecca4c70d143508702a4c347041b2525f8ae21a3a74dce9b0d6d497664a85c0a4b7080420c52598d4a1ba292bc6990d69495602780b2a4a70944928c34506bd267e1e7899e988f11446234dd39ba61b2a927c6470bed443688686caa49b141c06f524b87960d441f883c2a4931a142ba5247809e02b2922c3452481490e1048fa092e325c430f5241847e0d7a91fc6871d1d48f627d84caa477101435686eca4731a54873523786a244f291ac44b0a06132a493c9270dd948ce78d9231878207d40cf522f874e05ba916c59f24573c1c2df4e9b868a3a6a4c3c59f130d48a627d85330a52149c268522789f6146a912c0cb09a1488e7e18361068a2dfa910c4d109f613aa36ac5070daa311c268521f805e1342892c3d1224948762a58532a4371a443498b76a43308242cc52178de6409a8f0c26d139d2676136899c8b9b47842e652138d221a544a44faf8d363eba8f3c0d901b6479a4f4c80113d148460bd8a00a41b048c1b051ff8a22037a8fec20f01bd47be20291eea3e31bd437451ef8d5a1bc28cbc6ab0b4a18024eac695232d19ce4ea86710ce6187c4bb856893ab21ac8828f3513a947b63558600a3cf0aec01884d0a0130d1480491bca3b307cc08b819ea38f03fc28d51ab9d361ae26e0c3f71b81461e42d86b8a30320d43ad885b1e5e47cc35a516f841206da8a9c59d233d453e3018d20a28320c44228662a27f167c1d951399e5e0d92898d1bd225b44b420c48119e6a2042869c3651e5e200a865c01f04c143260f5843a9b831bd46e0451d8b32147435c50bf94023cf47e050bb88d2175a85bc22d0b9542d630085f90c0e11f2857cfd10d6d428612c85caa0cb07ac06f4f9780ae3e5a82dc26d124941461959110a0970c2c19f489f84da227a7f8c6931fe140ee10481b0a05308cc18982ba9b831bbc37686ab1b81409e35286eca00b07ac10e4ff18b3e44127d7c54f21cd3eb6104846683130bec0c44fa983f6051a3b3c1df0ecd115e07684569b0b01e46c24f7d83ca432a79cc30121a53cb628590ae98d318f46344d2b807e34aa6a4c1e11a913ca6080905e9e3f0c3c8b74ed7807a432214ec301053921de277887690eb079c43a4873860621ca438c05b10e121be01a886e9c5f08d4717442983ee10a2768c03d241925761d2895c89c303d4270485f81f2217a747c3cb1e3d362e37a8d8a942b18e450a4ced83ee33b2445c5e111150b5e18a82d69be31bcc6f849938092264a745c1f7216d399e3148f2c9c7f1bcc79c4deb86263b426f0d107099927662ea86fa93ab19ec2b449af832e) (q (ReplayFast.packedGroup 6 0xdcc33d92bb16ee1a541e78f7515ee05ec0cb9371185d3dd61b9867b2576309c7ba868d06e619ec95d8b7720160d0c78281230a6a152c34a886b1e6a30bc2bf8fe111e205ec100936c9eeb19ec95d8373164e402c6178b77079e3dd28adc12325f93dd634a886b1e6a4dac7ba8c26a0170dcc33d92bb16ee149c9bd83432015439e34e86b4a1bb152c87b50ada6be42b25cec54f173942b637a90ac92ef18644bb8566a15b0f3c1fb8af725ba4c7c375500ba01614e233dc67b213f1a3494f500b82463c126dcd2a70b7d33062d78cc08f83065c1e1467b8cf636e42a8854f0f82402c9698b0aa017152c34982510eb63cbc42583649eeb4b347f04db9a6ce19ea5c5d3591fc12cf634d8e8f02f643723e0d2e70f8219ec34983cf1b7221b4403915b167a2e2c5b64db98f8236e42cf8693079e4adc20292b525d21ab40bd929102620a540ad85350a3e4da26dcc67b215e439a3e0c7c1079e101497486ad02624a440ad853a8f831f0433d937b26ee36e458b854f247136e69b3854f253a2e723e0c67b25764dec91f93668cff15f4980467b8cf60f3c37a83f70262085c7ba81d08cf71f0433d927502f64aec1e78db90aba1a4c4358f351fc22fc4973867e9b731a4c5b7886d100e2e2e95c8fe08cf71f0495d909f0cf605ec805467b8aba1a4c33d90ad04a22c742908b8a8cf719ec2cf8db9185542b62ae86930eb649e49b1500ba5761f0484f8693079e0f1c14a90ad0b3e48b41288afd20162c72856cb2b215a2ec284fd2bb0d262bcc8898b548f831f0495d937b164a0f3c8c182511d1e1bd41fb92f707822ea41a28217213d1f0609887c0a3074aec9bd8b748f83460c95d9275032e2dd45928c3317f22b842cf83250f8220841d95275879e4ada8c1d2bb2306065c5ba8b2518662fe45708ba918464de42cf8325250a1f028c1d2bb079e0f0c8c183d916ea2c945fc8ae117524de493a537b832e460a9bcd28b16e9460e1e783c30a4e43fc3729182a6ef1a6c34e8b9ca6eb3cd42b3509f852a0ef421d831f213e0d7a9b9d2b116d14dc676c936f9fc2309a9b6c3cf03954dae5fd83d91dca0c94571536990da21ac40388270aca4cdc30d4ecb9d961ae299bc57d0c8e1bc26e5c2f71b953c8e34e8f229c030a54323861a9b731a4c5c5859f266e30ca5c5c75b10da20ec4038fe1175119fe95d8373079e0d4420286ad256e4ba46dc929102f6056c5c5825d0672094433f8e00a6cf1a4c1f453658d663b2e76591b8a1cf1a4c873536397464cdc5d452cfa59e037a9b0c4ff0b194d7e1e7819715ed4a461a892910b8135be1958d6f23714d76412881f0f8e211420a9319a632199299ac6f3204e4cd42c6535b9042449a942c3450d2620ec28f9284a517093494550ad84a20d14856483b868a1a8c41d532d84a24cb29acc17b03954d5e1958664a6a74d4c42653558f7e1c8a9a9c7c70e454d4609885590a694d3e2cf861aa68f2a3c1948a7aa51f09349a35183a3064a3a9a6c3a30d8d1fa619487e8a6970ca49a4c69522214d1e92891c123714d161288d599ab246e29a1c75b1e5e20849a0c35f0cfa16fa80ed01d0cd94cfe459866ca67b20d41ec8845255638fa99dc5a30d42192499cc26b0bb14cde76c8fe0a66b1bcc71f850d204d4cce282858ca663141c62384d0a3ff143c8ff532f92ee1862996c3451abd402e1a2852120154cae3bf8484a45b1a4c91653298ab618246f853278e121f0a41cc5a510714c96323857d24b14c8e06e831707c94c861958dd0a63f063c98ec50d0b190f9637a83e4a6370ca49868ee52633191c1ec8e3ea62f0cac5805155a2aa19b298ac329064e2af24f4c9e90ac54c4e193866ca6230c9c332530f9ef21f52986c32910914c2e79a8564a61315f409b530787b2485a543c32b150d49061a19240a60b0ca433248dd82d62372421c80f10852bde1fb8af6a607141426553018c8e1ba297fc24915c14bf61a28f048f03088c37f87811fbd4bb611692eca5f716942e452f98396073c07880aea5ef25a464a86ad24ed461e2a89186a277169489d52f58c7e007c0529220a5e70c9c16352e5868a1a741b851998102021c06180d123314b8635683a6a5832e141e04f5f81fe3d7a935c5591be149762a78b56a47f2dd42a78b6686e74aec1b951219fc215fc4f4449f8a0a49aa1b9d2ef093e0dcc973912125c20dcc8579288a2432dec5ba8b6525e22dba85bc5a30c92186a857c69d0d362cd224fd29f0c7e4b841e786890d1a4b9424f50558a661b348904f75878210ec1858f749e7f1a441f44f3387860f140428b849e43020c04283c49d6b143477c4db9880a1ab497483c102a649725c5cb251fc22c725c2c35706b200ca33fcdb9082637ba1b9d2ef25760dcc91f867e95ef0f141e180850d0e3cca1b9d23f1e4215f497083cf0a3e1a3485b83d903fa1b7c1fb858d0da613b41b98af725a63ad45c24af78d2a2ffc5fc8edd17cd0dce14c81310a76152c5c58f050d2a069c79f817b06e61b2c43587c71e6a4bca1b9caf70d3a1adc1b990af10b621644328057020e082c10287990f461f1c9288371082a010c17c905497171a541a28af7171548fe79083cf25821b7c85b929e9e433c8494f467fa5c219fa8f9d23f25b919fe29c81231e0a1a5433f834523e62e2a782c6951e092e1634a915b17093c86790868525ba) (ReplayFast.packedGroup 6 0x4a6031805f1ace151473640538d5a1aac34b86b310c6205c7ad93b9130621643f987a310b61e64136927f20b6255c4e58885068a49448e881290272014c43188170416165a09cc20502720f8c7a581e88253041c292854880a7010c136806300c2017402981290e661ce438a806b07c2151c64685230df10f86236846b07c149fe34b86b310c6205c7ad93b90d0a4f7493f8890a7bb1a5c7ad868506de1acc431881727724afe02f805d0aae43dc77b889702e20d1495f4f5b86de1a5c342805f00ba247c4a9899d068a155c87b8ef71eb647424c1c6ad0d2e1acc42d87990d0a24bc4c18958a7b7065c1e783c2a7b313dc1108f8ca50309b44df4f258aae0d1495f8f52931318ac2654925887608042c9436fa7b224941b789889c77060c7f049898d2e3c92416c0d701aa18f4330436f86de4f644c486970a9e1acc42d857f0afa38ec416868501a600842ba929f033920b613687990d0a20b44e18fc30aae048c29b4e3b84da1a14069802123e638ec0cf89c324ff04c493f4e3b8d0a37042b949898d5a1a5c3428959124a1acc42d8799130709b44df8557250214da492c685243920b64c1857f1311176e1a383ae86eb035c06a86210cc10dbe497892527b215f437a854f0d2e1acc4308859105a1e8c2ed93dd0d5a244c355893f0d2e0dd41b7867d07b21bbc32385d88bb71a5c355893f0d5a244c2be854527b6153c35988590f46218441685db07b20fdc48c8cf986960dc22edc6f50dde191c2ed4925a7b224bc2a7806300c24f744928e310aae416a492c6ab19f2249449793d90a9e4f7406b80d300c2155c63f8e3aa7bb1ab448986ab127e4f6e13588b8a7b31a9413689cf0d0a4f5e2ab8532a7ab155c7ab520d8f320d1c9068702994f322c2ea8ca6a7a70d2c1ed8370a69f4d3c11f829505d54eb6031806100be1abc9d6868b073943b61e690eca63f16940318061263d4f4648482ab250d242631e8908a6f317d49bc4457807a115a79cc1df1e714f3e05490b8a79b190c85053cb8c7e172a634c3cd18d134ae0738d2a9e53124c7944ed781ca3b5a813c6f3204d486e34a921a90ff1a5443f4f7f86123dfa7c7c0571f1d3d2e0ea8f4aa187076486150a781ea429a8f5c05723d520e635388389f1b17547c685fea793075c9c7512da25a3f0a9e3c69310694f1619a833301bd409e35286e9063a409a9e1c6ab0cbe1baa8aad1550d694f0607f8fbc9e633d747988fc2a77f1bac18b867b078a04740cf4fd19fa21ad225dc4bb0ae54ef6188916aa7770ffc1fe80dea77308242c953b78c6237ac30053b5a72a0cea9d9c081010e13a2090c6850d0e0482077c0ef015d06260738188a7631a2c3418396a75f1d2438853ad8d5e17f29c1cb8527054eae293852b1ec94e0e75f93830065045608a81cea753065409581cea74f0d547b253a583de07229d1c03303263cca63bcc770e0d4e866768534858f0a6c163539f8a5214e29cec29520d94e6e0418085078d4e6636781d0a72f07f41e152a7832a4a9a9cac30b062218c29c9c29b07594e460fa8f64a1ab00b486a538f820e04f29c6c31505754e2e9bb8af2853f185c14f538988a213229c3c6890b953a8618c82809cbb15147504e59897e138a64ecc9d1cb2122c72e4f098a5e06547849385a60615e2784c5730aea132c0ca8f08832306442ba5383a6da04bc1e78193024205540e5535f8d5e32dc3474de7806e01aa640d35f1902379c6ec538184920a429bfc2491f814df608d868ea6ef2d1c14d8b7a996f0d4c65b535fa6ee4d7a65bc3550065145627f851498f331e42a28cb6a6f709b4466537986360a02907c059241d4dde147828919154dce6558e5326e30a34714536d9d7e00cc0978534a6d707440e7820f1ec94da605484e6a6c71a341ca535f9c1a379c64b411382260454347531f8c061a9c2fe52f78a6a05ac0e851fd842a47f2975c1cd02be073a974c3a307291d9e113876698b7316c88852b9813a0732953c52f0ae926061ed8d7c804b0f542d3863d055618c4012819713021b9c1e240258b4e18f415586310c6a141c97b84c908a2171497585cb004a00c495c8ee92562021c25583d50cb6195495392e904fe02741a182ef063e36f48bc80fd047e1b4c0e681d10de605ec09183a70c2212842a5931f26be0d8c3ce87970ef23cd42b4852117462b647578c28a6bf44845b7531f95c22ea4618826b1c454c2e1958848a6032d541958a9ca5ef4ac42d3863d055618d4043863107aa02a4850889509820bc41888257067e031407e803303260732975c2ab07aa4ad295cc63d0b4e0aac31a86310a0e132495886b10b8a0094774864707aa4ae4064809d05de0c7c8bc8dbd0caa1844250854b22ae1ae2974c3c1259b1b8c34752b98b4e18f415586310c6a141c04383d5254f196c06f8409254d4ac631e8f14a54f063c1e251c384a2470a948c69b137d4a16902835ea4730a5491c5279832e15e293ac5290a6548fe60d84b1186148e6255861ea307167c30c50bb8d361c1a856c69b2511402e32490ba9eeb4c2c4354b3d84024aba58cc3cf0812063c1e1467b880e4bac1e0437396320dcc34390ac86e72c6497b837316324dec7ba867b167a153c2a892d318052cf68058b3d26e62e7a805cba525622dc258cc3731eea19ec34888351f5e21145f58ebd16313ebe3488fae9eeb))))) (q (q (q (ReplayFast.packedGroup 6 0xf34a3853799a7a135466e45f58a164de42fa8031090951f60eb85410281519e03e94669fcb038c7f2547b959a09345af54798a161212a3bcf9323d651d6008846ea8e737f4714828b195551c678d81f5078151be5478a81157d3d761048f5ca8db08fc6e94cef810e021404183c90d1a15e24cac29b010e020404280830122340467784b103062652a35c08101064c1aa34c57f1f214cbe258932f0ac5519e1808f8ea8cb15546f8546387964e6a4c3c693130d37de04380851bed1596290856482ff0824957417d82fa05fc7c054618c7e4ecaa2fc35127355176042808306a23c6a045c0cf019a022c207545b810a020ca2c47b9810a020c3dc545987960f1280dc87120363522a06c6ab0b5a5032a2bc33f05d151562aa853aa8a700c4017835aa8331694a0c4887910e4f2a94cc6ab25315146017852d289f15e47ea8572a89b02841e6864305e6040427552cf87aa4b3aa25c91d0a524882a24c3cd28920a9c96054498066066c7995447897e42e2a22c5a7005e0aac1ac890920e23c6c283819b0991510e042808720e1428632090a0a8830aac1e68c6905e203cc056543f8b56095c9e552eb8c8202a475393cf24524bac9108131273d50f61df868ea5d702a41e6819725d550ee1698704a873141c2b954378ade3be209fc107027d08a6110822906bd3ec634e8fb0a86b093451754338cfa0d7a967d3c5259d407e80f8738a8630be4138542f83c64e3a7e8c69d1fa114960228524a85b1abc1ce4977896225daa15c34728530a6c1d854278c7a16b431853398d424ce2737ce291ada0dac7374fc99f924e02a12c1f103d647caa11c3bf1d164b7aa10c6490cc5507e2d6941d8caa18c2a0dc59f10fd36fe18f8dbea8333d6c300541788a215ac2685415847e3ac2a09c3f7086d33ee2bc8cfb0ae550461288db887131a3c3008f630711503e1538f1aa81b19542fb438986320e2413f540b849a36e2a04c63f0b89501e32a8d8aa80b1bcc7b053bd8c82171a41cc6f3107238fa9cbc50d2779477632a92589c2f130c4d74df383ee4e5a6efc6ab0caa17e267cc26b19f132266ef91dd1911377e6ef828d051637ca6efcddf051e385a639c05500ae016c6394c938512324aa01c6d1039950060188029004600741e792c08f2742541478792a7ff496483e8e3e81df012407753fd85aa0ce28d9c5212365497e92f83c6a7f718f415583c507821a2c08e84290c6916861628013000e1dac38e87651a5609542d08459233d4d8e342936293b313dc4ec53f9885e1cfa719c03b088a135471980e300d94fde330850d0dd94fd618b82baa7a71a8413593d2a7e713f424153f19bfa394c1448e28a7df1bd49dd86eca7db419c00f80749f1b13dc22184891f194fae2448443044e13dc7c653e995c62a741288a8aa7cf09241258b76a7cb4f9459c824915f54f96126824b15d14f8e02592bc915722ac06f5095807242529f0c2e104b94f7e1428281070a3d8a9eec03501254ebe086813ca69f3c0c868530787a60732970d18505654afe0fa83bd216549fe11985e7050148be2ae819ea3d3461479547938f260cc28e6c5e10d1d447e1b58140a12b0a3c0345057806a01aa800c69d0d362e3a7fbc34b075d3f560fb819c9f7f01f403d8cee9f3319042e24f5b84660c4c13f40f981f23f4a281c503089612127a5c7db08e23d0e00680131ee5222e44591890b953cde45985c88a4718e42914f2589f2194a791c4c30af13a3618d82849b733a3433a8db89d1b3a3435a45938afe164a736c6951e4522ce34485750af2114c98145bd88b6198c45985bc87f3084c1fc84349b9f131c2b94dbf8b3e208c417934f0b7d35ae1a590df07b61d447d983ae8c33450430c4d6789ba447a6a8cf370ac9284e2be9307082d27fe2af8d9093f3175473b42af855e0a941b949ef83d6020c07f8f98934f07ac0ce49838c860ce24b6c055200124d601b8109035203a40c593af00d524667178485265600c41c28282915f079429f938e912313d47ea488581f601740fe8ff68fe7021418980de8e7313bc223846e8df3123c26a909484770adc159823b0c5d174608b84288b2f00dc7df4549884e1074369454383ca415a292c44309121182291c5a70c6111b61cf91a688d715fc7a243e380c6017c6a885451b9d0f8634d91cc87bb09346af436f87ba105209cc64111bd04a62d6890880a71a941b780530a96017c02e81291dee4b840bb412980a61a1486e405386de1a5c3428053025204dc909894907c21aac3568a1323c225cc1a28139026e018402f855721ee22bc77b8d510b2636fc2a185d1102504e60298129026e0dbc8f0868502710f860298129026e27ba094c05302521a944f741298d4a014c356836f0d56284c34283a7025104e6031855721ee22bc77b8dce825325cc2bf89f90afa0354069806300c2017c09c8d6b1c3e0dac094840f0fe222bc77b8dc48273018402f854523d23572029c36f0272247c029869707c21ab44a98f2513390f864d3857f134104e609c869706de0f8410483e3068a4744091836704021ac402f805d245d0f8e342869704da0f8c35692be87c71ab44ab43e18d2e1acc0f4c9ff10c504e6029857d0d0a1ab448986b710b6218c43287a9102e1f1c497857f126a04e41ed89190fe24864448413982721fc448c8575069625b209ccf431121) (ReplayFast.packedGroup 6 0xafc53f41b7999207bc66a81f119c207ac66380d9036e09fca87836719ca3e1427c83090e8653e43b680eb1efd06de66481ef19aa07ac663806701b6036406980cd187a08d41198ccf07920eac8fe8a2513e606da1c2cc6700ce03a41c28ce52a1e08ac1198ccb199e00e4034870f0e2e3e2c3ca85f519aa372483c45f583a607d4a7a914502790e166339509070a00e4a808cca870b019c43c80e903a60e14034800923150e1602a806703a603a443c8f9f1ede331c18481f519a90dee633806701b2337c29f854119c233640fb81f10bea331c6648ce319ca03a46f188791f3e00e46654173846e528c0b9837b070a17dc3bf949a8bef528c0b98cdf198a332466c85411232336411b838506f60dfc03380d903ee52a4119918d2256543c2d68ce5110a17daa54c1f7198e3354a658cce846f019c06c827f1eb608d4a548ccf19b208dc6628cd302da337c2a094bb03fa07dc66a8cc729970f241d58aaea977334c0b68cdf2946332448cc58f19c108de66781f903e607ec0ac8cd5198e0f246708cdf075614f45574067846e3314a448066846f08dc48c8066846f036413f803100ce08dca4dd4d119c508de06c828529aa036413f801d018e019c03a8237050a532c35585f69233246467185e70bda339466c888589ee0d9ca518cc901b2337424e888519aa541c0768cd319a20e7c84e4919818e0364140801d2999019e06c8c6700ce45fc1428ccb051e52ec6688cc5123211ce84e8cdc80cf338c63385cf0bce17b46728cd909ee019c66281ed199203a4a7e406799c6179c67285ed19b213dc633949b00ce33840fe81f108e5526e63380c701b209fc1158ccb051e334419f891998ce334c1478cd1085e107c239c9191991019e66c854519ca173c0e9836702821d143ee847308ea019c00680111f1e0c24181949b19a9543e06c950da9aa0a0283ccce320f23342405c80b0fb1542e2268538aa1313dc2798cd919ba336ca7fc4911e013dfe7bf8cd088e71514239487986ce3d6c667830300fa036413f822b1996007414280c7299a319c43c8ce309ee17b466c491999c6319c07480d912320d9c14285cf0bda179ca7f8cd89233338c63380e919aa036ca808ccb051e3344669907919ca541c66c85ed123141e606d80c701b2179c844833f0cc246341e89078aa0f074c18484f72a0a151467081f7198e451403d8f8eaa0b47ac7cb807d2a07003466784750b9e4632a80cce318ce03a406c8de322fe33642e785e729ff339427b94fd9af2335a84ad095199553ee7ad807d199d53e6086807b03a6036439554f786ce09faa0bc56b1c06505aa7ad4d5006251e4a6f8cd8a9e7536c66854f183f2051aa4dd49b199d53be17d830919a2339408085012021221618c80fb294633240eb94cf00ea221466b801d19c2110c14085450b9e35ce6b98140a9db173c1898ccf00ae404c7d38ce30bda336423a94eb8886335aa74c3ab0319003e0f1805706d641843eb8fb71f72003c13a50618012002c8304ce784ea1d0467354e785d20afc1478a82a9cb104c40c875d0e5e1db41b38383218e412466283a9198e3e3ca3f81052989538e0eb81d929c333141c68cd4a9bf1514a6ec6e719c14df61c6814702324df2a6dc10119b9536666d850319b152ae2a294aaa9af481c75c94d58bce338aa69d4bf19b9447e30a82ba9dcf335c07d807520563b9c6658cd90512521c6698cd10fb242ac787911f19a93b9e00f8ee719b9534624b85ed226a11faa67c0190186533667180752997127466e54c986ce0e347c28cc4a98f0ea4a62c1a70339530e0ec82fb1031404e03e83010fad0e2e1c58f7b2986054c6694f7b82b6334a1c5c15907150e4617c82ff19a2404c667438b82a233747bd8cd507160e44a628cd909ee524418e8ce4a98b1dfc77354c382f20e0466a8cdd1ef7332466f8f7b020203ec6688c6702f2104c1c1839f074633341468ac12983153c55d4f7b828a017c1b38cdf2912319c0bc8383070e0df46668f7b19b21dfc83394bf8926338a7bdc0b9017e13b424684ef09ee336c672808701be0c5c1888ccf19a2089c146826f1ef601c2a5ec44b1dcd52ee14594b999a60e0c66654b78076335aa5ac1e32967334ca58c383198952be3738ce4a95b0e34666517ba2f6338293fc2f505ee0be417e8ccf199a49fc672517b8a8a14f4662815919bd420e0aa8cde91570afc667427984f208d4119822b05d20f341e09083046608ac1e682f10c7a190c11a8f1b05d2333c13c827b0b9e00c4016802900c207440cf855d19ba0404812923d1156338466d8501028e339466286170a8a45eaa55c147198952a6a55801d295201d2a55c0cb294e52a624b8ce2a94f00c423e549189ea524467054a5885e334aa51c16719a552861c18cd2a4d349a403a549f8a0a505aa4ec145072d526e7ad920786fe334a7c4d029077a3e14663487b80fa481a139c2731f123e0c000887aa9333e74671549785120a346718ccb18ce3e7466e40138baa13dc7d38fb908e2004c2ff549599be524e0b68cd2a92313bc66d8cdd010e2212806d00d1989523e669948d82ae056c633848d19bd522e0a98cc903aa44cc663548982ae334aa43c5d5088613dc23a45e3876a0f5479545dd8bc61772a42c3d5013a0742a41c1312245520629a90f722453a5e74b848b197551fe074820ca8e3)) (q (ReplayFast.packedGroup 6 0x336c43a90851dfe333c2ae94e886d300bc0038e090f06045c66381df0722333408c811b0ede17bc3db874d07b204140168c3d0c52421466786e107563ce4347818d06da0da42cd85608c53016430a86e10d1e18a43b34e09800e1e0c08b8cc700f60e140ef8391199a0164017811902361dbc39887e70bde1d341ec8105005a33847048cdb0abe35241d58ccf210a1854792c4b9088e1f92704ccc70ec221d602c86150c561d9e3b38cce8edf1dbc67084f50fcb51e466c476fa8f2336443a84ef19b517be01781190236001c08b8cc703be01ec1c28391199a01643c180c1004e008403384ed01be1f94670876f07b200b466e902501f63344633828d0bde33642778cdb10ea173c9018ccf0c56421243ac661107b189c370868e8fcb13d466c85ef8bde534c70447838042009c03380e101be081e2808cdc800f045c66381df07b20e446668119070a04140108027005a019c672800701c2037c66e84fd09fe13ec66c8ce119b617542af87830a7a337c103883d0fca3c9443b880b8c2a4214667420799ba13fc67084fb19b6157c3a6818b040e05546644783a2ee202c43a400799ca42c408b8cc700f60e140ef8391199a016488f872f101a00bc0038ce10f061754895ccd919c63f8c66e4783870a3c9430a8782800f447c017907519b2334c1c88ccd0baa016408b8cc700f60e140ef87d70e263e9c0ab948d000e319a88fc4f709e65362858c6ab21611e0e08b8cc703be0f641c88ccd00b204641c2802d210a333c11383ab0f060a741518cd3057a185c0ab8cdb18ce425443d828b21aa332a858cce5022e331c0ef83d90722333402c807b023604641c28105005e00b434785ad210a333c11383ab0f060a8c30b8cdb212a03043a6818d0aba3bfc3785095805e0084013806709da13dc2658cdd19b247fc833478380f60e1408287831f561d34394818d09ee13cc2ae8cd91e3a336a842c2bb22320ad21c8d4a1072141e625c83a9223d0fc6862863d27fa0fc41594391805a09fa1c2c39105ea00b413f839120f233941848384a0f30e4417a802d2a193ffe88c8c9507913fce2ee8ce2872333340108cdd060e3394033850107213f8e24990669fbb18346714ce7860e15142ea8ce69f7b015c02c94ad19891ed627b84f319ba336466d808710ad0fb618880df067e1434480437f9992075c1b380e10186334418d806700ca040c669837f19aa53bc20983ed19c61ed42f387131f4b45fc84a4f9f82a633221bdc30b06f532be2e78cae9dcf33341108cd90bfe1dcc3ee8f8d1dce45ea7c6d48719ad3b9e5128cdc81f31274080806700ba533c7bf8ce500ea007c66b8f9d199603e466682211dce419c66c4ee7a94633245128ce103b63e34a448cc50a8a3b9a7c6cf8d0bfe337c3b981590fba33142a2948681f3040424e80f924d20e7c6694f7f86223ef27b8c44309ee12242e784710fba1c6401d8e5d19923dc46668dcd292e33427b8c03b088613dc24485cf08e21f7438c8f7119a203ac0354f71891200ec72e8fdd19913976074806a9b9b173ca518c67199a0c1c6e6828b19a6332c855916d05a23354667822702a6331466b836b0a8209d47d294869b9b33346698eeb0616333c9f58cd69b93185c3294d69999e087c14fc303053d32be2ea8a7fa31a3332512d49519c603ec27f8a2519b2528c664805d00ce3e746658a7f19a2533c66b80df202241f422184890622333466a8ce503b24f64a448cc50a823b9a53fcf9d01f613fc5128cd900ba019c66b8443091232bc66d808701be334c93f94a3199203b418f8ccb02ae33140eb85411ad213dc672831b062e333466782e9051229fa6b4d1eb08dd32be5128cd919ae122493f94a3199203b403f84ef19a6055c66281d70a8251da53fc2bf15052896837801f19c63bd466e49199eee2842033c06719b9001e035800708e1019e0338ce2910b5224633406780ce319c24e887981b6031c28d45f589ea21e466c406780ce333402c81d319c617d466a81ef03f207d40fe8cc9198a331c8a28ce101d201ec442891919b221e466990ab19a2335c17c828d00763dba43cc4f909e2339443c8cda923317d466a81f5198e01ec0f78cc901d207f467081f9198a45140338ccd03a6036427a85450e6a483c72e8f0f19a20bfc38a8ccf1fe60dec6654885890e124c66b8cd90076373439a4879889632ba2fac5f5198a07b466481fb19c2338c06d80c70b1e146c24c8cde8beb019c666836b03a6036c06385f51fc6050466381f719c214fc2a28cdf19b2124428d45f580ce33341b5830503a603643a1876d1eee17d41468cd1213a17de20883ec8beb019c666836b03a603648ed8d691ee203ac6658ccf19a20dee16890b0846f461415d42358e1e01c20dbc2bb09a20ea4842417381da03ac66494a318cd019e0b9806718ce528411b4067a96e05cc0f68cc901d207cc66381f919aa019c06380d900d21c3c38b877d0f2a06dc13f8f5b043e08ac6678ccb1b920a747ff8cd0836f52840b9c067198a08d4672817318ce0dec43c81b6870b481c66a437b998a019c0e980d918ce06dc074838519be0dec0a08f0f0e2a01c4034848d0072338c66c8de3199508d6a87823502e7524c0b94235846a3314100838502e108d61158233199e08d403380c7199207ac0f78cc70792335466983ab27f2333c6658cd105d2) (q (ReplayFast.packedGroup 6 0x214c664439199a2063466a817303c233940038cc503ba01ec1928cd9070a0414a6f8fb6831b004c0b98121199a1c9c0038cc50042009c03384ed01be337407d837718ce34e4664401382e607846728121199a001c66281dd064a33641c28105005e037418e831719aa333c1b583ab00261c9c0c684ef0aba336c32d84d083c304846668007198a077403d832519b20e142ea84f708e617bc668817303c21d04633836b072233522f7c47301ba0c9466c8121199a001c66281dd020a019c185830f199e335411383ab06d6339c4398ce10ed61d24428818c88e70c9466c8121199a17540038cc5020a008401380670bde11cc070817306aa037c66e8cd106d613fc27d8cd519a6338466d841f209e406a239c32519b213dc0908ccd000e33140ee807b00ae0e143978f7708e63344a4b81e10bfe319c3a5c0051edd11ce0038cc5024233343a08cd306d6335420f84728bdf0c9466c84f7024233342ea8007198a077403d8385020a0d9c7c78355864a33640038cc5020a0084013806701c2037c66e84ff09f633847be8cda824300b4090835502e6220c668435582420d5401681190e4d0d561928cd9000e33140108027005a019c27684f709ea33946708cdd06364f04812828701be03ec1bf8c66824300b40908319240e09fa090c00702f604840168ce30bde05cc66e8cd11f9e0c3407c909d06aa0e5c633842f01d233222f7c5cf19aa338c2f38ce50bc217bc3a0c32519b213dc393c007198a01ec0ee8629820a0e147c745ef864a336467284f7000e33140ee807b00ae0e14082802f005a0d9c08d8cd102e609fc7ad87290e5e03746678749101a0eac0c6855d1c0613446e48cda8bbf215c66e4391861e0c546688ccf02e60a3443d43698dce335219bc007198a0084013806720fa040466a901106d63332192c32509fa3372192c02f19ba52fc23e41b78e82284208dc30d005a53da08cc3670505004e3a7876d0f0a1d2c7dc822706d60a7413783252091001e017801319ca04643f28007002633941888cd10636333408d8117198e0c7466a8317199e0eac0b981b7070a334c0ab8c67291a054c0388cc90e1e104c3d983ea82370a3444241198026339408d81191fe5004e0db8007022e331c03d811b02320e140098cd1061a0cdc1b4948918ce338c1c88f0b19b10e46666805909ee1ca40748cdd199237348414369866e001c0098cd1061a333402c8117198e06dc03d8385223e1ca4a448cd318ce03a47cf4337822e331c003801319a20c3c66a830b199e0eac1868ccd044e06dc06e8385020a00bc7d587490546063430a86170aba134466d40138026333401681190236338c6698383050617ac8e64013a92e004a0f0c1730baa1d7c665949919b9004e017801309ee44aa009c26702e6001c06e811b023200bc0098c6719c633747ce849d19963acc7734013836e016408b8cc700f60e143eb800701ba00bc0f08cd9291e004a0f0c48508fa173c2438726836f001c06e80c9022e331c08d8119070a00bc0108027016a07840ea81df19c2332466a8efd29463c7c18c8ce518ce3344666828d0bbe33644ec84870a363372003c0270042019c19b80df000e03061bb8cc8800f0da466c862919b6001c6728391005e030488f909519ba16b47f18dde8183045c66381d50ec218a466d800719ca17bc013802100ce0cdc06f80e10722333402c807b070a0414017802d01821cbc3a6880d10f6194c6678615036d1d861b48cd90c52336c2e7850286d3001c67285ef004e0084033833701be03841c88ccd022e331c1c285d509ee0da2314c00719ca17bc013802100ce0cdc06f80e10722333408b8cc7070a13cc3148cd90baa0da61bb8cc903aa0da2314c3370236046401785df890a1aac34785df19c50da6a478f4a800f17bc013802100ce0cdc06f80e1000e33541c88ccd00b2045c663807b023604641c28105005e00b437186e70d1e33840f0836919b613c42af80c10e621d343f38d49075218a415d8ccf10f6173c33046298c2a16b479245ef804e0084033833701be0e44666857ba92e53ca1b4c6270ec10cde0038cd50722333408b8119019615ec1b485ef292e3344669908b083e3c6c19b45ef99ba15ec1b48ccf09da032c0038cd50722333408b8cc7070a009c27e904509fe33646728ce10baa078443d457b800e33541c88ccd022e331c08d878319ba339427e84ff09f63364670857b19b617542af85ef0c52319c07580e919a233240aa8cdf0a7a37346104629998e337427d8cdb09fe33842af84fd19ca528c66480ed19a218a407c85fa8c53333466e84fd19b2175456e45efa92e33441b6d0ab19a50da60038cd506d2334c1c0948a86d30da427d8cdc86d3045c663807b070a13b41c88ccd00b203043a687310fce0da467287d71f4e04140168cdb06da0aec1d48d4919c2142466c85d5088e523c238436d99b613b403d838500b21cc43f3861506da157c67084b989fe33721b6c4ed0972111466b436989da0414016850b0a1a141c66c8ce119b6157c6a4844720f1001e1c88ccd00b2045c663807b02320e14082802d07b2077c00387830bde1d341b484ed0a161434283873119b2338466d87e70abe352422383ab101612e21b4c007023604647f985ef0e9a001c3c18117198e077c1ec8391199a046c08c8105005e00b43b78e0906d2) (ReplayFast.packedGroup 6 0x3382010c44709e61f4c65784708033076c8b9400f82023dfa006ccc918ce00340078cd10bde02e405f8061199a334c06a80c506d64804665833b05c2425a006c01300ce003418890248027001c01480190056021c66d8ce309de33642f284931c21003e030800f199900366648c6719a20034276806701be003c66686e706fe33542098c67001a02e405f878719c6332c2f387931d7222aa007cd3906d1003618d831d199a34e466a4007805e0c9466c8013198e047408f800709da13dc27a84ef19ca338466d856f107a1342003c013198e001c6628385020a00840138067001a33840c6800f02363394103850d01be33741bb902d1992108c668411b801a33840078013198e008408d8cd1205a337208dc32519b206dc66685d5001a3384007811b031a001c66283850042009ca4b812103ae050e1c78cc8801f06340db8ccd064a33640038cc5070a050c1348ce50baa003c66a830f062a3344667949724061dcc3ee8f8c828703740c681b7199a0034670832519b2001c6628105016a05cc66e8cd1066e0c44185814319ca333c3a185d5123109a60c681b7199a001c6628385020a0c7418b8cd5199e078c1b59020831b06dc666800d19c20c9466c8067031a05cc08d8cdd19a2037419b8311061616346728ccf0baa28448ef8354831b001c662800d19c2004c6638021004e06340eb81e319923354134838fa19a3372134c0c901ba3be41fe8195200906360db8ccd064a33641c78cd5031a0c3c18a831d19a2333c672807d044e1754a4b91a0831b0634103839119c906360038cc5036e333425c8cd306ce0e3c66a832519b2150466f800d19c2004c6638057070a019c3948fab0a86161c134818d19a2107c897840f199e0ea47ef82bd06710636146818c8b0f06dc6668013198e001c6628057070a00b443d8f73199e08841de8341225e332c8b182bd08221e4466845438baa52ba25cc38f19aa003467084b9295d0e3e0038cc5036e33341c2810506d60e3c25c8ce5040e3e3a25cc007198a0e140828f8f07230c9466c81b7199a1754323800d19c2004c663802f00fa01fc3aa8ccf19b614142b784d10c5a47b21c7c1b7199a00346708013198e0c9466c802f01ba0e3c03e807f199e336c18b856f09a2339431685d523da1d521c7c0070c5233120dbc00d19c206dc1898ccf0636339403e8385061a33440b98007198a015c18c8cd503c61cc43f3835501ba019c2c643558026331c1928cd90aba15bc43b8cda83c31414a1b41b7801a338408d8013198e001c6628385020a0084013802d00ce337486684ff1992037c0eb80fb18ce16342b78cdb00fe1caa08dc021004e019c07084b901bd003601681b7199a046c18c94f7036e333408d8319000e33140f2832519b215140098cc7023e04741c28105005a150c3a287dd03c23edc03e807f001a333c66d8475077a173c81482870c5a0e3c34741e1805a0d5208dc1b7199a00b466a811b03c205cc668830d06ab0d542e7828083c333540f0832519b204140038cc50236150c3a287dd1f2a06dc66681e50a8a004c663811d00ae0e140168fb72026003466784750626173c14386ad072d07861928cd9020a001c662811b0a861d143ee8f95036e33340f2854500ae0e140f08fb72026540a0f0c013198e047c0b98cd1061a4f7c2e78354823706dc666811b19a205cc1b38007198a07941928cd90a8a00b414194ed04fd06de0038cc5036e0dac2c38cd4836f0784668832519b20e4467285d5036e001c66281e50a8a0e14082835520c23eda2c3c58719920784668832519b20e4467285d5036e004c6638007198a0e14082836719a6107c8978ccf00fa17fc0748dbd18cd17fe0f285451f25161e0f08cd1064a33641c88ce50baa161c0dbc32519b2001c662810506160c3c6678cd506d606dc2a14587800e33142c3835519ba0dac2f7c36d19a9161e1928cd9072233942ea81e119a2001c6628545070a003c66a8cd3083e3f5a1c8c1e119a2001c66281e5064a33642a28385020a0c443c18f93040f004c663802f005a01f403f8ccf040e336a0f0c007198a07941928cd90a8a0e14082817303c2319ca518cc90b0e33947c9802d00fa01fc6678cdb072218ac9fa458782e6001c66281e5064a33642a2838508e71754a4b81208723004c663832519b2001c662810507520ef466a836b0a8640d486341e182e6001c66281e5064a33642a28013198e0e14017802d051a04842ea8ce503c201f403f8ccf19b60c5c103c5070c560aec0cd84d083c3001c662838503ca0c9466c8545020a3e4a090c7db1e8611d2009c121002506360b68c66824307846728021004e019c188812129b6037a090c1e1040e3392009c1e119ca081c6688173000e33140ee838500f6015c1c887310f761ca47d58121199a0634669836b19aa0d9c00981e119ca1b9c6708473199e04846668227064a33640038cc50a8a078467281dd070a00bc03386dd0b0e15742af8cdb09a2185431082a30752103c20d86d288e70c9466c8007198a07846728cd1031a0484666836b19aa1b9c670854502e607741c2807b00ae0e4439887bb005e161c2ae855f19b618ac2684391800e33140908ccd031a0dac66a81e119ca0c9466c84f529b906366688013024233341928cd9000e3314010802700ce063466a839109da524406f837718ce)))) (q (q (ReplayFast.packedGroup 6 0x51a08dc021199a041407c8c6701a20a3417c817302361bea082c5d5028501b60a180f918ce03440108ccd198a337417c828d02e6276427b8473090e15147788ce0804f1d2c7b9402199ba009c18c8cd50626333c18d8ce505ea03440b980f918ce0414243811f199600846718cd30926126466c8cdf19ae3dc40db4021890e0c4c667807d0632335418d8ce505ea05cc07c8c6719c6124c66c8cd709ee00ec036896d0e1e079c0ef81d9004233846638cc903c2336a08fc07d00aa00e414782bf044601b438787170efa1e5489b8fdf06620f7c3258818820b338c082901719b1041607c8c6719ae122c08280270626333c068831f023e38b4a738cca823f03e46338cd7091600ec08280270636339427b8313199e01f418c8cd505ea03441aa8cc9023e0a3c6658cd302d606da08fc17301f2319ca5a896c820b009c18d8ce509ee0c4c667807d0632335417a80d102e603e463385cf19ae00ec221848b219e173c27b817301f2319c02a8cd319ae122c7b8847119be3e9c0ad87d703c63312013c06101a205cc07c8c6700aa019c66e8f9b19b601fc0828cd9004e13bc223828f031a332c6698ce522fe3e1c3c3838305fa173c66a8cc503c61f5c7d384710237122c66b410599ba018403384fd01be00ac67185ed09264292013ccdd00c2034407c8c6700ce009c67084ff0fe6037c667818d19ca185c7788487040e332c8bf8df711c5009e06880f918ce009c246818d19be339408281db03ca33240aa8cc4820b0bf422384ef00fe05cc07c8c6700aa001c03387d71f4e0414438838f08e9041617e817301f2319c02a90d90e1e173c7d2402789de01fc068817301f2319c671818d19ca0bf4013870112da173c01c917f1995009e07c8c6703ce3354013823481a333746688ce301a213f4249851a81a30c3466c80d119ba06346728141020a145ca75811f09a613dc07c8c670616333c08d84db19b6335c30b848b096a4054238410599ae110c07c8c6719ae00ec24384f708e21f7438c81048283050466c80f918ce335c2458cd919ba335c221818d19ca13dc18680f918ce01542388fa706da09e419f8cd519920c2c074826884f3336466e818d19ca13dc67180d1061a0db46698cd50a3612640a98cdf19ae33142a0844306d6078c6b941419fa63332068ccd901ba034419d84ed01ba03e46338055000e019c15e81410da20cfc16a82e1199e332c03e8223051633346698eeb083e33240e88cd501d207641aa83010e5e38f47e7878504f20a741c2414181ba0502068ccd901a233720a0c33f023710c466940d1861a13b406e80d701a2338c07c8c6700ce063481284fb19ca0cec6708cdb296e0af484e811b199a0504665837b199e185c42041419c82220414f411b888e0e4423a87d50fb23eac78787b7071a0d9c1b4811b028233121c6cfcf1eb635a208dc36902360e341848cd48723001c0338390853f111c15e8e4104424f643b58255090e3eac2dc8613053e449416a8cce861b0c3466685cf19c60fc439f8ce50baa3364a69911b19ba3ca485c833887e30c3466685cf19c60fc4844833b19ca0c3c2ea8cd929a638fc30841059cba04121f8c30d199a0ccc66e85cf19c6019c0c68ce50baa336427e8857092600ac23f430d8b9e338c1869189231a38f466e909d06760f4417886410c1e3f7424c8f508723334c2a294b129550e3ea5994aa81f303e4671437f86fe067208cc4970bda44d424140f999ba046407c8cd08233046424e80fb27d9046693f8173031a339424e9489198a528c6648a2519c213e40eb8cd91dea151400e91eb19ae521c2218ccd08ea173c08c9504870b0674663436983ca079ca70435599a60d54668830d060201f4a7180e906ce01840338383198a33741b48f9728ce4514041902d10ae49b21b4c101061a019c27687b52022004c6724355860201f4a7180e906ce01540338cd319c653941aa94b700d60da466b435588261c3c1aa87b306ff0ea48634369890e122c2fa8cd919c217b48394355800e019c38787150f661d8c824947f298a331a19bccc503c640320dbc4f719be0bf40b9848d036e333c03e8337199a525c4ec433799be12347c38e2d19aa0e0c662854103c651da0dbc2fd02e606dc8c6949719990c962d385ca840f00e417e817313b201b4666870f00c21df41034269999e0764809420780ce0bf489b89d9199e1fcc66641b7891a276453f418d8c8e050e61e91a48243140428d411f99a6040484e84310c860cea08dc367071a42742fb8cd4820b529466440278efa019c18c8105199e185c0138cd90bda378c665913719a20a0401485de820b0c647c584f30c8e12ac119810519a23d6c8c68367071a0fc47c48cc4820b08cc042831900fe001c18f8173020a45fc75c838d1f7a331440c81dd198e45c41de83410bc60aec31e82f2820b0c6403087d300fe019c2e785ed0bc217ac66c805b10324df4662887103ae050c670402786321f7c3be84f30c2e009c89b8ccb020a45fa013c4f30f92185c43b855d0fbe334401381058b9e194a013c61706323e2c3be800700ce38f4140821f05460ea47b294c9198d008622384f30fa611c42ea8ccd0b9e016c3e4877d00fe001c0338021199e21dc30b855d004e33441868281043e0a8c1d483ab017f3d9466340278efa019c0b991371032332c0f3917f25c6) (ReplayFast.packedGroup 6 0x3d3a393c1dd275d1c0616093dc8df70c5c315883687331a141cc46818d023a5c246848919611a0674f8e93091e32ca18cc319050919fe1048cf48a2f2db428b8faf16f517be31483728a2f4aec52285ef16a6082428b46538ab24d32314c6431ac517fe34990508bef05ec87e45f5906a204c8d2867f0b2117be2f78cb516f515b6346868525ba15b474745ef9f5e2db219bc6f5066d17b63508cf88bd73f1c6bb45e38aaa3d5a2f0c1330a6d177e13d823c8b43137c9814597940641dc29a458783063dd22bdd1570d69152609193588a8716949e5451795360cac80e44b98d26167478388f4896f149c93e904c869309446af42538c7e12fc27441258512088402c82c5007e01e43b585a10e3a1d9437e903304a60d240928f04893b162c2bb857303ea1a1437844978aee15cc85986850d124b748f786f1225e18da239c5890cb247c2238c0911d8e0b3a218c655218a18dc31e8dea8847514c3bf43f1856208f21d6c3a323c50e46126926107650a1e18c8286866f0cdc376438f8c76358a1c6c3f7066e4b721c5c23f1d5d0e1e104901c864b18e41924385849a0dfa1c1c6f50796504a047c647011e1bc21c0c84710564ce21bfc69526850df6128881f0f324d021bdc24d15090dde2a7936486db167434f868086d30d1c94243558bce3a3219bc6f5087210dc9cb86ea863b1dfc23e431386324202186c0f101610afe35586ec85473ff437640b98faa1c4423780b900d50a7e0848596853b036c8be4279839a01340e5427380a2013c0e74271879a0aaca228025246509be088819e83d704440f5819e815b013405642699022158a0c5c04101ca06ac8a8818a84bf0ef46764235805a006c12f42078c7a0aac1e682f083cf1a5477241b796e22a545788e4716e5063614a83ac82e70f540e541439cfa0f020a0c08700c20c6c926413b810e14148b4411f8d9a1b4421b411b83ee4cca082c351274d040e342868d072d03e61e983cb033903461a3825128560a6c47e81ad06c5030632085ca817f191c29140bd9c323cda05dc79b256501c631e82ab0c6901b6261909080d318ec321837280cf1b3401cc4e309d203d405540278c864da2010c68b0d060e52009c3d3087500360fa93a480171374887801f2479002607982d322c9001e25e80038c764312000c00100da000a002c3a70d8205c2001ccd105f6335417b8ccf05fa339417c94d7199900060098377000203e403680130206000c66d80050179000e0138cc501f213cc2788002800b009c662801301f213dc27a8cdd06ee000e672800d19c100060058005199a0004903801301f2319c7b58ccb051e53ca000c027198a00040108377002500060058005199a00040138cc50026038407c8c6700aa3dbc00180391f1e332c1b380d08003009c662801301c2032407c8c67000e019c03e807b017600040048ccf198e01a411983bd22e21c3c1a090291f1618f409d94850a9241aa002c00b004e331400980e101f2319c02a8c3d01821044002870f0e2a04143b18cc903ae51fc40c807b1b0d001605f801301c203e4633806900e2000400241058842334a060c0bf0016041400280718026009c66281d7018100160368cd1017e009c662801301c2032c07c8c6700aa20643eb8f6f241e1c3c7dc800500e209c424384690b9e120c66c4105804e331400980e101f2319c03e807b0176333c6638dc30ee102fe2bd80128017004ca7980bf01f2319c005828f051a046c665822b1999002e00980e101f2319c0138cc519aa078c00591db1999002e05f80f918ce002c01c8ccb01a308ac00980c904fd002e0138cc519aa078c07c8c6700aa004c0708f6f017e33540138cc50026032403e80010016333c0688ccb045a046c082870f1f06047c3c38ccc823f0dac137411b8026032407c8c67051a09fc66641058026038407c806918cd034605f8027198a335407c8c67051e0344666836b11810346a7d80bf99aa004ca7980bf00f6331c0048367004e33140f1801301f2319c003806706ee3324209813b1fb61d0c0d3876d06fd02fe1b38027198a078c00980e101f2319c02a88190fae1d747ca8027198a078c00980e101f2319c02a800700ce33741bb8101199233447c284132186331ca63947e804f001c03381472972009c66c810500da334417c80f918ce0a340138cd9000e019c0a3838b00260384a4786fa80db536c00940279ef6001c033814707160d9c00980e1019603e46338cdd06ee0404664817919a20e0c1c0838706fa333466a932b051a0be40ec85cf04e5004e66e818d023e01b466c8143002500860eb8cc88027046c66d8ce500da336427e806700c6047c01381412296333c30b8021199a089c00980d105f203e4633828d000e480c3b58fab0fc20a8c1d4851709a612dc2ae8185017d009e08d8cdb00fe009c0368cd9023e050e2e793f2804f004c0688021199a0be407c8c67051a05cc02a8026828333540f381d919c2411c664411f80da52fc66c411b80da02f605e8cd8802733740368cd9002633942798cdb017b52fc7804013823633840688021199a0be40b980f918ce0a3405e833719aa01b466c806300263bf208dc0d10042333417c817301f2319c14680bd066e33540368cd900c6019c27c84f119ba339466d831d1f3502f60038067023d01b60038067023602f4036811f8716)) (q (ReplayFast.packedGroup 6 0xdc435786b70746018c030805f07b250b434586010c8e1d7c47288d10d36353a3afc377065601841b886af00c6017c1ec942d0d16180432386b707461fcc4a4875f125d1fce03083710d5e018c02f83d9285a1a2c30086470d6e0f8c9d68605074635643f98a19281628123f9c665108a207c89f8a0913c21d7e34d857a87c71adc1b883a304da0ddc031806123c2233482d83e3049a271c3af86af0b4a18041958647252215ea3afc6b706e20e8c8f0826d119a416c1f1861104da09344e3824911f2190411f837700c2017c02e875f277a4794345868313960e7434c92a287c71adc1b8905b0746478413688cd07c61fcc4e5925710b61e647e091cf12f91fce13686af237e502c4e343e386ee1adc1b8905b0746478413688cd0c220cac357837506be1e8443292910d690dd6030805f068619e463b437186ea09b41f189cf119a255c06a80c500c201743f98371067e32221b8c26d12ae416c1a288cd002e008c11f826124a24c7c3cb89cb0f461a84135837107b24c2490b47f3a0b609b44668377002e008c4df87f3047e0984928931f0f3a272c3bc832b1d5d1fce35b86c104da23341bb80d5018a018c030805f067e0cac4a9824d138e4c7c3f989ca92a7018402f8d551afa0dac6eb493b8c9215ea48fc54f0bd50dd61ba889f80c601742ab84a486eb0dd435b8609074d21de1a2887686eb227c02e805f0aae05c40918375123e1a4c1bb911106564bf445c491fa5fa24ea44fd2d31ded225e1ea80a90c860bca05ac0b500d51fce1358d5b1c1e150470943e38fe61ada1bac55712b20dd41bb805f00ba05c409888970412227c4b9854f07c617aa44fc05d00be05c40298913004604dc66c88bf07c62594868853f049a352a1bac95901a6031410e86b702ba05ac100889f12e604dc029857d0afe1bcc6f8925912be0a8c6b1860706ea26ba44fc96b0a9e218c40b85931ea6257a35bc6b701a6031402f805d0aae05d40bb813104391ade1bb86b723c6478490a826d00c6017c02e81770262152c44f89bf041217ac6a685451b891ade10091e323c209b44bc895712a605d42a586b7137e247c4318527102e164c4e1497980c2017c1cc891f81a6031448f49538246478c8f0869d23f6416a48fd29f043917ee2fd8df491931a742bd481d80c2017464045fb8baa37fa1bbc5fb06ee26e44d0869b0d6a218c40b880f8a9e16422fdc13706ef26741bb89b90d4a23242fd8cd9135917ee2fd89b10b3a16e42be837713724964323891f1aea0ecc40e8825101e1e8499c8fc112a6473c4bc45fb933a0ddca0289b886ef26746a889b10bf618144d688c91ab226d44d08d7506ed3566031806118f316b432a91ec8bf735444d886ab00c6018402f805d0bf646dc2fe8647135a166c4d0869b18f23b342bd828f1191354634c8fcc9a9f1ad48d1886099230a3c6484d4984324ae269cc2b1078d33e631e82ab22020f1434586d30dba242267bc69322a533d62938ec0871b0f2c1fb8f210719339e34d869d12b133962c490fc99c74eec19b4ce1997e353c7514aa98d321a74554417580ba05d266fc62f0c6a0c5c97047b7862a1eda2e0d18d0b81337632a883899b718fc8ba4cd98c12155482a86c28ca71aa43294cd7a676210c3324cd58b523da42e545c78b5608ac2e34cd3a06e1c12668c18321e9333e0419064999b16343784ccb80f201fc67b41438ad614149c44105820a050c7b24cc9879a0f02663cebf0a7133163448536996317bc29b43778d360dda657c52f0a5a00ca649ca8b06522b02633c04b04c130f636886cd080a4ad470086ea96f701c4283890896db013c1304b538c7a16d4154863095ef0f341558fba8287050c1e449898a0e26224a0c08512812a6e2d985b50bdd29fe1fb8a4587960f02521ca431ba9015e02b80591ac1290e2c78ea893f33a244fc8e28944b150439c4a119e221c9a501c07d05ee1f5a4f9c1010a35276637a83f7002525b61558522926b27cc81d49198152190c910490f863a18023dac6890a4e14a43da84d091c714cc34493ca9077238c41d83d5148e29d41c28a2e90770f441ea8a5b148e29ac36786d111be29842a688fd102621142c8857d128620ec95548fd8d2a20d247ac2a90b6a08f2471c3d5079a291c5358a771182048c8838a730a4215fc9688a610a9a3d52460c9d514a922ae1ed908f27a52246349890e910b07dc0d04883a37a3cf43ef488187b63d343ef487b87b60cac93948778d3a3d6243ac691230121ce2be93b890e3195486248558b360302429c5a501812106174808921bd20f611f80c090770cac517480d89261712405cd511fed1fce35883a6831306b40c447e581c641a23efc3db1fed1f6e1a3824d1ab11f2610488f08f77290c1048b4e8f6f1a1c34682368f6b195470145ef825a04cc01944318b5a10c21c7c38f0bdd1ece0ea89348f2712fca284787879a4fea3afc28f19251d36016875e83bf03643a6418983be06223c2c4ef1d4917862ab85e08243040409047838b5a377a3b9c0e320ad1dc627d8d6687f314f444841eb873e0fe20dcc1b903d51dbe31c908c8ed701e47df41a583e606923b3c407277d1d961e793a28ec31a9c85a475f80363c223aec13125ed1d3e34a883a8e9b0ff4991474b87962bda3a0c35325351cc6348869516e91cbe0788854823715bc08d472b80a2) (q (ReplayFast.packedGroup 6 0x35b463984430a8a011437e80b8962314a429585270d121a149d5939101b2036c37686f109921b3433088e5855218d243ec613258d0da61b48cc710fa2efc5ef8b9516222d741ed832911c9331e6638b5e86d3338c1b48db91785227e1ea889e9a9b1b3c1514d4b86361bc219ec33d061e0c443784707977a303c5ee8b930e0e2d6a006d399054600343764cf9a0620baa5e0cbbd17863b2c5e04ce7a8a60c72671cb5f24ca2d7266ccf3f16bd243e344868d121d333e5898db915d9331e1288b1291a3176c20b88d1082922d645a8b5e99830fdc37a92dd263a1baa65bce8b033e0d6496f40098dea00240798a7f06761a1c08a4cb181e602c2657c3d903cd005e00b8cc69283005c4a04c77802e333a5c2c01719c50e3600b838c967b005c6584a9b802e2a6a395c0170e5517be00b85ee866f005c19b413b802e04ea587c0171981286600b8f9a801f005c00743ed802e0fb2504c017259d281600b944893df005c9af4991802e26424f3c01727dd278600b93fe939f005c96049cb802e4f124e3c0172775270e00b93c0937f005c4f749b9802e4e5a3b2c0170ec926d600b91fc9363005c9c149af802e4db24d6c017196d268600b91fe933b005c5c24997802e3cca474c01711d125f600b916a92f3005c8ae4973802e43324b2c0171df9258e00b902c81bf005c06f4033802e00ca4afc0171d7d25660bd893492af20c441449539e8a4c948d2494984121c8a49fc2091af524ee195866c9227408c56549038eb63cbc92891bd047e048c44b9129063e2cf247cc25b121117ae2bf85ea91d73c0430048e5882a0df43df48e18c863c5246dc6470afa250a383c3db0d3a0d1c7ac8f0d0e0e3f4409188d182f60ca41008173161d0aee15d93f5062a1baa464c5ad276d07ae06c80c7067607aa461c63b283922fe1ed91589173304c32a8c10916b0e14566489f8c8602a4178482d8e1236fc332481d86562b3237bc6990b3a0d2c37b43af87b20eba3c1d40d0f063ba421846f78e06216492b46378b5a195431b46c7879a33e2333c2ab250e01c2059c0b3009a14e22eec0b3009e0c92236d3951fd110ce21983bd1e4510ce31d84c30dce18ca1c1ca0f1c2e1a241c1442d87660cac9ae43e1908a4c121c1c4c300da4afc2bb4371802e32bc6e7803285170f3c884426d8d1e096e00b903e82eb195409441378c7a438208ac4070cb61baa06bc723264e4c1205fc295017d035632a894281a7130c31d8a0f0aee3b7c297819c818b0fec4b140638c7a1b4a030c2a70152018422890b880c3005c1e7876500660ef408a405f8b5a195431886cd1285017600b80811d7e14ca029c0fd2095005e1b880170dee017c02e80530ab61b1a02fc05d00c2005c09b825b00c6017c136905b26f6271c1268d571bea15144df406180a6005c12d8061116a0174145937a80c3005c1b8866700bb005c1d283708047168c8054017802e23940118061063e005c1b8805f00ba22e4062817700a61094219846d0dd622fc32388c8818b005c011806106e2017c02e839f085e22fc0b8869d068a048c7ac4061802e2394030855726f501861b8846d00a6339c030889f117222fc4688123068a153c8e8406186e205d41c188b911a2048c461854f07c1008e2ab937b002f005c8f080172502005c1b8826d004611b44ab4023802e25ac42d879904da153c82d92b311f20dc41e886f504da005c74d824d222e271a00bc37101ae034c030805f00ba005c01180c501aa014c130881d28e60c7c2ab86f5234e05dc0ba8425085a47e409186ed0dd61634323882d0a4e1772145c05d051632a206ac0c501aa46bc1b8489f86e21bd406b80d300be01740b88f530842474a2eec5dd06863c144a490af0af503161b886f50aae014c12d889f01ae034c062806300ba3d5c29d84a10b1a048c28c86ed23e2238c20d86470c1a1b4c6ac864311d6236c97e88e0851701846fc828b1c45096e12d86f506e1096e00b80231206096a483c63d0c61240e1b883d1002e008c70a40d581aa0314030805d002e008c19d825b190123ae4758371073e25ca475c37111d6240ca08839f1225240e1b8839f12c923ae475940b1205238619388ea91b7236c4648949251e282246dc8c914311fce31c86d28ebf0a2c6ad46b7879e47da1f1c55d09910dde3208ee086eb18f477043718d6e018c02e837107460f8c3af837511b61834252437586e21ab41b8837700c2017c3f9832b06ea1e643df841507b20e74346853311b7155c1f1437586ea236c35b8371074625241a391cf132d236e1f186b706e20e8c1ba894906c2233609192d086eb1fcc3af837106ee018402f88cd127e0cac1ba88db10b621943e3841507b20e74345879906be4b2c11f80c1120d236e35a869b13cd235634c893a919b0ddc3f9832b24ae21943e383e306e2018402f841507b20e7434693d68fe71d7c35b83710746239445c88db0d321ad442d87990fe608fc7e091cf11851fce34c86b510c21c24192942111c11d7e1f183710d5e1d7c30291be8ebf1adc1b8875f07460ddc3f98a0911aa0cac383869b13c11fce1bb87f306561fcc35b83710ebe0e8c1bb88cd1292093420a87bf125f207c3cc9433076523361bb87f30ebe502c85d892e8fe71adc1b888b90746239490991cf1ab2230c47087f30d3623423f9c59f0d6a216c90688588ebf) (ReplayFast.packedGroup 6 0x172a723c54b24312f36443943f04b2005a5e3c9931915216610a94848f1f1e3c42c4bc5978a2f1c5e68d1123651e06872918321b60c0c3c04e419f521bb270ac131079a4e6c70a85ee9c6f5184a1f8ac69c2f140c25047038b3e4b2438145378a3e14da70ac357054e0f1ca38826e9c23149c9c290fc9c13212c43a4e0180a2346a6ffc24d24a137e611f85429beb08fc09188869bc70c9c5814ddf912e014c44f4dd7826a04bc4c84dd584d62d42540ca8128de092c5754dcf813a037a6e6d50b09013726240844d0a651f062f1944a8df3038c37c440399de1f021b4c40306d1022e1fb808a9a930f446a4470181c61c026bec5051af9199e1e686668e9b00bc3a64dc58b525022665c07b19951ede1dc87b682fb01ec0be4dc3877a508a6dfc6930eb536a602a8f6e8ecf03643b346f980821be21b6c69306d9361e07694c29afb1144a0b4d77a75652026bac63d288135ce34a9262940b1ee450249cf9e42273a011c69f004535a644f9239279d359e342890e9ac33c042714d598cba2e124bcc409080e25e26abc3f71039353609881728bf31aac2fc417782ee043ca784aa38d3a2a8a2fcc65f0bf134d637a83f7057d05e634d869d173d043e0bc810f02ed2eae34e8699175534465e6857f178d342e34c8d0a894b48d425247c1879e26743e04d0b8d361a745d04bbd977a0baa671c0f105dd336625884d8996f07dc65b4ccf81ea491a663c183285532961248e9a98e7057c0b28438987b03649714c118d361a645b54c0fa8f241d43744c0b881a52725eec52320e2196426443958d5a0e7c1ca4bc1809e01440e849b5936a07422e4c5c90d1214ca5dfc0c901ba146220dc41b20b12ef692382ee972b0f4c9384b93847618ca5b6c3d303a12d6e9458a949623149c3474acb83064b6a564c40b01bd2b1e2998aad8a5217bc29d4aa185d62db41774a8383fa037a52fc11103452926480850d1b1503161cf80c49413101435b49d18a1a2822475c65f0cba037a43dc3fb10f522e64d6868e90fb0f349e847ab863e45523c7c7a325c917ae1ea8569815207321f4c8eb21890ae68c282b886d30d440fd81f71ffe0e720d9d1d90739040e2a785ea81a306cc2b440098f5632d43d583690d26213c41186cb0f421e3c4358fb30012040c53080d1172e2d7c1a2947b06bd03465af89d10d5a0fec6c5839f071a21ec5e183d11626331c06891271171040e3d583690d26213c38483e90a96297c1fd8d8b073e191c332831f0a6614ec21a8149020521ee356839f066d20769fb86ea8fbf1aac1c647ab90f621f440e8df10c1e1bcc32987df15421a4c52486cb109e1d6c3d08709155a2a448de925302462a0c0ba8acb0b3e14dc3d58ac4955b0cac98c8f4695432d6c564869506564cf47a34a5fa0023f32528c32b15891f7e3ef887b97ba2ae41c28b488fbf002443e881d0de6194c43d8aad14a23d5c3ef4a5196b62e4c564820906562204898818302463d4c60547df8d2621ac7d98a4907b61f7c7a38183158d29265988385154121ee5288a5f147a292443d8a26955b2ef42ff8aac916b257c29a481d80120da434988b5103a298245ac369001222d43498fcd106a1a5c409820924860f6404791a4916b29742a788b493b31aac587868e916b1a4c1f48a6090fb15642a5887d1e7e22d240ec81d02fd272632a8a2d08fa50324c0cca51fca342a489c6cf0dd522fe4ec83f728b6244c98380a5831e272a004c0a5117e1bd41c7800892531ab461e4009814a22fc1e986f50da624a43229271042e00244ec4929917e02941e986f50da6244c494813103a124a610b80a492270fdc17182dd13b206eca2c452b9ea614d4295936a91bb344473c84d51ce1022e1fd808b138d22fe0528131117e0f4c10b81cb0dea14e4293852b272233b437648d18dda3ad437548bf8d0a14e23d5c51f0e9d029695d81310f560294098887d0d263cfc60484671f2208042bf8e37181921f660790ad1805219692891bd047e1c1e091833c814b4aec05289d1139246c449483d5282223ea052d21b014a15f409885bb8f563e42267d0f70a963e421b4c369181d029605292a086d33ebc60140a5814a1ab42a5813106d2133c94f85270a562e5479f85bb16bd133e2a5929f19b2133c79f85bb998e0dfa267c5290a56149c34481310d5a0f549b580a312be133c13d887c899f14a4305848111b90da65de8c0f17ba2d6c35c885b10c221943d487090f8e23441ec91f50de10cf6894925b112d0296098929f0d0a149c295833d014a14ea19ec00d26d6083c6a640a582624a7c293852b099e2e54383854b06d21a1428f809f014a0cf44af83a7117e184c4c98e731ca637f4655828f0b76331c5488e6d154122fe11f822d199e017c5e088bf17c62d7c5cb8329130122fe6dc8ecb0a2d1bde32a8ed2899f152c90d84cf07d22f0c5f18b97117e2c4a267d29f0a4e152c3838cd906d214a429586890d0a04c41ea936b0146257c30983a7258e1e0c11584cf1bfa39ec126891315850da6383929f0262486c305853b0a56149c28f81310a962c445ca8369177e16ec66386f704a239b457a46f796822cc437b8b5c977f338c6dc8bc318220d1c6af4b9587aa02a49b54b118a260e9c74048dd8a56149c09883d526d6028c4af821f1622072c46e8da902d205547438e771a6a39cc03d81091956)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b69f88c8902da43da196c09d17290a0e04780d90dea243c77082e31729093e16a8f42848718f47a140d98042023c1968021011e036432386b10caa196c12782431552353a121c60d0506107c121424f8cb61bd4487833b01e62e5206cc021011e0364196417d95523f3206cc6b10042023c0be83af0c461b941fb83ff0dea16342828e6d01b2093a311d1f10d2e3f32121c3190c1a090c7b393f0875f1bd448786ef1ff6403c2c6432d8c8a3d0a127c8710c4618da121c60d12d505f6977808f811e362c3238a4d07a2212418f91c510f5023e0478aa31f99023e7a8940b011e3d4437a8691101e145c8dd8b2d166628ec48891a5222231fc4488fcd0d96191c326864b065a093c12184590d2e19e43d8817d075e1baa407d2b11499023e7a8940b0dea29341e883f71e9e145c40790af0dea1ad48aa886110c60c7c384881708765084331820116761aac047480fa1ce218c40b88610e122ad41fb86f50cc6191c37586ef0d5615f44078b6a9ea300840bc8fcc9e9f0aac3c38926949b29345cc8d8a9da7198c384911495d3092c7d78aee949b2934574940b282246ec53e4ae998fe3b4c1258ae89e13153c5774ed3a3762a3275acfaf15092ba63488ae91baf3f2c8734dc39062186a526c691149a362c6bac64723492e66323869123492ce64808d8b0d5a0f2c4b48dc3249529360108a4c95f746ec59c4a4d8d223f3434e8b99154e293457d93e5064e11c2264c16b1ea512761558d75093a006c00f910709921a2c7849100899301c45bd84c8814b0aac333945910fa141c0524c7f9d6a3f325b6c679108a1e6496542cf864e0b3a534c1610a7525ae18c94728507085c14193f1191203bc0b08b6c921f085c00942839eb60a0c7468319003a00b400986cd132910bea298c46804300842d280c10042382479b83250b4a3cfc2a58f57121e0ae42ef85330a5214ec098842f0bdd243e010854b1c1216941a8913b0b961b34368923b0a764adc0988e8a8b930f3c95a40218b924b4c01045c98d62184479f854b0b91228678c89408043008434886cb1f9a1f1c34d869912d629a449f8ad4911717bc88345c18d5a0f3420285c1256918be0a7816527610c6e31781430de1047e3448dd70a71008670483fb06363cdc704839f0aae172408f888b0c820084060411f823e4e1c299488b949224047fd8c7e885f1544450410587a6107c217930703a204bc082431b91161694060831b1c121ac48c985cd0da221ea445c31b064a243c704402191160082487c6f507f61ab46c5831127ed179e10b843e8637382418d83fb1b163d3c21a811f23ca179c1c9936302aa052429a45df86a6177a15cc6af192a0adc76982b901ba243a18dcf4f064a382437a83fb0d5a362c40e811f063600842e54f4f873e38227a6c3fb0d5a0cda7a5c197116603027a3c1df056d3d0e37a8ede9e7b42bc7e64f398a2e508454c4f378c0a4bea59ec55716793cce34891109e53152c79f4f2796ce060c51f4ee98aa24972670c21304362b22649c58b01bd06ce0d991188947338425180088ae342742b880268f031e0464947839e4e1a3a11dc0850102030c067945681b31a2432a878300be184c6f580d908f247b415686cd1dd208ea793c23d12bd017e02f81430c6d3c9632a85229593510c783440d881a2b2278fc50109fe1bba78dca2f159e02445454c8d946e32341448c9a87d316b41f4478186561e02786cc19185e12c461b4f0b867e2ef2784d471033d28ce7d78a329e0f196c32c80de9dff0d2ca1444798d56195406a86eb08f2414a15dd18505753bf637a83fd27851e061938b08830306043c04aa38d362a8a424c691109111e632a85ad08f1271630289c49b6b092c735447988f2141421891ec88ef11dc6da495791b2255c99d4ab5a1ce499c99d4ab3956a5084559438786560e1a440c209110139ce8838e728b8f18e414189cd0b8d3bde53a820917f521ce7a990fd0a9621ca77ac3270af5036e06d819c9dd715fc76d4ee783be4582766c6492335302e3568c0a9d97311c2744ec7a6b61d6a757d0270cc1333667d84cb2606036c8918574856712c433942659da6099437540d985663cac06c80dd0cb63332311c6231d5d06462c58190893b35d40268206892f127424b49d38b1a274a75fc69b0d32309275ac6751cd5385e70b84e29d5f47a4375426f878e3a941374ea9982630042588c0c9d4b0f040fa83c69d3707b42cb4e97a44e13a2748c1970a5a131c2bc4e6b8d2648aa724c485094137be26090909b6b11e42d68e029a8b0ba4179863d046d347e04882ce831339ac6da8e491d2235140c48d1e9bbb4de469b4d659d523a642478cbe992313f428d4c879e02459c50a49cd9eb60d5429149c59e02179450a49bd81fa4ed218bc317056526563188633010e096a4bfcfcf228e10ea47dc8fb1aca321c1468dee91f7384c6488ddc914327344de897f11f622844ca89c49b030b449764ca99cea36046544e439d0639e430b8e429d2741cc8b392589cfb021c2724e7b862219821c0c3810cc539ce44394610c7e4e7c910804f002e50fc05580cb01ea134479349efa27a2c3c4f7496b8d321a6c5f641e98a9e07a44b54e71a8c2221c9e5812d02662642736cd0b1f99394e92183d9011d3826348875b10ba1ad479f90af0a9638226dfc6b510ba36fa662c557198a) (ReplayFast.packedGroup 6 0x4c842a58dbf19c6095c01044cf96ae1aac004883918121a5426786f107b205fc39b90dd14b9133e5ab86950afa05fc2678a5c9acf1a3c1538ce2922700242d286ab180e2d5c15e8b0717720d448f789130d1e32543968d66960f0924163903d26fd244e95a840512252afe41c800895132a2455f8327160d3b0e301926a9467096412b80328443016c03f84ef0fad04961108125051250c21aaca3328de2d3c1248b0686270d541894a4da8be2932757d331203137a612e83829ad330c45d4826b15c102961e686f507ee02947a74c498d2648b4427823f105e35a21fecb3307fa3b22540c695150211aa461c2570c7e230c2f78bcc861b31241868c3e9ba7022426c4d558c9220b2171c3cd01b2169c4b682ab279a0b8c4e7899d220251c476092cc9aa7092c5554ce7847e231a646cce708f9320e34a8dd298e30324063840e98df17948b34c6d847e28de9e580208ebf08fc27ac54300410a3e7c587d30a8a13d4a3a8734851b1d7c146828f051232342a08c6e851f320c2a08c6c851b28dc147828d1aa507be0f781f1242d1dfe3bf8c0e8ebf37a42a08d550ebe31c2542cde3150a0ca455d4de38656378a74bc65507d10c4e71f831324b13a2606e90069d033d6c71e82e8861f0c3c6644de9991a37a2736c3191d1a38fa735d07322ce1ba2724c53109411cb6286872c9bdf387c27a8e268d8b180c3624a8986560ca45444619854e0e0a178c6490b461862029c2f100a60bca6dfd43f135d35f675792589adb15f47c842e585ca42e26b0c64104b217322d5c6410b56095c2e54ce38d1242844af4bbd99c62ef26acc57f265d32766b08c9c9a9f140c9f984e28ad715ac2c64cdb99b616aca044d0b8b46466a66dcdc50bde336a644ce71004131fe34d8b6898e7149c93e92bc96b7141478b4b3b8e124c42599d19126212cb634a8a96962f0f3495b4af18e0a385a408c8110b25232632a88c895d30f447a64ad796b64a2c1258af0956b3a5c2894ab383062dd2557c1830bb52ab6524858d1201130626093ce935f49d44d781350a7519ee1a88aa3079a19ec202881c8047008ca104aa99e0213a2011c84300452a8e1a8840521d92a060d48fe094cf0944322435386a61ab47b182828c8b1a4c32249178196144472447418a4e245c88392370e8217ba526c35113dd28ee2bf8aee946716e45404a2d8552062a4e8c08501020bba4dac993205603ec275496b854e5002496c083010a0204a0182f090b304c442c49178a4e1e4c3a089118bde14e2461c2e309820b64274412b8036065409592f8912304c429548498f321ea42a4480f8552227a3a6c193078d19360b581652251062e953818a8c8b1d6c48b8e6a8977162425d4637a43e3d921adcf030e560d6c623426d92be09b20b6c3d3026205b40e546338dea0f4c1fb8b190cf64b744e886ea8c47142428586ee814b029457b45e7945a452415880328bbf00c486545b39e0e21f22a4cfc30a92176a2d8c4990a65130e12e803e88bb155c55693d688b31a4c1288ec8814f18ec1e682ab040e029c05082e3010226744e78ea512f23c1c25e863284df0ac41374433a20e31cc7ab441f8b6242bc6df40d9898601c4333868901b10ff63238295229107a6017819e83033ebc0108181007e0ff453381e9041235ec56943fd9f5e2faa1d7c357075d07a634882ec830306042d88faf16c1060620f8e09080a0d440c081e907fa44640bd8faf10ea048c883940b0d223f3443586771e6a2b5c7618ad087fb5044a058eb483d3060443a8123220e5044a05841f093a28cc1fe820903d2040c54241e983d22c5a1fec03f1f5e2c0a0c0c3fd08b2117463f841f07521a4421985171f9a21ac4368f3f0cee1a6c41387ef0a963d5c51f8b67125a12c496d92a9030110ce63f841f093a3f345748432883f16cc20f8691281621d409191071f9a19dc34d8ad7155e28a45658ad08b67107c28b86911f9a3cfc33b869b0a963d5c5a18b671e4e4b6a20fc5b1083e18f434885b31f9a1b2c79f86790d361ec42a58f571822507c14a8f27076116ce7e6869b1685107e20f940b15d231fa20fc41f0b6321d44478f3e883f107c34886cb0f8e28844a48a7a88671a6c549441f807e107ca058fcd0d362d2a20fc03f29823cfa1fec6911b7e19d48cf43f1893a145a1d7c5b507e10e5601292ea870716c42ef43718b5a230a196c6891af90b8e2d98dee85ab1a54804405da31e26d2026c04d00b90a0e1fd839480c30214030418b93560dc206cc4330705023e0ea818a807f023c06286f50042023c1e980d905060fdc16a915f0d6200fc171841f066a1b9c37183ff07a626ac0078d590c1a3a02183c507136500fe04783d301b20a0c1fb803f05aa457c37a82e39dc20b8c02b81cc85ab023c06c828307ee0ffc1e986f50bce10840988d4d02db4eac29c405783a204449c8403f85060fdc1ff80d90042023c1e986f50d624ac43a6814702da0cd48af803f128616246c489c6807f457c20f82bd034e183418c829700ae371c6fe8e291d1235b44e58edf060e075c27682d505c6391468a807d007e0394801416d811e0a0c1fb83fd01b20f4c37a91c502da1aac4a18589138e352404e8ced1a8905b6010808f07a6036435891c505060fdc95883d90c1a0c646858527065a271c672817b02da1ad442d88610f521c2455985db1e71)) (q (ReplayFast.packedGroup 6 0x1ab436c8e0913020eac178875f9c122ffc5d883db17ad102e62394530816352c1c946c78c12471c75343ab91f62ff41d58a7704121b1c6188b790d2a11ac61446c791f62ff45bc8695075629dc7ab86b78a963eb233ec1970d8d0eae5bc83ab1771185e2cf8c4887571adc60d867d07562f543c383730c2e0a545c58c390ebe3d2c618475f8962215488246b78cfa0eac5ea878706e62e2c47d8bfd142e2de441a86cb0ebe1efc3d08865175d19f647d8bfd07562f543c3837315ca0cac5bc823f0c2e0a545c58c3903ce20d4365886b07b21efc3d08827083249441b2835f04022ebc091867d0d6e44a491f861e8c2f23ec5bc861717fa32bc41e461791f6185c5fe483d87562f543c3837317160f3c1e08b790d160d443658baf0f4220f4928478796f21a5447d8bfd07562f54012911316511c1e3848ebc8c2f0cac57243ab91f62ff45bc8b0b0c2e0eac5d783db07aa1a544358fa10d963ecc10087868c2f23ec5fe83ab175e0f6c5bc8a770412220420b817b03061efc3e28c310f32205c7e1812310e50eae5bc83ab11f62ff453b869504122a042338c310a963d5a1d5cb0b16f20d1c34a88fb17fa0eac46386cb1e0a08fc3e38706875723ec5fe8b0b07aa2de434a86cb0f421ec41d58bd91f410eae1d58c3918362de447d8bfd0d2a20d442286cb0f8e1ab450088410c2d28061ec86ed0dd615f43238f45082619a230bcb79068e3c1409191150fda2c2c366939902e602240bd84d921ea185c14a8c02908308046bd8ae4875721041d583d916f21a5446386cb047e1ec49ce8c04908329dc1d583d916f21a5447d924317f90eae5bc869511f62ff46038a7714020a5492183ab1081301e60386ad0de215f45858b79068e1a541d48f0502463e447a2854b04024e840b94c078c8e3b4c5bc4a0196f20d1c53b8c071402060c6188f051813048c8834c0796f21a5482e4c0596160f5431e8b790d2a23ec5fe82eb063e3b92601cb0b07aa2de434a88c7106a08fc422919505d5210647d8bfd16162de434a8a77118e21b40bf823f0eae0c7c4204a8191f62ff41048b790d2a3cc44358f35150230a2585cb2916162de25ecc2010a911e1e3d085488ccf199c3c38dc096db268475348fb8dea23ec8e488fb25622db23a7c5210e9d2db661a8b79187244544118b6c97171a545bc42cfa56609243ce878d059d23ee5948b790d2a23ec5d7875b1e5e4acc5724b6da27e2b925abc6411e8523c62bf886d11e2201c1008b8a96172d5c46348fb96f21a543cd8b6d16522c2c5ea8b79068e23ea5dccc35070a2b925c7c24925e52db650b839f15d12d5e1248ae496171ab45854b3b8d2a466c33e8f04961725a48c6927691f74b2c572428d851a23ea562cacf16ca092458a4a8389fe2a0a55fc5211ab129764c8940894a3097401f83cb19e1217642e93e893830f2c1a8946310f5244e94b878e90bb1e3c9f3929715e51e9e7fd90c88f1f2b8c9f38b268d8b1a4436243e787a60f9a3bcc69b02511d7e1e792b71412064c3af832525e91d7e31f89910b951b16365926f1f990ed635386c482532d5c1da8bd902522e3c356875f17720e7c1c6475f876a2f640948b8f073e2b141da8bd902522e3c6c5864713822ba458583e9a6fe2cec3ce412987d204a458543e9876a2f6437a83e92392300a39bc0251e9d04a60948c050c362b12332c23f2086008230dc32704d63f2495943b5958a0ed46038129180a133e324869526150ed61f48c03025230141da84cf18121a6435a885b10c21e6438493051616184470c823f1f623f045c78aa31771133e5288ac5076a1a542678b331615133e0948c050de6133c5dc88ab0ca62e3a267c3e9180618e487043b587d2300c31c8129180a191c2918295099e2c2c1948d5118121bcc71f83d9082a1efc36987a9076a41b45dc44cf87d2300c4b68bb907d2300c29182950252301456284cf07b238fc604861124ae386442d823f19d5133e3d3906c87d316e40044129801204a432384cf16ae0fa45628603181217f45858665108a211c418885d0d6a19d432a8c070c360a5439b8bb9079a4ad239bc3e90c0630240948647158a2d5c2fe8b0b0c821cdc3af8fc08ccb04a432386650252191c5ab83e9158a180c60485fd16160cac8d78bd88e6f1e74384866506563c545ec45fd9dea2db498843e996ae133c35785a50252197432a83e90e6e0d44202831d227617f464a8fff256a17243678e8b24751cde58581290caa301c5dc8ac509eb0c9c58344cf899e2c2c5628b8f16ae02ee34a80ba899f2e3c1f486031812439c42d8799099e08fc9288b56899f0fa430184f518110fa63208d2082532afc6048b5702522c2c1f4941118050fa65ab81291616133c31c8523052a1cdc35783e9158a099c124832725e64e043bb878a8e6f2d5c0948b0b171e1cdc42d879925662b1239bcabf1812439c5c74129899e04a435587368253133c31e8009158a04a45dc8b570d5e0fa4133878f047e3f043ce8779280e0a441958bd88f1f0c9426743b3849a4bcc3c58f2f10424b2c33e83b28e6f18f4a138f5b07d1133e56284cf17b2362c2678bd90e6e002435586f5232e47c4375850907ee323239bcb8f099e2f645ab826700121aac37a88390dd630241ec878f21cd133e1958b570d2a002441c8c091c12244c58584cf18120cac4e0817f14ba) (ReplayFast.packedGroup 6 0x155c7128131015a33f402084d508c21f2c3e887d30e321dcc64584950296387c5128d5c829300ec0a1c019021b13ec28c40e19c4e13fc28c403b8076038470f927501f73f8c71440e1807649d471284d301f636ec70e8f570912110c2c780e11c4e143c2c681d303fa07dc0fd83931b2235740868541027a1cf43a287cd0ffa117c20f8552822f123408740fb807603ea087d01f0ee503ee7128e1d1eae3bec0dc81491c4e36446ae853f14220fe201dc4d302be00ec6dd40e1a0ce387c24481290a8214f46ae8e2703f64d8201dc01902c6322c70e80e901c200ec64888bc807703a4070803b00d61c443e68cc308c2387c220906681c300ec243849100d6328470f40938c9e38aa02ac7b31b21006600c8e22806b05646ae401981c203d407d8cfd191600d400c806b117a024c71581011c1a03ec64580f519fa00643f29371006a0384035848718dd00660498e2b01f6006445e848718de38a200cc0931c5603fc6dd81d50e2a1d8c388871d0e1e1d1c07d8c8b01fe36ec07a8cfd0202383407080c9003234a40d784571dae08343808dd9057a104c7059161045a386c1d483412082364200cc1011c1a03d467e80fb1916024c71587110e3a045c0d2814300321c4c02a80ff1b76038408782031c16280c3808def034e06ac2148d908407134c0498e2b019618ac7ab84cc834b3f9469582bd0582376437d8e0a82870064780844b0e221c74387877d012638ac07d8c8b01fe36ec07a8cfd0202383406384930a2212944c486151c160bdc38082c1034e06ac1508d910752043c0ce41178e221c7407d8c8b01ea33f40808e0d1c42050c70f811709264dcc70e84d5218238cc69582bd058216e46ec8e011c15045e7108143022e387a0a1c0191c4a1c3c3e980931c5603ec645805501ea33f403c80ff1b76040470684ef0e72361c29e81a4822f388400c87110e3a03d467e81011c1a045c0a18e1c822f38940498e2b22ce31bc09485f30d92153c5664019812638ac07d8c8b01fe36ec07a8cfd0202383407080c30a96075400c8d29022e12441018e211c3a31bc9628f2d09aa4dcc00f800914ba2b0a101c0e10202383407a8cfd01fe36ec07d8c8b012638ac2a581d5003234a4a7f811680331c543b187110e3a1c3c02a8c4f035e115c76b820d0e02376415e83211c161bec7c880191c4107560ed81d9034b389c0a7c6e71c35045e70f87150ec6024c71580fb1916015407f8dbb01ea33f40808e0d01c2045c2778def1c421b9c08d8e1b1b22104c84d41178e1e01e46c38e1b0dce389c1478097829e3572049c0fb191603d467e803501c2024c45e806b0126387c27b81171c4e040470682fd01f6322c02a80f519fa01e407f8dbb01c21c3c04b881903aa3642049c0931c4a045c7138e1d0202383417e80fb1916015407a8cfd006a03fc6dd80cb018e124423e93611e0211042ae8e2109e6135477784b31b221f9c04b87250fca050e19390c0822f03fc6dd81db01ea33f407d8c8b09f203840808e0d05fa024c7128e1d00aa36143898e290932045c45e86a91fc63c047108769057a3da208bc7731915024e70e81011c1a0bf407d8c8b00aa03d467e803500f203fc6dd80e1091e397438780931c4e13e40ed88188127038408080fb01ea33f407f8dbb1c3a322c01a848f1cba080c38a87630e221c7438980551c1a032c06480971b2206ac0ea86f90e020254049820d053e36147108e0b09a60af42098d2909ee050c8b088371c36014470f83b90c5a189468d844b101a3acc2e240978e221c743878e1d0202383417e80fb1916015407a8cfd006a01e407f8dbb01c20b146c388191c36075c6ae8117012e1354710856f0ba206940d38701077a382a04bc097012a0b040d391711c150b162798e210ade3c62101c7170f2a1c4438e87131c1a0bf464580551902376422b8d2b20660b1469484d5034e06ac1988e211b22080c0888d85085213e471346a980f2322c01a8c811b5115c6349886a8ad31bcc352925921021baa260c6f3071d0b1e1638cf30f15009e09d8973004d102e0e7829524210efe7e187971f660d1c1ea889f112e0a5418f83b1225a05ec1008568872b1b0472f430f8d524ba2178c63d07aa0bcc7fa80a31459094e35386c2846f168c766420f95921982097cee3025e44a41ea85690222020c47080a9041e227c44a8a331fb2094c1ca8f64841f083c097912907aa15a4088840b010602a411b8a3304a64f3c62383bf23ce450a11bc12f22520f542b481110816020c11b92f51322030211bc89706160f54097856922520444107840b11c2065c2b88236841f1a0c060820f025e44a41ea85690222102c04180a91466094c9e782f123ce3d92178c12f22520f542b48111010628cc6e286bb041e1a0c9e686870d0a0a940c78b6d13b21842107c687025e44a41ea85690222020c47080a9113e22545198fd91d4e094c84e830f1ec904be10782f1025e102e26085a7279a510c519880f00650bc610794431799083e1078ea6842b518466d420f91c251841078ddf01520f5451993a91231083e10a820f11c202a41ea81a709a6190415e802b1b8a16a412993cf01823c7450c84fb1f3a410c55a86c7090e4b0c17882a5112a1724808873f074e38241d5840b194e21bc68685d519f9102e656886f1a2d0bc6255802f26d605240ae8ef90816))) (q (q (ReplayFast.packedGroup 6 0x13f47114003800636ec0088151000636ec0088e1f191600ac24681551c4900ae01d8d29006e388c01e81a7005600d47108e1f088e016c0018dbb00fe043c39c80b919fa1f747bc81bb0e3236440378de7021203ac37e81271c1a09048538dd9009e138201ec02b000636ec00880351c42387c223803b1a5200640a88c8b02aa00dc7128117091a33f439c80b90fb21f3470e87fb0a4a134c2a99247030100ae0018dbb1c3e00ec0158e250a7a389c7118f531df500ae0018dbb02aa004670f80031b76357401580110a8205a471240118056357470f80111c4e000c6dd803b1a5205a471281ed1c39004670f80351c42357400880450e7a1f843c2855d0e861db438e8749000636ec00c81f100922504705803d00d61b9c70d80551b22067c442801b005e0f2c4e74055860210440ee9086807b069c01e80551b2100f60d380031b7600ec6948083037626e467e8e0d007a039c04a4055800636ec0f880191282382c01d8d29020e41fc0a740499c3e00d4710844709de3574008804908ea011439e87e1096a168c3c287430eda1ce4243802b007634a4083805b00fe00646278e2b113219442e9902b1bb2010c37e822500aa15846c8406b800636ec0f880190439015602d80351c4201fc01d8d29020e111c02186fd043e000c6dd81f109de1f8425a86150f0a157400c80551c36078c035821d007634a40218f790e3a000c6dd81a70376049c67e8245013101ae20883eb0752085c0d04055877a4e32022c0351c42387c6ae801100921ce4243844709de00ac01d8d29020e016c0018dbb00fe00649c7813f0e6a1c9ca1781d306ce389c6c88e1b205637640218045096a1f8c37f821f0446382c12f912f11d20c541de8341084a107421385890dca06846a282dd0389011600c808312ca000c6dd80350c2a0112024c03b1a52041c01a8e21088e13bc0018dbb00321f543ec87e11e1e12d409f87350e4e50bc30a83671c4e364470d808312ca011644c825f225e0ef421386e5057500ae01d8d29191600dc0088d5d020e00d47108e1f088e13bc0018dbb1c3a22f4162802b1c4e15047128e231df615743c287e30f9e118c2dc8e2909320022008c03b1a52357408380351c42387c277801909a6388c70e84d519fa004445e82c501c100ae022907b0fb21f747878719016a4e3a008c03b1a52041c01a8e2109de000c6dd80491a5e1cbc0b481a71b2238940ee84890a82453400887328007388c07181db006a388401d8d291c3a0114001802b00aa121c24d84911916387c074806b0e26088202ac02b000600d47108e1d088a00ec694804501c613c40ed807f0032144c28d84d309fa387c02d80e50fae3e543e78461117a05640a481d4805706e4071400381c6006401580031916015404793ed1c3d023e0a480e280ab125424d8e1f0a7a3892001c02b01c6000c09e8e1f0a7a02b4712400380ca00d400c8055117a38a427e84830bca1ef42f48e2b00060c7418483031c361edc70540558076387407180551c3e542c8334055807634a402280b700d61c3c17a80351c4213c400c8d79051e173c6ae805501261404107800880ab00d471081f313fe0152015c0b7007634a470e8045006a38840478d5d0242322c0a1802b1c3e22f40d5402b85ea006427e9067090600ac84c8e291c3617941848e2a828700ec6948e1d008a00d471080e309e2121c035870f0fa641ec70f8491037104860718121093606e2090c08f1aba050c70682f51c3a00ec69481210212364404181f310ae387c0948489035d04860478d5d028638340d28e0b0606048471541a5811e35740a18e0d05ea3874071803b1a5202140908e2b0612386c0fc88571c3e06b40d281af82b238920d6c03b1a52069c0d7943b19f9050e00c82fb05ee0bf470d8e0b1c560214822408f9c3a00ec69480e32792050c645808f19fa264c01d8d29020e00d471084f1090e12541628e1e82873c3c38a80b7007634a470e80450032019403588bd090e3242086c38f0a25038e10180e31c4d039607280e9178e33f2071c0191c4613fc28d8e23015b126471440358406388ca7f82a119fa038c6dd803b1a5206bc7118e1d008a080c0a184d3006a322c45e80ac81c70064071829f19f903ee2ae84d081c7080c0b480e3090e3c0445e40e38076080c69480e31b2206b40b48c8b1c3a011405684d30219038e03c8203007634a40aa8d5d020e078471381e51c4626fc17a80fb1c3e37bc2a28f9301c605a464542c58e6a15143a287dd20f50a8600c829f9c4613ec26e8518841b3c1c47c4203807614ea0f6c8af1e220fe20dcc58f1c49015601d8d2903da07cc02a8dba81f7112c07d41aba03e01aa086c019021a388a047c03b1a52041c0d7803d0e764f2201ac4d3095613740d58e1d19fa1c7c38e807901ca3e5401a8d91297a06e201ac03b1a52152c084808f25aa1c9c01a41b9837207dc2b7936083ab4f246ae41b99c3e016c01d8d290032389c6f781db02921ca49c782f51aba07cc50c41ab807634a426984dd1da233f20d2c3f9261e45320a4c53d0a8a00d4712413d892638a2056c77301c6424a04bc50d01bd00463e98f8b08de004409e404199a6139201dce23003200ec70e804120be145470f8e27015a058c45e81290a8a025a056ce271c3e3894244853d0251010670e81491c42111401d8019090e) (ReplayFast.packedGroup 6 0x3411c84950de61a9403d807d032a002c71f80af00ee0e8c6cb40af80fa01ec6cc876b0c42189c0e2846d1afe3654209897b21ea248203bc42f0ed6527c2d086d3038e14e2005c07b00fa003424a8239032a1dac03b800b1b3d01de11c8495001a0654373832d00fa01ec6d081fd0ed6127c35280770b1a3c8c26381bd0d1e275c05789ad18e106f603d807d0b5a16d43aa85031b3617547508d8e832b127c37986a504ca18ac71f81fd0ad647a2006c2390de61a9424a800d04ca18ac92c8e3f04be47a2006c1950472070c37986a50da607040de811b094a00320cac2390386046c24f807700f201f490b9259204e07d4310840f190a18dc0ca8cff06f2275c4f786608387127c37981c3037e1b4c26f8de10c42046c92c4239851208e40fa93ab26a108e6144849504721bcc352807b00fe01f46ce82651e5647a418a801d062e49645c9863b015e149c78c431780fe01ec03e8d9d092a0a2437982390dce3b546d881c51b06369418b858f1b5d0c5e03d807f0d8236ca144c49504721bcc352807b00fe01f471f84b31b3a36ac6f58265062e3b547338d93045a07142368d8d1b06368c1448413119512ce90b8ced26a108e637986a500fe01e403e8d011996099411c92171c7e33b476a8e6719bd08e637986a500f201fc03e8d0104ca332c79591e90472097c68e91dd1a1e1dfc63d8d19067233a42a28d071bc6234a252c07900fa0e8c67f44a3a2020aac1ac83c50812083224dc97b128a248224ac6f307aa11ba249c78d21e511d623a8cb513f601fc2498eb713e1124e65a86f50532252c40487b1128a43c44cc4491a566239a241d103128911d603d8079196a252c23a8999128a1ebc3ab8483116230240da448387a61bd423744758dea0f2c237c2990da50bc60bd8f4083170f541788bc10315118e33193370b2106c60d887ff0ac91186531820917cd117e0548ab51d4d07a64e781e90789115e5598b46888f3fbc179444380662674a074261a4f60982220c613094510c64be81cc884f2b041048a2e884b25ac1b9440b8b3a36d21fcc2110025025e0f8809687eb3d6c71e82ea87e71a943bf43eb9e02419c27243b79d1a3ae470141099ff604221c9cf21058505de20e817686f7132ca274367864e347a18cc3191c7a10da1aac693165901562a78054815749d4739863f02663d5c055405580aa152c1b383551e790d9e02a841f23762e7a02ac3670246015443a851680ab0d9c09981310246152c348837b245a08fc4368fcd10ea3d5c3ab869b12662d9c51f8c1124ea2b1c1c189ad04f60154153828316863d745a5437b86f60d9c0918fcd10ea31fa1bdc37b06ce04c42a5869105ba4f5411f854f109e3f34362882f0cea19dc5b38a3f1822237c961892916c22b2c5a1437b86ce048c43a8ee886cf15442a792d102510d5614f82dc868331fc7e643318d5a0f3495b8405256a48ec0fb88a10dd50c862f2906f24b10c6e4bc8cc8801f27847ec800e861308941939316860f15342fa43039e5e4912180c6490b46176417dc83510510bde32491a485eb46bc00442e39e7e1b142a5823f05bb238c01042c5847e048c44380208577169ca0442a1953e082451140538d9a014c9cc429f847e1b12003c0071391077637a81dc816f510c05b428f9c5a3a02142d461179909be1ea892c80bf0dc402f40078cae001a129ccb71109092e342831a848b28540224241873e3a12112c21d2576080a110c3391ca1087610186a50442087488e422184062a4434a8a271572082410fc6f30d4a20d47d08845140108762ac8202841f148c14a8eb084072b340fccfaf025107ce34a875b049244e20f6c3571541079671a819e83c715647a941e18b4646d20eec3d107ee1cda0eac12f05c5074e37986a50cf506ee99d882b108e4c4205fceb1017e4c1204cc6550d5600d404c41b98d2a240a0d9c13b08621cb20d7ce8b287902de05b8324835b34cc3608d3e835708fc64441a5992e1b04651416d88b609349028dfe82d30e9c00141598a6614ec346852904de17ba08bcb75022e2dba0a8c589060d053e1c28ae0829330bc1268ae0822f045c5b240e381c62bf20a1c3d100c504fe2908eea827b1bd48eb41278c0a1dba090c60304a5047e421933a822f46cc28b410f86a206ca084c3f523a9041e1d58ad908d22b32075d3e5151a29f41288aa681d30edc36940e590ba37f2071cd53175903861528b6c81735024a30811e81333bf404c40b78b4e01c412b8259288a131c01940b587960a941f983c4815748840559225007102b613580028133169431c8f2522c2172a04acc732795024e3498eda811f0f448e5887a80d70f54054840b113d016e34a8249166602fc76440498c920cac66b404580b601ac0228049282201bc8aa8675267e16fa037c329064e2a3a035c05b00920114035806f1ba2502c784406f865636e4575406b9b7229ea02dc35500b60cac1948eb50089016e02d8049008a0154a08837a80b7011434d915480ab2a4c1258aee80932a2490d9110808b486c42780450e122c9c9898ae2808b217490d884f06fe00f43848ebd15e500f65608b55070a2fea01bc527006d00ee14286ab0e4100de0c886f5071e085c0b640358dea3952015ca431d55006671c8ead0baa3a8a008d33b17ed000e0088003027a388a008ce230022006428d40118006)) (q (ReplayFast.packedGroup 6 0x2bf20a8c6951665040e1d581030c9203f2081c64915cd03f65d885170c362caa05ec43b01630574264402f82a2040c37a86ab0d5a0c6421c843701fa1a943438685235e1b4c19d900f1ff60c2c1888a45042e18fc5df86390162055401f825f005e067405e93d50c21097e1d586390c7e000c24284cb0bf6237456241559ed243541bd415182a21bd435586ad063210e4352860d1cde055474d415182061bd435586ad086e10e43528151175a2aac59f824d0da618349f08dfc82a303f410086f50d5a107c5cf891f0afa1bbc87e8151062231da081c6f50d561ab418c8003086e0c7c3528697020615f437786470af608461d58d690afe09f2081c6a505320afc54e86ad15561bd421c84370d560c6412f8a8b0d2e08041448103000635a4162925315c6148407e904304223c6c0588a2f1a2625440c18ef90dc214140bd8ab7142a1d2a162c6a5153a1ab455583450a421a0c3cb87a11ae60db42d18ae315ce18e44de42bf8d561ab435286f50632000c14c84390402097c34b8289020609ac59f8afd04920afc12e8dfb1df21b8431185fa857f1a9414c86ad0dea10e421b86ab0632097c57e869704020a240018d690a4203f48218b9b0422293c05880911a26254477c86e10a0a05ec0c18a150e962e02108c6f51dbe084431c900f1cf60f9214cc6ad0d2e1aac35286f50872080418c825f123e0a22081c6a50d5a1aac1d582bf058a0a640818adc858b040c5b942bf82062e9a14cc6ab0d4a0eac081854f194a2c82144c31905120eac56a8b1b16d62e841248fb085133f3413ecba3015a2b6212fc6f50d5a1aac13e841f051246bc12f8c2485131ab413e841f0dea0a248d786ab04be30b2144c27d0402040a13ec6f50d4a1aac1d591af04bf1a94355860d04be3a1c3118ef884e31a0c060425f8d4a1aac3068e870dc227e211cd45b052d07a696e8cc1079637ca0d0c1a1033e006c0f441ff8d2a51b20f1c31f027903461fb83d30dea0294155892710fa02741e281f71e0d02be41a935480fb0c9c1fe407b908a24ea03ccb65148e0244579400d9e0e1b8c0ff400b801a02bc4228ebd001602bc42d86b50d36078c47f800b015e216c06886b50d3608e403d807d1546261446989e300f224c20f1c2390c72002c057885b0d6a1a643aa85ad13d6002c057885b0d6a1de40059187015f02bc11c81e304be1ea400586b50d3624c44a28984815f097c3c4800b015e1ad434d88fe84bf098c00541c7864a08fc1b2835f02460d0c14281c1816e09c2057d10b001901fe1a892b50b920f243678e8b057d01de2d286ad01ba197c13e85f923da181418e400d8016003403b869d0d36256a03bc00b00ee1ad2006c00b00ee003405794070d6a1a643aa4079849a42fa03bc00d001601dc20f807900fe1bd415e88cf1e2501fe30a823880f3002c20f885b10621ea403d807d038242dc87c87550c8e01e44b389051dfe1bd43558e55131901e6418807d00fe187c2cd800b18da1e643c48079038e23ba03cc07900fa0b320e0c00b083e216c3cc878900f201f40e0896f140e242c28b91bd058a0b320e0c00b083e070448288ef0b4e28dc42d8799047e071e92888ec8383002c20f885b0f1201e403e82cb059a0c9c11f832511ad01de006885b278e216c0e0878900f201f40e388bb235e01dc47641c790b607043d4894510c21c244e08d8b0c8e231498891af11e507063d4893d128a27044c6400d9242071c47b807900fa070442d8789001a0b320e3c23903c6071a11cc00b03eb015479f41e3954603420e3c1c110b61ea424d41c599c644ea0e0c00b0d6a1a6c4d140d19c12002a057c0550d7101de19382ca8017002c23a88cb001611d4490807712aa034447b8079059d01de1d680768017034405788b70016438c3ab87c5127d02be005820906524ab403c807d1cc9002e00588930d2a11d4005889d01a202bc44640d180ee002c03f81c10de60344452889311463adc14c88090f622514870889a81a301dc37981c108ea03440e289a921c61d4c3a88f2f1f6625144c5833112c246f409185590a75071623a80770de601fc14c81c513463adc40487b121c2126a0e2c07700f601fc87182090ea21d5c79a87c51426159a068c07b00fe01e449b89211262082429080d083871bcc19841c1838a070403b86f30386246a0e2c1c100ee11d437981c5038625ea0e2c1c500ee071c87182090ea61d643ab8f2f10361f148de841702460f6490b857d24164ee20e3c0770de6070414c90e10ca6253a0e2c1c100ee002c44d86f303870f3423741c18016070444984830246078c03b41c1838201ec03c90e31ad61d447d9894500ee1bcc3298914838301dc005847500f601e444e8921128a1ebc3ab81b50246078a0dec6930d9501de23a89bb001622c416486951295002e005894b00ee27ec34a8ed900f63f844f84077801601dc4ba81bd141226620dec00b12961a5482e8944815f01e403e87e880ef002c4a5800b00ee2434005869500fe01f40578a1b1fe2282c09790e913b502be00580af13320d140128a0b02ea1d54350819593be3c1428f892a815f002c23a89bb0d2a01ec1ed905d1fed01de0058475137601e403e849109261e72005c47500161bcc14c8d62801b0924465400b892a1a943798239001a002c92c80770ed601ec03e87711b3d01de31582648017) (q (ReplayFast.packedGroup 6 0x3da486a815501b63842015cc89042a4f548d7927d0a26149c95e8feb0a461b846708f2900550b8ea4f86e8858b0b1454742e1967e09ac54e42dd884e0eac1358b8d0412293a0dbc2dd0afe06da16ec2cd16862a4c2f68b3485b73f2c14442cd859a2fb45b5869520a22b52166ccb5059a30941d582e316d50b361d58b6b083e0a2442d879915aa09347e089c1179108de34a8236858f092446342c59baa2cba125c051257901fe294845480ef169435783510d1e092c2028077106e01fa14fc2570c310a4634683432505098e13182888497195431c85a506a21014125913a85131ad434d869905120a7c5b5829116d10a7e35a86b9051201541628ebf053e0c92162c29105121ad434d86b900aa501c5f58f3306562b4a148c6b900aa19547928df70a960b741168ac685130a2435a869b0d72015434c8b6b280e2d2c1488a9285131ae435a86790512223c1b042898f4206f213ac25d030109be31f84ea84cf154479f400b80163e0212ac00b0f2108a671683f4841f4c3442783250c8e1e3411f820e83c71d6c181832483bb467413741d98c1a09d430741c78d2a071a0e8c24906cd071e1939110823f047ca1041b7966e2dcc54a85ed168906ae135832b1c1d054e1ca8e628217042c3498385002a1bcc352830715a1042e5b386a512ba2d3454a832b002a153433f92bb148104264688108817f509409e4015802a042c05f4151829a054c0e84149a31a043a085c2e3051102fe00a80bf1f5e307a05fc28928164d9c2a78ad0802b02fc14481b7181a00540a4810b179d053e40988450b2a08040f186688217042c61986f50e6220d436588290f420cc45d4834515c237fc99d835f185e0eac11f8f36829306dc1448c0d021630cc398875b10420d1c4638f05047e0524617913f15c1052632081508217042c09cc14f185d03461fb80d10ccd042e19281dd19ce2f3a00ac1b7017e0a245fc801515c2042c11f8385185e231c49d8bcf108a1e640e3410b95c20c941c28c2e80d701ac386833c802b06dc60680bf051230cc00a8c2f02162fe4570832b1ade4a3c89f8649104a1f1c3bd87a11af63f140ec8228821706dc1448c0d029200560058c3317f227dc15e87310b7204e41d586cb10d608dc3d082950356209c5e788d9079a4ad45d4834524a2012497e89e50086088c12a810b089200520d5c641068e231c782823f02a3048c66240bf851206dc3988267017e06ac6068bf9058a0b34163876f0c0a148c50a83ab231a05443568351080a0e745ad91ee859b2c945fc864707c20b2e3988834858f2c941b980af14e50b160db80448357099c15f8f32817f06dc14481ab008a02fc1628021064a0afc96182c705962c8c46a8b208597092436242c795be235456e42c5817e2c945e78bf906524bfc1638325186502fe11f829f164a2f3c5fc8fc106521e74163878d0e1202fc61941ab97760a240db8c0d03560022133c289036e05f4606800904ce2eec0d5c1ab118d099e0db8c0d0e6227046eb8b9082fb099c39882c505920b2c17092c3059a0b6c124817c85c300fc11f82db8f363f047d88b7c85970b1416483cb0dea0b2c16682491f622e7496c42cd95f2233443b42cb954a19947d842c983d62ab2162cb2515c20b146c5864713820fa45e742c595c22c941938ba902a20b3c1d58099258630cc60b8b0701222f3c1b98a7284cf0b145928ae1185e0c9c1d9829506fa1dd49c0826705922ea46b4928f1866195423b8c7885930ecc14a8969179e0d1c27a83dd1866501c1d542c5858a2b5c6dc42c595b62c7c12485fd1f62191c6c58ba4851306dc5ba8a9505122d34148c32b1e650a265ba8731127208746eb8b36843b2924480839f15d207ac2c641b7851206dc10e8cb517b5087614481b70522087414481b716b20a6634a905085230a240db80090de60ddc586832926922d620dbc6f30aaa3d846f68291169a2dcc54a832b036e2d144558653166d06de3798f6116e64ca45b88555152a37b45a6832b036e4d74893823f079a074c7628b37257601241f842918d2a15546f686f31ec24ca49a4831f057e0a4456d8add0d3e0eb455283451abe08fc1628c6905310b162aa86f31ec22b749948adb0b3a2ac44ea887f024614da148c32b17ea2fcc1ee8347068a0a4215fd315150e2c1214cc2f715bd0a465da81d317110a263798b6702524ca42aa8f61183e37b4610859d17d210b456841b7836e4d745a642758ab637b2114c2911f8208a418283ef087a09d20d2c1a5193d02be10480ae84fb112c229860084bf111c63342398a2e093461b40f9833e03e405e41bb894218420c4cba315b2186c58e415197522b8430d8b2481fb309c6178ed91c7502f637a80fd028603f4356802f0d5608e437a8685020602f437a8333066a198406f858b0ddd040e2c494390ddd018e07e88e1007e1a9401786f50d561a1c34286d3235e018c17382db05c2183471a85df00aa2914487843b199a05ac4d3818881fb03f434b86b510c21c2433186f501fa040c02a86970d6a218c40b86470dde15f449286970f55040e37a8fe7007e1fcc12e40fd8d5a1a9437a86ab075603f408187f324362174763884f164e1c24989410395562a74545834506921fcc57140fd8d561a941d586ad020603f456c8ae700464f5411240fd81fa054459f81bb15e505462d181510702) (ReplayFast.packedGroup 6 0x2d7c34a815517c605a64278709127608920adc61101710556004815b0b4e05545e18b5f02d2339c9e5416982aa2f0c17a8b1302d229845af8c01044a4dfc81e81d082b72d7c0aa8bc305ea2c4c0ad8c1282ab0bd45898b5f222a1e340bc8155172d05e617a8b1316be25a414a8b8f044905ae673832482d300240b48bc316be1a540b58c131382078c5cb416b82d22f0c30a8b5706e505a65af822505ea0b1c589415b89ea080a0aac0bb040504ee3508fc51e923cea08acf01283102160428087212104261ab8d38820b0f3c040809d0146128c0c9818f041903e628086e881e307540e040e58756171c170816881ab00bc09e40d38d061a1c87686e3121102c655581e315cd025e555807d15f900be017809701620e3204bc3f7005e0f2c05e402f87ee516c1e5887b0436085ca128cb50026003437a80970d0e1aac53f83ab03be037c3118f1f005e05ac0b380d31b6e129c60982251d52255c5cb40d38d5606ea04bc3f728b60f2c37a92dd0dd61d9c04b4063a51a393a009c01304361aac37a86550dd6108420e83f71bee03542d68efd03662e12027cba3163a4cb4613402b9182291a010c12313a9004e00980210056013c00686f50286015e12e80e4809f0084009860c80570084009860d0856108400986f500561bac37780bd02ce05ac77d84a91aca0022015c42b08420e7c109821b07263c1a010c6a500420e941c64021802600840ec83a0804300840f7829704363c1a010cded002638fc21088891cc1004e37a801319c238fc20e87f28027004c2d386390c22171200cc3ab0a26184400c4013843633848d793d5142a148c0ef813b1b823b9c192400d802646bc00980211ce200ac009802107ce0034739824b0a6202aa015c013001a02640158d8b0cb60c948bf82830d1a00fe1258538805700fc1fb800d00561bd40848cc0807f004c1928013007e08b45cc8522807f008400980992886169c358803f2812257c028804f0c2214ec24c826e807f004c2d3800d21ae1a3a010c02b007e004c0108ee71ed22f740fa403f8dea003401f8373022a0fdc96e802b121e3c6419d403f8026008400686f507ee1bac96e945b079600ac35882531d1e1d2c117868d01321dbc7b48b3d0c210036342853300260674192805700563b9c29186e31ed22f7401f800d159218e4342806302ca14e2031c435020203cc275403f80260674192800d0056015c773852315923da45ee865b288603c44e1826e801b004c0ce802b064a015c773852319c20674009802b00ae0c9477385231ff6031c37086e3007e43540d19443086a00340ad814d2411015e01f8013033a1a1c37a83cb07ee3a3c19290d50f4e03e201fc0130dea067431c8ede8027018c37a801307a63f9c0fa40138dea018c00983ff07f2130c01f8b94802707d403183d30dea3f9c2618063042e015c03183d30dea51ac00984391396027c3428ee3007e1d7204fc6ed0a1a1baa02bc057042e018a02bc3f707b2027c20f806307a600ac37a8057011202a41ba817900aa1acc42d87eb1002034c4248bc517a1034e5b8851719b22d8a01fc2df007d015e03183f700560f4c02b9306817f1bd41ff8ffb07f1027e6c583fb0d5a018c01586f51e86027c05f89c11daa23446c583fb07a61bd46c480131ff60fb40798104817f24041fd86ad07a600ac37a8ee3155a234401f81f705ce073204fc06307f61ab41e9802b0dea234421c406384c6107c37a802b00c602fc0698479013d034e348805505b6107c0bc9288817f02fc1fb83cb0056034c3a581550342067c01681df0569055605f80d30e960fdc1e586f50f4d034e52880bf8dea0fdc01580d30d5633043758331017e191c20f817902a9034e37a83cb07ee3d3c01580d30dea0f2c76240d381a61a1c7478a7f0302360405f81e481a71bd43b38d56813f2eac7e6406384ce0022015c6f503160f44762818b013e034c031802b0dea060471a85df1faa050c708418b8056034c2be80630316107c0af812325a205e43d280088317027c031802b09861e4c7da852706a624420afc17915f61c2c911409f81a6162c2c4802b042e027c0af80370985057e0ee89ca813f1bd4069802b018a085c1e9858900c6004c21f82c3138e2164261809f1729034e03186f5042a057c13a80c701a600ac10a815f046a09d42618219018e26ac1e9863d13960274223818a84eb08d44d586f5138e279c377868503223c1a11ac4c521f611ca0afc02b0dea0854031815f0dda0ffc0698181096e1bd40a1821482bf057c11a83d1017908d610a802b0d0a283c13a415f842a1a1450781810d06018c01583ff0dc608d4924890702bd08d637a82150dc6125c3428a0f03020b5c31286d2842b17dc10a819d8d2e067210ac23500c6240420f802b0dea1bb41ec8214846b240420f802b0681085634886cb0f6246ec2ed8b7e833b0154944415f846a0672081c58b033247ca031c3f70dea0f2c03186eb0c8e00ac677887b083e05e4081813d02ab0c7c2bd410387960fdc67781030ada05ac0ae85348207018c19b40db939a18443558e9680573ed429386b127aa322497780db0056441c7ab816502be04b467d810307fe0feca4190fd0dca0d6a081d1070b8646bc29386f5020610d44f9929522c609bc308941f02a9036e37a83cb07ee10ca015d1af042a3224977802b0a4e))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4c9688123276611742d58f15009a02ac05885570a66147c05b8b8128360b545eb859d0552507c1d540b780424b42058ca751dee2ddc7988bd28157107c0af405f80be1b4a04bd2d300ad023e1d387810441017e36c868e80af0134704805727aa0134047863b2766155c9688159158e048c1e583cd0336195402f83ab25a218ec9d98a9b009a39c42e383a70162039411f800304d61a5404b408f80ae01342ab92d100d6048c02fcb7725fa2eb202bd3d50b72155c968853324ea1a143468e1503d20112027c04f16dd015631f8cd4809b155c96992d1025a14cc93a81330d0a1a24346804d0c760214136805509d6138c25e80571fda18ac154823327961c1470b8761280e011202bc04d0c76015427592d10266155c93a8533025a4b4c4ca80570e0a39240b484a880af013431d92d100aa138c25e84eb0aae14cc34480850d0a1a34050805f1c2e05840a5840d072d0156968812d0aae14cc344804d010a04cc342868d04da18ec969851100aa4a9426e88e480ab0154026863b25a204b409985570a661a2404286850d1a09b411689950456143c2888f07028a10341ce4055809a27d428892d1025a155c2998689010a04cc342868d04da18ec9ea93cb00aa0ab41548233134207ac0a2804507460e6202ac26d132a1e0c13b8141043a427460582e907460112026c55725a204cc9ea92d300d6023c026922900ce194c1648044809b155c969806b011e0974299868d0d121a14968813327aa0154026827b07063abc2728067254a3db47b080c91d82011492582b6809b49d42f7804d1cf90156047855725a601ac05586cd0ca60114306839f00ae015412040ab8aae49d49ea92d315e24882047c2630aae49d49ea86432442022496992d10a661a3470a806b024602dc04780aa816f155c6ed40aba43600ac436803d0eae45ba03dc35106e602a43568a09025101ae71b80aa80932aa427e86d4802b2714643401181b202da006c01125760032008c0151c12004200ac26300232dd409c8ae10e6220d4422893b17f200443208f43001900465ba8b25038e2b82007c06b077d003603d800d001e2ed4006801504ce2fe40858bf30de62d3434a8835105215643298abd02422e240b5801117e9003e00781ab1481003e03d813714a60d1c00a800f14e615446a391ab024608fc0c0888726ce29b2007c137002a28ac195810b14da01ec529800f19ba047c024400f94561bcc3528487114e003453788ab14960e8c5328e6b08d2392c0078e74826f1a54104801502da04dc233854d15a2082449f832b0f861f1438488170cd64c942ca413784121a540c68466823f1bcc1d183b480f700340cf810b02762fcc55e8b4d0de601ec935860317ea186c08f8b05026e2fda09dc13b033e068c0d5c3871529068e1048695043d01ee09d807b001a2cdc5c48aa50d2a0bb449f419f801a1cc409d807b1c122fe400a8fad031b1534611416d8aa2147209dc07b149604ec8dd8a72827701ec5258a2b009229040068a5902161bcc5368cdd14de186c09d8a3507b20f3439b4049801a29645158a4b14e20124537810b1d8629b2087c29f038901ee0b6818d00f6067c10482cb0d5a10141a8800d1c7e485c2be859510361f1c20c82bf162e332408781d30be206ba0cfc8fd148101ee4098015080a01ec51582090b3216542a6857d242e308a0c6c405001a2fe471f8647031a211433581c3057d063600688fd169905b620280150d5a0a24431881710c21c242a88462801b32d4006816c82fb0934497416d82fa0f444fe887b02d905f65928b7502da00540be89c1179e0634a038c3309ea2b820c6c16d0756240461190730c2211a41cf8e7682db00540068cb5033e30bc5d48b7502da2c9437a8345265a494c9a283ab0f3a1e5c61986ab10463ecc32a8e690dd6116c1ec83f7182e2f3c0c6837082db1bd40068cb5033e30bc5d48b7507a23b1460b816d15c1067e00a800d196a2b8437a8ba916ea1cc461181e31866047c18386ab075501b62da802d05620d5c084806d2461066e2da802d003a2d4c2f383d681e3149c0cf835101e222cc0cd89910bc235820cfc539287e06742d485ee833b0f341a886ad1ace4ad2058c615153a1a5405841798c2250220b4c50b20c505568868aaa80d7048c03541299d962462004c155001205e48a7812916ba06745ef869502d1062e2898e82825304a41d68154825300240ce822502521a7c0c58b4917061a5413581e306022f820c5c225053200240aa85cf031608940d18e37065606ac13585131cda31440cf41aba6922cc20d1c55902a9062e0ce818b0346062c0ce81550b9e08947368309067249ac1358003189a1b04709931b15da04ec1ec81b31ab604a47498541035506ce90b814d03f63d4c99a418b833a05545988b8315ea1a548ac883507b2211471f86470315068e5a481a31601067e004832b0092145c3ad83250eee0e2a0c5d311044905e60d9817903661b4436681550012445c0c586470c9220e45ae418b836606745a48aed065218540c58373147a19a410493528317062c00481550c7e18e40ce81b30d9a1a941328b4916822bb428b829b0652067a0d9c6d10d9a002488b819d06124d220d1c0bb044906863238ed282f305e428b419f8a26315c888419d996a05520c5c641001105e631c800880bb04c402e415583f2) (ReplayFast.packedGroup 6 0x275440381458246051443687ef07aa05ec0e781730112080426c855f1e8905a6042815f97ae145c0accb2b058e2b9a0a5c085141200341e792b702f6145c08f8f35028b3f8461541418752145c09dc08517ae1a548ac8fa1023e1b2c59582011f661e841ea854882734a9c00641378a4e0032096c3510d1d04ae4c98eed04bd04a62d3810f809a05e2085c199078903f63478b7b00e24e241e680710556497a078c613000d0396883800c81c7225c3218ea70202117a070c18f01c22252062d19d047502fe2b9800c816b43f400640a586460dba02bd435148d00865238b4715e64ddc28b800d1e8e115c77f86730f6212c40de86cb16ca003c6228a5f1ce5004e11c8ae6801f486c0078c190026069c0108131001a309c290857f1dba30dc0528bd302520f5408788f0802729d490d801301fa2f4a009cc2700262fec77b921b1e8a11ac2be800d01ca43f2007c013001e008477b804d0012015c2a68c2680af486c233400f80262ddc5fd800f00ae029408581b901c62eb202bc00f001a309c02b800914ea004c5fd921b006f15fc2a687c8801f00340098bd3001e29d477b804d0012309c2a688111c75003e5e9800d00262ddc5fd8037001e08fc7e0879f102e02a40d3883b026214ac8948201026d00de0098bfb2436444c5934013816a004c61b80f10259004e0788bd3243604e400980b501e22c9c5bb803707a603145d68ae3059e02fc044898e81e303c405aca0d07a204ac1fb80b511c2040c01780bd027902d637a812b141a03441e8921b10d63cd40068ec5016904ae5e9921b0256008409cc0fd14e904ae5e9800d025629d490d886b1e6a38ec613412b801a1bd490d8ee310da201c12180b59e1a4a4a010c0b500422f4a05ad0ff025610242038a0d021628245d680b516ed04ae50683cf021628245d6819716ee4f6c1e2868d055e1fc40c880b58b12037c04e915b051500de01b80b507a628340948bd3032e0dcc7488109042e04ac13c8032816b149c506802117a6065c3f880b51a92339464941378a96164c613412d97a62c9c57184f516ed04a65bb878f118d047e34a886a821f4b9c53a40fd81fa00865bb8021220d042e052837281e32ddc59389c1175a02ec57140bd8dea272c05e809e81cb065c53a817b0822486c49a81230a4e14d4613854b01c902965bb80a5164e03c45fd810b001a3a445048bad021e1efc3cc8c092379043e1948197079e1c8c20a820107b209e4201410b814a2c9c0788bfb184e0f3c90d86cb10da15fc3e388070aca0bc439140a5941a05d40828aa3014a0eac1478bad074e02b457140f193822eb45bb810b0d5603c2085c6f513822eb41fb8b770dd61954078c3ab0c362b8a075c105040d039690d8faf1dee119a071c3cd01c6486c3568b17080a4ad40bd82a701ca003441a886d10b6201c144936e80f7190c03d40e5a8ba0d447ab93db162218bc3a0939f0b6d038e1e686431b590366a2e80f103390336a2e8351021d02de34084a10011025e29485af0711022e5a5808b17d60e1455d408b96961a5404b8bef01164694323864910720b3204bcb4b012e169c4d280b711864f2a05bcb03016e1a5404b85a700fa2aea05bc2491575025e04586f3012e295c5a586391ac605ac5d94097864a025c3ba80b704b2095c11f8b4b0116269464181230ab222d205bc08b19ba069c5f28b030bba024404586a50de608fc55d8f6906722a146078d030526342468286c10c1242f4004409791fa2d2a045cbf1010b098c704404d811615546f6891d0a521a3434486850a3e515409185e3001a4ca40268ef30de605847b083f325a6245c73684a10a1e021422e80b70c763f9c04b90e111ea08fc17284ab019a15f490b83d9001a15fc16680d906ca1e743cb88230f46449c6888ad30bda2e7a06cc00d0afe06dc5b487a30ae103362b188031e6a3cbc1b280ab0ae21eea05bc6f31afa30f4541881c810b0334067808513a502ae1348594812f022c2aa8ded123a14a434494550bc64ca4026825d07ae4a943e083b7075d023e64192fd01d5022e969809727aa0034026855725a2048c045863f0c8618ec0fa921b10da21ac4038fb3011e02c43228a670156038c3518b1c8163291c5a38e3b16dd02ae435864514ce038c59583450e05023e61b8b7714ea2f4c6638b268117022c0268e088117025c96892d30156155c29986850a3e048c9ea800d009a022c5238b47167e2dbc05b8af308ae38ec1a5857f100a202440586f50e121d643d883d9036a0ec437582c12555022e058808f27aa4b4c9688133015600e425585570a661a1428f8123001a244c06c808b21a6158a045d2d325a204cc05580390aae14cc346868527aa01342be86f523e21b4c37693310cb205dc039808a81b3003420d83650f2e3cd42b1857d235102c696992d1026602ac01c84ab0aae14cc344812327aa003402692c327960eac0c4823f06ca1e5c79a8eb6811f02ac2ab85330d124b4409992d3012e4f5402683d70da602c4961806b2796171c1d38feb0006148c10886db011d02c602280aba76611742ab85330a3e4b4409192d3012e4f54006804d0b563c5405580b70162039406c8b810d462f2a072ca4f0d4629aa06cc18301b22e8c5c6857f041206c206cc6a311062fc205bc00d148e2d545a38b3f16de115c1ed857f101502c69ea800d012e)) (q (ReplayFast.packedGroup 6 0x3209ec197001904a6296800c822f14bc00640e181060382071c04d01c5042e303832082070f3418d40a1a886230a04bc3cf0421025664e800881131a4c763407d8d56232202fd4630c65008e3dc85b28023004402f8022806f35ec0a44023801a004404a8013009a071400485210afe1534011859113d244840fd8815095605ec35587f5162e067c351854708ca00dc03f80a0806f0f34008804d001207142a6857f0a4227a425586430da61bd490d93cf006d004604a8013037201f490d8011001a12c401ac13f0389004604486ab0206191c01a807d2436025429380110346052c90e8fac8023149c355803500260f3493c8a0921fe4c0c91a827d012e3d6c008410383720254009807d001e167c2de8009038a2afc079d3d5001903661048f448113025400981e900fb03640fd86ab0112191c01a864111be033428983a718ba01f2044d14101b207ec355809503ca022437a802f07ee4b7409e809f0afa272c0a781031002045a044c1b901b207ec0a485a50c82025400983cd03d619a4422884d0fd61f1c07992ef001a12c476784d9052a02242e488df1f320bbc1d380090316144c2f283111b7a32a2079c1a3127e052a06cc1b9012a004c32485a3038a2afc0068149070203640cf409582ea2a8c0fd819f012a191c079867107020522079cd75012b05d40fd896d1212003c90d8689012a029c11f8ec6812b06e425c93d7001101f60f5911080430254010807d0252486a03ec1fb004203cc00785a7279608fc03e814881e7102c0a4409580420dc414a809503460ca475e9111108a486c3c494150a85025601082bd012a02640944095a4364444193814880430af40d080130216191c32481fb0d5603cc37a8d8b0dd6067c1ec834b27263ecc43586ab24360f9c2d28095004103ce08580130c9207ec0d18329057a07d40d0804d037a3aec0cf82b901e644420dec7ad0f621e340de8eb11bf2003a085c2bd03ea004c8d286630ce2370c42240f38672315205ec69500f23102008ccef017a004432386db222e486c8d240bd878a065c1e080bd0d0e03cc36686410dd6003c323859f0b7a4f5400440f3878a438436d819707820d6421480bd256a03cc17582ef199e080a079c0c907820d6495a83c5032e10a40798963074e2372008c3cd256a0044009810b19920f143438359032e1bc437584290b121bd428c8203874e390a085c3cd0216004400983f7080e037c2c4899f1e161b34320894303d3486c17b81fa8217102408540118022081c33e8c6901e60852008c23f0022003c0ba81fb224e208c00890eb001d06ee25588d903f5044e0d981af12b22c5a05ec1b903d2080c05d83cb0dea040c1fb802f017a10ea05dc1130376070405d81728407080c7ab86950a96119a110c0cd03f5044e4e0820303661a5441a87bf1af605ca050c5430b4a518451981130509017e05086430a4e12ec1e68221003a0d5c1538a050636017c118944c8143190c02684bf288e26cc0508ef11cb108867da888a80af082402b922c843f35940044037838a052c01b81a2843b0d1c1a2818c84374a3c7e0818c8433056414d8176842b491c24e42139dca06ca108c3590e9907b61e681ec810b43fc0064057810a015a010c0850041003e042800e816302140584155810a0552027c085009d083604282dc805702140154019810a006203cc08500f1080e0428460822f021408b4107810a041a01ec085007907ee04283aa83f3021442e41f5810a4e2a0f7c0850f0107ae042930083d302144ee41e5810a25320efc085128d077604288ac83b302144f641d5810a26da0e9c0850aa507460428ba2839b02145e541c5810a2dba0e1c085176d07060428b9a8377021458a41b9810a2d920dbc085182906ce0428be68363021451741af810a298a0d5c0851471068e0428b54834302145a3419f810a2cfa0cec085171906660428b088323021457f418d810a2e020c4c085133506060428afc82fb021452d4179810a29520bbc085156d05ce0428ace82db021458e4169810a2b620afc08515e505660428a8a829702145234149810a2a720a0c085158102460428a6a811b02145274013810a02345ff814b235e02140a08bd7011a2ffc37a814b0796410c60e801314f2145c5958b39012205b20a0c08502822ec40a5808d17fe145c8d78169165505060428517011a2ffc50e887b07a2056209dc42f099502360428517002629e4046800f15ce24fc0be87be811b0504046840506a204ec66480130d5a03340af8148811b02140468bb082bf0214615801314f24f54004854d0cfe0cac573408d810a145c615801314f208241a286951e0a048c235808c8277021409d8b2a828b19048704141810a004c53c851717ae0d1c34a8fad111e3c1209dc085002629e428b8695015d023600686b71ea5004e042815f17fe145c0a28bd7068e04ec046875f0282004a0afc08502be1bd40a28bd70a2e2b9c1bb8239118d057e042814502bd05b65d882cf15cd05a605d8ae6828b05141b983770295051604292ef001a0dcc28b86950dea052c5ff8141025e047c5d88c1d1e6a0d140a28f048297021400780850a2e0e145734141828200340a58168828302143568a0917ae05041ec808517ae145c4ea812302da0684378416d8a2e1a542be85ba82d302140b4812f183a2f5c28b869510da) (q (ReplayFast.packedGroup 6 0x8c36f86dd050e0214290857f004a285425585031db6318463285d518a500960fd86a10652077c007921b13be33dc0448093255e4c341a7834d088a011c279820b040a193c0054023879e071400c909f078500660bd813d1fc215fc400881302624b440f58590802f00341e785c9055e517c4e0837305624adc0c986ad06a209b458c801723de046c12240178cb23c1c04d805c801b0f3c00685c9054e4adca2f8019014606fc00b4019801a0f3c2e48019054e517c013801f03c9006600c800d079e4adc09e817b0d5a0d4402f8405004a003c011859f0d9a24a491d86eb106215f4323884512ee06cc9ab8172804f0f3c006945f080a17241538765052a4adc09e83511632009404b864723de214428480270276012c9698440804f0034356835100be0f3c369813500a5006600680230c2a01ea006c0230c2a00341fb84070032190c0548ee30db2009c09e83bd077622547658e89213a03ec273402780320f3c05491ac8033009c6a6802f0afa009400780230b3e0044349817b027a00640db811f09624dd2013c02f001a10241fb83d900460044012800f057a0ea40138851027a018a013c4ed027e04c40134063879e46c420386e50812008c30a8011004a003c428806112fa04dc0de9303188e0ee4174823f2372470414840618102373a017c00d07ee0f64012800f0046167c0088693057a0ea404280c10032022c0ec81d1036e079c197910d09623e844c38223040a192c6e540278b3e1a4c0608019011607640e881e7065e44347d085bb0446076c6e540198a422e1c0e086a310fd00360118615079e003437a8629084a0354017897f0032093c49340198dea18a40178019117e3d0a00cc09f0a1a142434286ab27ae0062006c7b900e60a54152800d05a20b4c0718061004e008c0088025001e0f3c060813d027e10c2030c073001a0b4407183cf004a008c00886870786033409e4027810e1bc2006c073001a225c03182a50f72018404e802703e2032c428409d813a3a9a030c897079e2f04030929e813b190c15287b901fe0274070845e813b0f3c1e186870de2270c026887880c7190c15287b9079e04f42f582731ebe009c031400d80e60a9414a87b900460044012800f079e021c066813d07861a341a18687001a06f4375813f029e12ac36680df21b6027441982f3039e3cbc1ae40cd801e0a54060c59f0d261d6c7f884b103821d3c0db4087804a003c011859f00e60a543238086812f009400780230b3e021e349919a80e700941e783c50782063c09e868700e6021c36681ec810f1bb4041c09f10a101ce1e783c10d0e0f1409e817b004a003c011859f002201cc36686430dda1bac2be864712ee0704947817280e70f3c1e086870d1a0f1409e818f012e009403983a7205e33e46de8fd7269e4e64720816e80e7037418888510de1008e01282bd079e069c009863d02ea03ac55182ab020a08a4306919d15ee03447ec83a70006391468a82ff044e3e8c655812b1b7a01cc203802280c704e40068129088500963208f430022009404380c100c617248f782950442191c34a8d0b0025018e1d38063079e190400880250026020c74482eb052a214c11b81fa815b06cc19581728107018c1e786410106033417940838c82021c0608063015a009409781e9079e020c04e851901be063c0a18e78819b018c04380c1004a04bc0f4801100260c7c8bc80cf07b209c406640cf8d2a084c2588e78819b1bc44298e7a815b0f3c06482af080e0bac08183110d0e1bc2031c087079e04bc01280130022018c06e82af080207a40674063810e00440128013025e018c06581e9015a0334067c23f074e055488681c1033a12c41958e7922f23932056c257047e0094009801103f60a040a883a702aa02b4267819c80c7095c11f83cf010e03040418641025e0094009801100c607ec1408151074e055406780ad038105461e786ad06a2172420285c1073a0b640a8406380c60d448f78b1911d5018e19f823f074e055413f88df0a2640ac03140cf83c207ea041c6410106030c06789d123e60cfa060c6411e86009409781bb0022004c11980c109621904065850909fe07840fd885311be40ac65c8e9500123a72060c5ab0182020405181e592be4a7a060c233004a04bc0dd81e5018108ce097823180221a540d9905102e5079601283a70d5a0da442840c191ba0a7409d408780220094009812f079e04f458b9117010e04fc0a786df0db61b5c3dc83c507860a54152868d06861a2c06f81bd013a12ac91a81cf2832030409181fb047e0d8c2d18970810f04f40f28139001a021c344845104590786324861d03c1079609e81e4845f147c96d8136845b28cc0604149801e05648e18148843b08741b04041808202da073c0e71a6106ee28281e8828739fc2af8da6823b02fc0de811d1fa903a607481bc827713fc4284037829600dc11580110dea08b44278835105e204c09b81430a2e08bc48080bf027606ea117c1370afa48742c8413b8d5647c405f865d027508b6008886b1e6a02c2115c6431e2a08960a58037906a1efc0d18209006d074e24381d28013122c0044215891a0022108c48f0011081e2448008840711a400441eb8a9a00220f4c55d099900362ba800c83cb15dc00641bd8af200320cbc4c70019062e25f800c829f162c006413f8b12) (ReplayFast.packedGroup 6 0x1bd44708007004e00441b987df07ee1d2c69a809f03ee3a2c428853302ca0392013c8e10d560f9c02e85431ce60154a30872b0a6201aa011c2fd04a9004600b86ab000e1bd400188e104ca004c026825d03f2184c6f28219000e004c00188e103f2003c02691b9103e211441287a1002e1aac37a826504ba184c6f281f50fb6086c0c883fb00224c42003c00311c2013400b80070132184a00dc04d0c864664739804900fe17ba00bc01700061bd431f810f009a40e43448683007e173200bc1fb001e16743068003009a23840fc825d0b7e207c422801b002e4c4c0af401b83f6003c2ce81f904ba041c0a48e050246373200bc1fb001e167400188e10b7e20943d0804d07223f04091939f09023814101804f13820732005c027002d000e00d80230122000c0e2869510d63ecc00586f502d23b4c1c28073001e2abc0b5802a8047006c0e2800b0dea008c1bb800f004b0e140b440238006006c0e286950eb63cbc0b6937f02d1006e00d813101ca006c005813107a6085c0e5817b0a76155c011401b80660094290857f00361a54001858703560b1c0d84033804a14842bf800300361a5400585871db606bc25892b1002500ae1ec80110025009600d80730005006e0dc814b003604dc012803710da021403c8757036a0e6c0bd84ab03790096005921b235e01e40598c4127ae144a00dc14b0372000c1d4857f0a4200cc05881830b0e155c404921b0eb2052c005853b235e048c03c81b48017000c1d48025008e002c409880111fa4b4c058400b8006014c34a8047004a002c045801b03a63eb496980908037076434a87f925a602440bf924301b2334419783df0b02404a005c02525a6006c001869510da201c023857f2366004c71d816b001e05f400d800307521a54023846b041621b44038fe1030a061c75b84af095a38ec47e87bf03ba00ac46380a50086091c0054053808e00940d181c50afe165410492d30295011e07980258036144c01281a3038a07ac0198137008e12ac780805310261664104929f0295014e3f5883509ae318c62f800901ca058c61d404780060ea400d8025038a00cc09b80bf037a053ca4180e4806707aca3492f10afe148496a866f2436004c2c884ab0c72205443887f503f6080c2a340258d2a444400183470d2a3c14091802510ce022ca3480e4804b000c00d83471e0a048c34a886b1f6644543f680e50066152c2338f911f5a51a41008413004a0242019c003068e212c782401b815a4d240dc40198c72271403e40118c8e192402386ea801b08240bc40038006003400c8011017606e2008c01101aa403c00d801922f232c405e91108023006400d801106720e9c62c91108023006c19c80110346052c03c822504120c32008c0110d2a00cc1248141015e06c2019c19900660562008c01b00220ce401acc4b222100460228339003601dc92a81fb0022057c0a58079187e014a008c6950022056402981b0802300440cc8033870e06aa00dc31f01aa07ba006c0030019004612483270d2a0dfc007805b00be2cca006c1a10322071c0bb4003800600340d086950022070c4278709127605da008c003001a0f4437a81a102ee0e1488b800e801b003406a831f26920042006c00d00221a541e68013010e00cc58b92b5022605ec14a807b045e2cec088801b02662932019c011006a004400686950d961e84019886d100e02248de81c1115224d406c817b0afa02d2044c01125fa0672043c01302460034008869510da205c04380910116391c29d408780221a544368231100e22a4042c12301c902060f5846680f7004434a8013079a4ad414a8b1702f61ab411782b3025a166c29a91050a9612ac6b680be806b4bf40e84033a37a023200dc64903f5000e001863d002e00440ba81fb0d2a034c24e823f01121b2c00787a10069000e001863d00360f440d0869503123d0c0e681790a421d6c2bf846b1e5e3dd40d4887b0439006e0d086950006070c4368807039a15fc7f0846b01b205ec1008d4d02f1000e31e801b0066005c55183cd02ea0aac114860d25620e9c001820d1b8e21a45de4033801e05dc78a85ff0385006e03d81a10d2a006c0cb8d751429006e03d81a10d2a510c2d380810036045c01981e303190206a218a33064901eea2185a700e251140cb822c80e704dc49589d480330064006837280c707f442840499e02138c024851280bf1924009405da1aa150a029c1ef08e1011e35581fa8043057c1d480208033006431c8016806b169c07e9241064900ce35688b8804b27542ed812302f6157c6e981c88033006401983cf001a270410b8131172a072c07780252266155c0b840338dea0e3a017c0330562265431a850707c5009e006863b06e50096309851303f20974703402383d6448200cc00d0089005e00b800d06e63d0c00c941f0d5621c432a8023024e0452011c4ab001a0dcc011921b006a003c14a802508b20ca494e819c804b003400784ab06e6008c2b88f351d6e05b200cc00d06e6005c0fd8019004a06041a286a1004e065400740278d2a078a012c0190d2a00341b98f43002e00940078027041e0672013cf4300321a543ad8f2f256620d44228ebd028100960fd82510111008e1e791b1027a04dc0de810913ae065c4d840199e86068c00b819f079e00340af81fb1ac60dcc0e280190212)))) (q (q (ReplayFast.packedGroup 6 0x1661038211193500ee64c8e57042a396a01bc0250096019401680c7028e0014091805b00ae00c400e802925322674007803f019200ec63c8f03230a016401b92290001016606580c701920184851404b81fe03dc021c0b7007f032ca534015802a3a62011c5331b9214a40434001803600cc000816102ca087c01f80b70046372201fc03300020594010403781d2047200fc1310016288200dc0010066058400f80010036012c63a401b803e00fc000801b00a632ec61d8033191e017463e8041026202141b5858f197a016c031806d1966150401b9243145100fe00f8001007e0164021406d8a120252021c04b18ea01740218c7c80970534019404380a6323c0498043012a1424285806c808700cc0258042812b49d42424093997632cc25385410096074c16687f704d63e2ca3e405d82ba00ca02cc00102c200ca01fc0330002058400dc01f006632fc02c805d009600cc71780530036037499580b6803700cc000828127be00c401f400f8036003a048c01b0189023600d819a80070694001408b80362a12044c1530005021e0858002810b006c1504083a4d6000a037c01b00dd001600d800481031304001407f861e000a03ec00300360c4a03dc01b0ad2000a03cc01b1bc501de6be800280eb477400140738036260a038d2bb000501b692c800280d71d840014067a42e000a032cdf10005018e7b0800280bf006c1eb405d8d7e000a02dc6f30005016635e800280af1a9c00140558d4a000a029c5550005014600d840e809f180c001404b8c0e000a024c01b0671011e3608002808b1564001404382ca12a2020c3a30005007e000801f27ae14a4001860700661afc35e8065007f303c724403d875a000a00fd465000500060019455000600cc6a081ad1a6e081c69d821118d60464696803d1a620be44c9800101ce016435e801f02ce01d41d181571a4a03240658d2303ae00fc211844f089a112c69e8ddd0082350c2f286610c1e01c495e832480834364279871b0ed234ac15e93e31a4d00fe0018d41035a34dc1088c6b00ea032c103847d1a75007e001803d1a6235040d68d37042231ac4c98001040e34ec08c8d2d1886007c0258d272152049201ec003003634dc6a081ad042231ac1038d3b10be007c744847c80734ca400140378036022a019d1e30005009677980028047000c37986a718de042c37486eb08f6018a010c1370a65002e001801b0046002c2ac86f302422d3c3498021011607ac8d288db1f21008e001800b0ab21bcc090800304120e1c1aa895280435014001400b8036002c5a883871531002e00d80030de6194c73685590016022c59782c50042000c00d8923151e4ca45a7859d0702191c324851708ba2d4c2058aea8017000c104800b00460f6490b857d0d263d12010ce93040607ac718400b8006006c10485591be21bcc019860f004a002c31f88e300d614cc82194610a7620fc028851f026e066c01c86470956035c51d80aa8017006c19c85130042316c00593468067000c9948387152d009600185591be23a4c3078e370a26008410181eb1d3d008e34992428043006c04583871525002e195800a803732d400140199eb6009c39040159d46002465f4013805a051a008c6930d2a0d541468b68801f0a8c0418ff910a1003600193290a25001e28980b68007001c006800f025e000a007c00d000e000ca30943f050a338c09185330a9639c411f80a10bde006c255818b25aa320c0e2400b83d619fa003c007001e06640d180150366004400581c30032004c27a81408033001c007800d002a06cc00880b90016013400c815a8023003c003800d002a06cc31f80210022001c00780150366003473981230332068c0f981408043003c003800d002a06cc0d180e5024607fc738401589a6000a008c00d009a0aec00a8325000e07bc308833901b626d403e8655012a47bc43c813a801f000c003800f02be445438481ef0cd9003e00787070f86002c42786951292052a007c00f0322057c0088002801f000c010800f00230d1c0068f051bea231a007d34b034100360078003009a008c0fd800d0022080c0e29115006e1c242e98662802300cc0118003009a182c00886431a9e39dc01280a907aa19344484025801e000c008869304560094006800f0d26000c008822b004607ec34f8037868e0652006c003009a008c00886431a9e182c0fd8033039a080c34f800f0b3a1a4c73b800d05f6175a006c0030c8e19240098b53039a062400381c3009a003432689ae8047003c01180250389008e001804d0046004401b80f1002500de0018617001d008e0038045001e1a4c001822b057a013401b80070d26075443388fd070a204c42285910cda469423385850b0603b401140378006013400786930d5600cc0068613006d00360068080806f1a4c3ad8f2f109e1c24115804d0c863f0c09185390092493c3314021800600840d040338006002c0078011079a00cc00980370d5600f43498007106a204c42780030c86022c04880571ca620b201ec003009a002c0198013001e1a4c41a881303d6001c007803d00ae166201bc00f0d26213c00186431aaa07ea019c00300220f3400580a7055601b401382608057019c02084ff01f1009e3468ea519ea0f1a00bc529026e1b44367803901f6141c1714011808a001e00b80030d56) (ReplayFast.packedGroup 4 0x1e74384866b0afe022a01bc065000e183c00880070196031c02a80771ae24b5a00bc02d0052007412d82b10c61004e0658031000e11fc08080b68023019401e8010801300240444011818e012c008805b006e144c009801702e100de0638025005a012c03080198246000200bd43f208604c402f40118c1e001e00c8017007e004403380370d1a001c06580c710a206f426d80b6803300640638d76806f005c003864300ca013c12e8017000e18ec32180c900320adc032838300b9006600b800700221b44014802d003a2c3c02b8031133a265c34780691d16019a008c011000f00fc003401180ae005c3688065009e00a4016801d161e031c06486430c7600dc021803f0102165c00c8643009e097403991ed0c8e00448d24043802e019402786430c76101401bc0c70192014415b8de8802f005c13d801d006200a44d6807f0086144c00b827b0062032c014802d003a2c3c03580430dce015c4d6868f01ea032c018813709d201d407d4017819600c423e803700ae031c05b810101ea005c22386cf079a003c09b4017816e03d401b868d00ca015c06580c90052007402d851300ba0e3c36984e90f6a005c315808c80c3051c002405d809e0974014802d003a2c3c03e807b0dee08f201bc029003a00c494c899d00b600dc369929f00bd)) (q (ReplayFast.packedGroup 3 0x48c008800b146201bc50f8034802300cc020808e8013011429d400380060114289884b0001000e001804d008a49d403885330a761a140918133254a00041f58ab509b600ac28d4003809a01140014007806602dc02380148007030c563853b000600160b080248007032c0638031005a001c23f8011006e000c36686d102120084917810d016d000e008803705620074014802d04b6004c0328031133a032c003847f0096031c00b86350c8e12ac02a805b004a1a3c870851f026e00bc428923b028e183c00288e3047e000c004808b03d627a2004c03f003d000e01d80590012000a01fc57f00f1007e091801f06ca) (q (ReplayFast.packedGroup 2 0x1e002805b028a000a002c083000a002c0018e37001a0064005853a800b002401e805500b6011404185330a76008c09b8005000e21e4007400980aa016c0318053009a0024001809108ba00c4607803d00aa016c29980b7026e0a74007400b808e00ca004c033008a29a2001c0710092000c01c825d0012) (ReplayFast.packedGroup 1 0x8300e200140058001000e000c048845d054e0f3401385b10a6a048c00d40018016000c002805b0a76048c87785130001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32400 : (runProg 6 (evenMask 217) (s32400,get4 s32400 0) p32400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h46 h48 h52 h54 h56 h61 h64 h76 h84 h90 h98 h106 h107 h110 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u42 := (R u106 Z2136 106)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,Z4675,Z758,Z758⟩,⟨Z1590,Z5661,Z1590,Z1590⟩,⟨Z2665,Z7535,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3919,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z966 u84 84),(R Z5060 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1815 u107 107),(R Z6796 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R (R Z7761 u28 28) u40 40) u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),Z4224,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5235,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2013 71),Z6976,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3322⟩,⟨⟨Z606,Z4379,Z606,Z606⟩,⟨Z1373,Z5429,Z1373,Z1373⟩,⟨(R u48 Z2403 48),Z7300,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z814 1),(R (R Z4905 u84 84) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,(R Z5791 u107 107),Z1638,Z1638⟩,⟨Z2748,(R Z7591 u28 28),Z2748,Z2748⟩⟩,⟨⟨Z289,Z4076,Z289,Z289⟩,⟨Z1047,(R Z5090 u84 84),Z1047,Z1047⟩,⟨(R Z1866 u98 98),Z6836,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u57 Z3033 57),(R Z7824 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4263 u90 90),Z436,Z436⟩,⟨Z1184,Z5287,Z1184,Z1184⟩,⟨(R u57 Z2095 57),(R Z7045 u98 98),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3376⟩,⟨⟨Z649,(R Z4434 u107 107),Z649,Z649⟩,⟨Z1427,(R Z5476 u107 107),Z1427,Z1427⟩,⟨(R u57 Z2515 57),Z7342,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z866,(R Z4944 u90 90),Z866,Z866⟩,⟨Z1659,(R Z6081 u40 40),Z1659,Z1659⟩,⟨(R u126 Z2816 126),(R Z7646 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4131 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1079,(R Z5125 u84 84),Z1079,Z1079⟩,⟨Z1903,(R Z6877 u40 40),Z1903,Z1903⟩,Z3117⟩,⟨⟨(R Z518 u12 12),(R Z4295 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5328 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2198,(R (R Z7165 u40 40) u52 52),Z2198,Z2198⟩,Z3427⟩,⟨⟨Z684,(R Z4480 u107 107),Z684,Z684⟩,⟨(R Z1495 u125 125),Z5528,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2586 u52 52) u54 54),Z7427,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3616⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3862,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z914 u84 84) u90 90),Z5000,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1734 u42 42),Z6641,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2874 u120 120),Z7715,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z334,(R Z4174 u84 84),Z334,Z334⟩,⟨Z1115,(R Z5170 u84 84),Z1115,Z1115⟩,⟨Z1966,Z6898,Z1966,Z1966⟩,(R u127 Z3254 127)⟩,⟨⟨(R u76 Z586 76),Z4339,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5364 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2313,(R Z7225 u52 52),Z2313,Z2313⟩,Z3471⟩,⟨⟨(R u7 Z720 7),(R Z4598 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1558,Z5594,Z1558,Z1558⟩,⟨Z2643,Z7501,Z2643,Z2643⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3741,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 Z774 48),Z4686,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u127 Z1595 127),(R Z5678 u107 107),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2706,Z7567,Z2706,Z2706⟩⟩,⟨⟨Z247,Z3966,Z247,Z247⟩,⟨Z971,(R Z5067 u84 84),Z971,Z971⟩,⟨Z1820,(R Z6804 u52 52),Z1820,Z1820⟩,⟨(R u121 Z2961 121),(R (R Z7768 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4235,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5245,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2021 71),(R Z6990 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3335⟩,⟨⟨Z620,Z4390,Z620,Z620⟩,⟨Z1378,Z5435,Z1378,Z1378⟩,⟨(R u127 Z2441 127),Z7309,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3786,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u1 Z825 1),(R (R Z4912 u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1643,(R Z5809 u107 107),Z1643,Z1643⟩,⟨Z2758,(R (R Z7595 u28 28) u52 52),Z2758,Z2758⟩⟩,⟨⟨Z293,Z4103,Z293,Z293⟩,⟨Z1056,(R Z5097 u84 84),Z1056,Z1056⟩,⟨(R Z1870 u98 98),(R (R Z6843 u28 28) u40 40),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u121 Z3048 121),(R (R Z7844 u40 40) u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z4268 u90 90),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R u56 Z1197 56),Z5305,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7097 u28 28),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3384⟩,⟨⟨Z653,Z4439,Z653,Z653⟩,⟨Z1447,Z5486,Z1447,Z1447⟩,⟨(R u121 Z2541 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z875,Z4954,Z875,Z875⟩,⟨(R u1 Z1677 1),Z6305,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 Z2826 56),(R Z7683 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4138 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1099 u54 54),(R Z5132 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z1919,Z6886,Z1919,Z1919⟩,(R Z3121 u122 122)⟩,⟨⟨(R u76 Z573 76),(R Z4306 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u57 Z1245 57),(R Z5340 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2212,(R Z7178 u28 28),Z2212,Z2212⟩,Z3443⟩,⟨⟨(R Z700 u110 110),Z4492,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1499 u125 125),(R Z5554 u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2610 u98 98) u122 122),Z7454,(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3620⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3868,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z919,(R Z5024 u107 107),Z919,Z919⟩,⟨Z1773,(R Z6726 u40 40),Z1773,Z1773⟩,⟨(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),Z7727,(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64),(R (R u56 (R (R Z2902 u40 40) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4184 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1123,(R Z5193 u90 90),Z1123,Z1123⟩,⟨(R (R Z1975 u98 98) u110 110),Z6911,(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u76 Z590 76),Z4348,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1352,(R (R Z5384 u90 90) u107 107),Z1352,Z1352⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7249 u28 28) u98 98),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨Z728,(R Z4603 u107 107),Z728,Z728⟩,⟨Z1574,(R Z5617 u107 107),Z1574,Z1574⟩,⟨Z2647,Z7515,Z2647,Z2647⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z787,Z4696,Z787,Z787⟩,⟨Z1606,Z5700,Z1606,Z1606⟩,⟨(R (R Z2717 u84 84) u120 120),Z7582,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨Z267,(R Z4058 u90 90),Z267,Z267⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5076 u84 84) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1849,Z6814,Z1849,Z1849⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7792 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4253 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z5253,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2069,(R (R Z6996 u28 28) u40 40),Z2069,Z2069⟩,Z3352⟩,⟨⟨Z629,Z4403,Z629,Z629⟩,⟨Z1386,Z5446,Z1386,Z1386⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R Z7322 u28 28),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3803,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R Z4921 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1650,Z5830,Z1650,Z1650⟩,⟨(R Z2767 u125 125),Z7614,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z297,Z4115,Z297,Z297⟩,⟨Z1067,(R Z5107 u84 84),Z1067,Z1067⟩,⟨Z1879,(R (R Z6858 u40 40) u98 98),Z1879,Z1879⟩,Z3071⟩,⟨⟨(R u106 (R u76 Z479 76) 106),(R (R Z4279 u90 90) u107 107),(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,⟨Z1203,(R Z5315 u90 90),Z1203,Z1203⟩,⟨(R u106 Z2166 106),(R Z7123 u40 40),(R u106 Z2166 106),(R u106 Z2166 106)⟩,Z3390⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4450,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5504,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z7385,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3835,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,Z4967,Z882,Z882⟩,⟨(R u65 Z1703 65),(R Z6429 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2838,(R Z7694 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4154 u84 84) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1103,(R (R Z5157 u84 84) u107 107),Z1103,Z1103⟩,⟨Z1923,Z6890,Z1923,Z1923⟩,(R u126 Z3208 126)⟩,⟨⟨(R u76 Z577 76),Z4316,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1274 121),(R Z5347 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u48 Z2259 48),Z7198,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3451⟩,⟨⟨(R Z704 u110 110),Z4508,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1541 126),Z5573,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2629,(R Z7472 u52 52),Z2629,Z2629⟩,Z3641⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3876,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z940,Z5032,Z940,Z940⟩,⟨Z1788,Z6753,Z1788,Z1788⟩,⟨(R u57 Z2935 57),(R (R (R Z7743 u28 28) u40 40) u98 98),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4196,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1127,(R Z5200 u90 90),Z1127,Z1127⟩,⟨(R u7 Z1992 7),Z6921,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u76 Z594 76),Z4356,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1363 u28 28),(R Z5391 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R Z7269 u98 98),Z2339,Z2339⟩,Z3505⟩,⟨⟨(R u71 Z740 71),(R Z4615 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1580,(R Z5623 u107 107),Z1580,Z1580⟩,⟨Z2652,Z7519,Z2652,Z2652⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,Z4714,Z798,Z798⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5741,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7587,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z272,Z4064,Z272,Z272⟩,⟨Z1028,(R (R Z5083 u84 84) u90 90),Z1028,Z1028⟩,⟨Z1861,(R Z6831 u98 98),Z1861,Z1861⟩,⟨(R u57 Z3020 57),(R (R (R Z7810 u40 40) u52 52) u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4258 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z5279 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2080 u112 112) u120 120),Z7016,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3359⟩,⟨⟨Z641,Z4415,Z641,Z641⟩,⟨Z1391,Z5458,Z1391,Z1391⟩,⟨(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),Z7334,(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z854 65),Z4935,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1655,Z5864,Z1655,Z1655⟩,⟨(R u126 Z2803 126),(R (R Z7625 u40 40) u52 52),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4126 u84 84) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,(R Z5115 u84 84),Z1074,Z1074⟩,⟨Z1897,(R Z6869 u40 40),Z1897,Z1897⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨Z512,(R Z4284 u90 90),Z512,Z512⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5321 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R Z7150 u52 52) u98 98),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u98 98) 106) u110 110) u122 122)⟩,Z3417⟩,⟨⟨Z679,Z4462,Z679,Z679⟩,⟨Z1484,(R Z5523 u107 107),Z1484,Z1484⟩,⟨Z2560,Z7407,Z2560,Z2560⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3858,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z909,Z4983,Z909,Z909⟩,⟨Z1718,(R Z6493 u28 28),Z1718,Z1718⟩,⟨(R u127 Z2865 127),(R (R Z7707 u40 40) u98 98),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4168 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1108,(R (R Z5163 u84 84) u107 107),Z1108,Z1108⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z6894,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,(R u127 Z3244 127)⟩,⟨⟨(R u76 Z581 76),(R Z4334 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u121 Z1280 121),(R Z5355 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 (R u76 Z2284 76) 106),Z7212,(R u106 (R u76 Z2284 76) 106),(R u106 (R u76 Z2284 76) 106)⟩,Z3458⟩,⟨⟨(R u7 Z713 7),Z4539,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1553,(R Z5589 u107 107),Z1553,Z1553⟩,⟨(R Z2635 u52 52),(R Z7491 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z956,Z5052,Z956,Z956⟩,⟨Z1797,(R Z6762 u52 52),Z1797,Z1797⟩,⟨(R u57 Z2941 57),(R (R Z7754 u28 28) u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4206,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),Z5214,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1997 7),Z6939,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3317⟩,⟨⟨(R u76 Z598 76),Z4370,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1368,(R Z5410 u90 90),Z1368,Z1368⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7284 u40 40),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3512⟩,⟨⟨(R u71 Z748 71),Z4642,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1585,Z5630,Z1585,Z1585⟩,⟨Z2661,(R (R Z7526 u28 28) u40 40),Z2661,Z2661⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z761,Z4676,Z761,Z761⟩,⟨Z1591,(R Z5674 u107 107),Z1591,Z1591⟩,⟨Z2694,(R Z7547 u40 40),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3923,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z967 u84 84),(R Z5061 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1816 u107 107),Z6799,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2955 121),(R (R Z7762 u28 28) u40 40),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z386,Z4230,Z386,Z386⟩,⟨(R u7 Z1145 7),(R Z5238 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2016 71),(R Z6982 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3325⟩,⟨⟨Z609,(R Z4386 u107 107),Z609,Z609⟩,⟨Z1375,Z5431,Z1375,Z1375⟩,⟨(R u48 Z2406 48),Z7301,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z817 1),(R Z4906 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1639,(R Z5794 u107 107),Z1639,Z1639⟩,⟨Z2749,(R (R Z7592 u28 28) u40 40),Z2749,Z2749⟩⟩,⟨⟨Z290,(R Z4087 u107 107),Z290,Z290⟩,⟨Z1049,(R (R Z5093 u84 84) u107 107),Z1049,Z1049⟩,⟨(R Z1867 u98 98),(R Z6837 u52 52),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u57 Z3034 57),(R (R Z7825 u40 40) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4264 u90 90),Z440,Z440⟩,⟨(R u56 Z1191 56),Z5288,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u57 Z2097 57),(R Z7048 u40 40),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3378⟩,⟨⟨Z650,(R Z4435 u107 107),Z650,Z650⟩,⟨(R u76 Z1430 76),(R Z5479 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2518 57),Z7347,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3826,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z868,(R Z4946 u90 90),Z868,Z868⟩,⟨(R u1 Z1663 1),(R Z6149 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2818 126),(R (R Z7647 u28 28) u40 40),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4134 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1082,(R Z5127 u84 84),Z1082,Z1082⟩,⟨Z1905,Z6878,Z1905,Z1905⟩,(R Z3118 u122 122)⟩,⟨⟨Z519,(R Z4296 u90 90),Z519,Z519⟩,⟨Z1235,(R (R Z5331 u90 90) u107 107),Z1235,Z1235⟩,⟨Z2204,(R Z7166 u40 40),Z2204,Z2204⟩,Z3428⟩,⟨⟨Z686,Z4482,Z686,Z686⟩,⟨(R Z1496 u125 125),Z5530,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2599,Z7437,Z2599,Z2599⟩,Z3617⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3863,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u90 90),Z5010,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1735,(R Z6673 u40 40),Z1735,Z1735⟩,⟨(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R Z7716 u52 52),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2899 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4176 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,(R Z5181 u84 84),Z1118,Z1118⟩,⟨(R (R Z1971 u98 98) u110 110),(R Z6899 u52 52),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u76 Z587 76),Z4340,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1312 u28 28),(R Z5367 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7228 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R u7 Z722 7),(R Z4599 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1559,Z5596,Z1559,Z1559⟩,⟨Z2644,(R Z7502 u28 28),Z2644,Z2644⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u48 Z778 48),Z4687,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨(R u127 Z1597 127),Z5681,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2713 u120 120),(R Z7568 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z261,Z3967,Z261,Z261⟩,⟨Z973,(R Z5071 u84 84),Z973,Z973⟩,⟨Z1822,(R Z6808 u28 28),Z1822,Z1822⟩,⟨(R u121 Z2962 121),(R Z7777 u40 40),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4239,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1158 71),(R Z5249 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2022 71),(R Z6992 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3339⟩,⟨⟨Z621,Z4391,Z621,Z621⟩,⟨Z1379,Z5439,Z1379,Z1379⟩,⟨(R u127 Z2443 127),(R Z7310 u28 28),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3787,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z840 65),(R Z4913 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1644,(R Z5812 u107 107),Z1644,Z1644⟩,⟨Z2761,(R Z7596 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z294,Z4108,Z294,Z294⟩,⟨Z1058,(R Z5100 u84 84),Z1058,Z1058⟩,⟨Z1871,(R (R Z6846 u28 28) u52 52),Z1871,Z1871⟩,⟨(R u127 (R u121 Z3055 121) 127),(R (R Z7846 u40 40) u52 52),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4271 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u56 Z1200 56),Z5308,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7099 u98 98),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3385⟩,⟨⟨Z654,Z4440,Z654,Z654⟩,⟨Z1461,Z5494,Z1461,Z1461⟩,⟨(R u121 Z2542 121),Z7364,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3830,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z877,Z4958,Z877,Z877⟩,⟨(R u65 Z1698 65),Z6357,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2828 56),(R Z7690 u28 28),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4139 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5134 u84 84),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1920,Z6887,Z1920,Z1920⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z574 76),(R Z4307 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u57 Z1248 57),(R (R Z5343 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z7188,Z2242,Z2242⟩,Z3445⟩,⟨⟨(R Z701 u110 110),Z4494,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1530 126),(R Z5557 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2611 u98 98) u122 122),(R Z7461 u98 98),(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3632⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3873,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z926,(R Z5027 u107 107),Z926,Z926⟩,⟨Z1779,(R Z6743 u40 40),Z1779,Z1779⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R Z7728 u52 52),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4190 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1124,(R Z5195 u90 90),Z1124,Z1124⟩,⟨(R (R Z1976 u98 98) u110 110),Z6918,(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u76 Z591 76),Z4351,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1358,(R (R Z5385 u90 90) u107 107),Z1358,Z1358⟩,⟨Z2332,(R Z7250 u28 28),Z2332,Z2332⟩,Z3500⟩,⟨⟨(R u71 Z733 71),(R Z4608 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1577 u63 63),(R Z5619 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2648,Z7516,Z2648,Z2648⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z790 76),Z4702,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1614,Z5703,Z1614,Z1614⟩,⟨(R (R Z2718 u84 84) u120 120),Z7584,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z268,(R Z4059 u90 90),Z268,Z268⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1850,(R Z6816 u52 52),Z1850,Z1850⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7798 u40 40) u98 98),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4254 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5256,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z6998 u28 28),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3353⟩,⟨⟨Z631,Z4404,Z631,Z631⟩,⟨Z1388,Z5448,Z1388,Z1388⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z7326,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3805,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z849 65),(R Z4928 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1652,Z5833,Z1652,Z1652⟩,⟨(R Z2769 u125 125),Z7615,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z298,Z4116,Z298,Z298⟩,⟨Z1070,(R Z5110 u84 84),Z1070,Z1070⟩,⟨Z1893,(R Z6864 u40 40),Z1893,Z1893⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u106 (R u76 Z481 76) 106),(R (R Z4280 u90 90) u107 107),(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,⟨Z1210,(R Z5316 u90 90),Z1210,Z1210⟩,⟨(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R Z7132 u28 28) u40 40),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2183 u98 98) 106) u110 110) u122 122)⟩,Z3412⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4451,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1473 u61 61),(R Z5512 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2550 121),(R Z7386 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3606⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨Z885,Z4971,Z885,Z885⟩,⟨(R u65 Z1704 65),Z6437,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2851 u63 63),(R (R Z7695 u28 28) u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4155 u84 84) u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,(R (R Z5159 u84 84) u107 107),Z1105,Z1105⟩,⟨Z1924,(R Z6891 u28 28),Z1924,Z1924⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z578 76),Z4318,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1276 121),(R Z5348 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2266 u12 12) u42 42),Z7202,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,Z3454⟩,⟨⟨Z705,(R Z4520 u107 107),Z705,Z705⟩,⟨(R u126 Z1542 126),Z5575,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2630,(R Z7479 u40 40),Z2630,Z2630⟩,Z3642⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3877,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z942,Z5034,Z942,Z942⟩,⟨Z1790,Z6757,Z1790,Z1790⟩,⟨(R u57 Z2936 57),(R (R (R Z7746 u28 28) u52 52) u98 98),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4199,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1128,(R Z5206 u90 90),Z1128,Z1128⟩,⟨(R u7 Z1993 7),Z6923,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u76 Z595 76),Z4362,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1364 u28 28),(R Z5392 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7273 u40 40),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3506⟩,⟨⟨(R u71 Z742 71),Z4631,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1581,Z5626,Z1581,Z1581⟩,⟨Z2656,(R Z7520 u52 52),Z2656,Z2656⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z801 76),Z4715,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1633,Z5745,Z1633,Z1633⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7588 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z284,Z4067,Z284,Z284⟩,⟨Z1032,(R (R Z5084 u84 84) u90 90),Z1032,Z1032⟩,⟨Z1862,Z6832,Z1862,Z1862⟩,⟨(R u57 Z3021 57),(R Z7812 u98 98),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4259 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R Z5280 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z7017 u40 40),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3372⟩,⟨⟨Z644,Z4416,Z644,Z644⟩,⟨Z1392,Z5462,Z1392,Z1392⟩,⟨Z2507,Z7336,Z2507,Z2507⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z856 65),(R Z4937 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1656,(R Z6009 u40 40),Z1656,Z1656⟩,⟨(R u126 Z2806 126),Z7627,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4127 u84 84) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1075,(R (R Z5118 u84 84) u107 107),Z1075,Z1075⟩,⟨Z1899,(R Z6874 u40 40),Z1899,Z1899⟩,Z3102⟩,⟨⟨(R Z514 u12 12),(R Z4290 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5322 u90 90),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R Z7153 u40 40),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u98 98) 106) u110 110) u122 122)⟩,Z3422⟩,⟨⟨Z680,Z4463,Z680,Z680⟩,⟨Z1485,Z5524,Z1485,Z1485⟩,⟨Z2570,(R Z7413 u28 28),Z2570,Z2570⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3859,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z911 u84 84) u90 90),Z4989,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1724,(R Z6513 u40 40),Z1724,Z1724⟩,⟨(R u127 Z2866 127),(R Z7708 u98 98),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4170 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1109,(R Z5166 u84 84),Z1109,Z1109⟩,⟨Z1953,Z6895,Z1953,Z1953⟩,(R u127 Z3245 127)⟩,⟨⟨(R u76 Z582 76),(R Z4335 u107 107),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1282 u90 90),(R Z5357 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u76 Z2288 76),Z7216,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3465⟩,⟨⟨(R u7 Z714 7),Z4547,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1554,Z5590,Z1554,Z1554⟩,⟨(R Z2638 u52 52),Z7494,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3903 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z958,(R (R Z5057 u84 84) u90 90),Z958,Z958⟩,⟨Z1803,(R Z6774 u40 40),Z1803,Z1803⟩,⟨(R u57 Z2945 57),(R (R Z7757 u28 28) u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4208,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),Z5216,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2007 71),(R Z6949 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3318⟩,⟨⟨Z599,Z4371,Z599,Z599⟩,⟨Z1369,(R Z5413 u90 90),Z1369,Z1369⟩,⟨(R Z2347 u125 125),Z7287,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3515⟩,⟨⟨(R u71 Z749 71),Z4643,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1586 127),Z5641,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2662,(R Z7528 u28 28),Z2662,Z2662⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z768 48),Z4678,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u127 Z1592 127),(R Z5675 u107 107),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2695,(R Z7550 u52 52),Z2695,Z2695⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3927,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z5064 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1817 u107 107),(R Z6801 u40 40),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2956 121),(R (R Z7764 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,Z4231,Z387,Z387⟩,⟨(R u7 Z1146 7),Z5239,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2018 71),Z6985,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3326⟩,⟨⟨Z615,(R Z4387 u107 107),Z615,Z615⟩,⟨Z1376,Z5432,Z1376,Z1376⟩,⟨(R u48 Z2408 48),Z7307,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3783,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z819 1),(R Z4907 u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1640,(R Z5802 u107 107),Z1640,Z1640⟩,⟨Z2755,(R Z7593 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z291,Z4091,Z291,Z291⟩,⟨Z1051,(R Z5094 u84 84),Z1051,Z1051⟩,⟨(R Z1868 u98 98),(R Z6839 u28 28),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7827,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z446,(R Z4266 u90 90),Z446,Z446⟩,⟨Z1193,Z5290,Z1193,Z1193⟩,⟨(R u57 Z2099 57),(R Z7077 u40 40),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3380⟩,⟨⟨Z651,(R Z4436 u107 107),Z651,Z651⟩,⟨(R u76 Z1439 76),Z5482,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u121 Z2535 121),(R Z7356 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z869,(R Z4948 u90 90),Z869,Z869⟩,⟨(R u1 Z1666 1),Z6245,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2821 u120 120),(R (R Z7650 u28 28) u52 52),(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4135 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5129 u84 84) u107 107),Z1088,Z1088⟩,⟨Z1911,Z6884,Z1911,Z1911⟩,(R Z3119 u122 122)⟩,⟨⟨(R u76 Z525 76),(R Z4299 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1239 57),(R Z5332 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,(R Z7168 u52 52),Z2207,Z2207⟩,Z3430⟩,⟨⟨Z692,Z4484,Z692,Z692⟩,⟨(R Z1497 u125 125),Z5536,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2607 u98 98) u122 122),(R Z7446 u28 28),(R (R Z2607 u98 98) u122 122),(R (R Z2607 u98 98) u122 122)⟩,Z3618⟩⟩,⟨⟨⟨Z141,Z3864,Z141,Z141⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5021 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1765,Z6705,Z1765,Z1765⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z7723 u40 40),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4182 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1119,(R Z5185 u84 84),Z1119,Z1119⟩,⟨(R (R Z1972 u98 98) u110 110),Z6900,(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u76 Z588 76),Z4346,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5371 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7245,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u7 Z723 7),(R Z4600 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,(R Z5599 u107 107),Z1564,Z1564⟩,⟨Z2645,(R Z7510 u52 52),Z2645,Z2645⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z779 u12 12),Z4688,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1598 127),Z5685,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7578 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z263,Z4055,Z263,Z263⟩,⟨Z976,(R (R Z5073 u84 84) u90 90),Z976,Z976⟩,⟨Z1827,Z6811,Z1827,Z1827⟩,⟨(R u121 Z2963 121),Z7779,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4247,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),Z5250,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2023 71),(R Z6994 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3341⟩,⟨⟨Z625,Z4399,Z625,Z625⟩,⟨Z1384,Z5441,Z1384,Z1384⟩,⟨(R (R Z2449 u107 107) u112 112),Z7314,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4915 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1646,Z5823,Z1646,Z1646⟩,⟨Z2764,(R (R Z7607 u40 40) u98 98),Z2764,Z2764⟩⟩,⟨⟨Z295,Z4113,Z295,Z295⟩,⟨Z1062,(R Z5103 u84 84),Z1062,Z1062⟩,⟨Z1873,(R Z6847 u28 28),Z1873,Z1873⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7848 u40 40) u52 52),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u106 (R u76 Z470 76) 106),(R (R Z4277 u90 90) u107 107),(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,⟨(R u56 Z1201 56),(R Z5313 u90 90),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u121 Z2126 121),(R Z7102 u40 40),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨Z657,Z4446,Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),Z5497,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2544 121),(R Z7378 u40 40),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3832,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z879,Z4960,Z879,Z879⟩,⟨(R u65 Z1700 65),Z6405,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u56 Z2829 56),(R Z7691 u28 28),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4142 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5136 u84 84),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1921,Z6888,Z1921,Z1921⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z575 76),(R Z4308 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u57 Z1250 57),(R Z5344 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u48 Z2247 48),(R Z7192 u28 28),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3446⟩,⟨⟨(R Z702 u110 110),Z4500,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1535 126),Z5560,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2612 u98 98) u122 122),(R (R Z7463 u40 40) u98 98),(R (R Z2612 u98 98) u122 122),(R (R Z2612 u98 98) u122 122)⟩,Z3633⟩⟩,⟨⟨⟨Z164,Z3874,Z164,Z164⟩,⟨Z932,Z5030,Z932,Z932⟩,⟨Z1782,Z6750,Z1782,Z1782⟩,⟨(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R Z7734 u28 28),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64),(R (R u56 (R (R (R Z2904 u40 40) u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4191 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1125,(R Z5196 u90 90),Z1125,Z1125⟩,⟨Z1977,Z6919,Z1977,Z1977⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u76 Z592 76),Z4352,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1359,(R (R Z5386 u90 90) u107 107),Z1359,Z1359⟩,⟨Z2334,(R (R Z7255 u28 28) u52 52),Z2334,Z2334⟩,Z3501⟩,⟨⟨(R u71 Z736 71),(R Z4613 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1578 u63 63),(R Z5620 u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2649,(R Z7517 u40 40),Z2649,Z2649⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z795 76),Z4703,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5723 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2719,Z7585,Z2719,Z2719⟩⟩,⟨⟨Z269,(R Z4060 u90 90),Z269,Z269⟩,⟨Z1023,(R (R Z5080 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1851,(R Z6824 u40 40),Z1851,Z1851⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7803 u40 40) u98 98),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4255 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5266,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2078 u112 112),(R (R Z6999 u28 28) u52 52),(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3355⟩,⟨⟨Z632,Z4408,Z632,Z632⟩,⟨Z1389,Z5449,Z1389,Z1389⟩,⟨(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),Z7332,(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3806,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z851 65),Z4929,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1653,Z5855,Z1653,Z1653⟩,⟨(R Z2770 u125 125),(R Z7623 u40 40),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4122 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,(R Z5111 u84 84),Z1072,Z1072⟩,⟨Z1894,Z6866,Z1894,Z1894⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u106 Z484 106),(R Z4282 u90 90),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1222,(R (R Z5318 u90 90) u107 107),Z1222,Z1222⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z7135 u28 28) u52 52),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,Z3413⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4454,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,Z5513,Z1475,Z1475⟩,⟨(R u121 Z2551 121),(R Z7393 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z887,Z4977,Z887,Z887⟩,⟨(R Z1706 u98 98),Z6449,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u127 Z2862 127),Z7698,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4166 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1106,(R (R Z5160 u84 84) u107 107),Z1106,Z1106⟩,⟨Z1931,Z6892,Z1931,Z1931⟩,(R u127 Z3242 127)⟩,⟨⟨(R u76 Z579 76),Z4319,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1277 121),(R Z5350 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2282 106),Z7204,(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3455⟩,⟨⟨(R u7 Z707 7),Z4531,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1546 126),Z5579,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,(R (R Z7481 u40 40) u52 52),Z2632,Z2632⟩,Z3644⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3878,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z943,Z5045,Z943,Z943⟩,⟨Z1791,(R Z6759 u40 40),Z1791,Z1791⟩,⟨(R u57 Z2939 57),(R (R Z7749 u28 28) u40 40),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4200,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z6925,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u76 Z596 76),Z4363,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R Z1365 u28 28),(R Z5395 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7275,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3509⟩,⟨⟨(R u71 Z745 71),Z4636,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1582,Z5627,Z1582,Z1582⟩,⟨Z2658,(R Z7524 u28 28),Z2658,Z2658⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z808 u112 112),Z4716,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1635,Z5748,Z1635,Z1635⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7589 u28 28) u98 98),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z287,Z4071,Z287,Z287⟩,⟨Z1044,(R (R Z5086 u84 84) u90 90),Z1044,Z1044⟩,⟨Z1863,(R Z6834 u40 40),Z1863,Z1863⟩,⟨(R u57 Z3022 57),(R Z7818 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4260 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R Z5283 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2082 u112 112) u120 120),Z7024,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3373⟩,⟨⟨Z646,Z4422,Z646,Z646⟩,⟨Z1393,(R Z5473 u107 107),Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z7337,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3822,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z859,(R Z4940 u90 90),Z859,Z859⟩,⟨Z1657,Z6029,Z1657,Z1657⟩,⟨(R u126 Z2807 126),Z7636,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4128 u84 84) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1076,(R Z5119 u84 84),Z1076,Z1076⟩,⟨Z1900,(R Z6875 u40 40),Z1900,Z1900⟩,Z3106⟩,⟨⟨(R Z515 u12 12),(R Z4291 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1232 u120 120),(R Z5323 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2194,(R Z7158 u40 40),Z2194,Z2194⟩,Z3424⟩,⟨⟨Z681,Z4472,Z681,Z681⟩,⟨Z1487,Z5526,Z1487,Z1487⟩,⟨(R (R Z2581 u52 52) u54 54),Z7416,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3614⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3860,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4993 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1731,(R (R Z6549 u28 28) u40 40),Z1731,Z1731⟩,⟨(R u127 Z2868 127),(R Z7713 u40 40),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4171 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1112,(R Z5167 u84 84),Z1112,Z1112⟩,⟨Z1954,(R Z6896 u40 40),Z1954,Z1954⟩,(R u127 Z3246 127)⟩,⟨⟨(R u76 Z584 76),(R Z4336 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5358 u90 90),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2295,(R Z7217 u28 28),Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u7 Z716 7),Z4548,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1555,Z5592,Z1555,Z1555⟩,⟨Z2640,Z7497,Z2640,Z2640⟩,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3911 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z961,(R Z5058 u84 84),Z961,Z961⟩,⟨(R Z1813 u107 107),(R Z6788 u40 40),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2946 57),(R (R Z7759 u28 28) u40 40),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4211,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5220,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2010 71),(R Z6961 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3319⟩,⟨⟨Z602,Z4374,Z602,Z602⟩,⟨Z1370,Z5423,Z1370,Z1370⟩,⟨Z2401,(R Z7290 u52 52),Z2401,Z2401⟩,Z3517⟩,⟨⟨(R u71 Z751 71),Z4644,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1588 127),Z5645,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2663,(R (R Z7529 u28 28) u52 52),Z2663,Z2663⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z773 48),Z4679,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨(R u127 Z1594 127),(R Z5676 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2700,(R (R Z7559 u40 40) u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3939 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z969,(R Z5065 u84 84),Z969,Z969⟩,⟨Z1818,Z6802,Z1818,Z1818⟩,⟨(R u121 Z2957 121),(R (R Z7766 u28 28) u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4234,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5241,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2019 71),Z6986,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3333⟩,⟨⟨Z618,(R Z4388 u107 107),Z618,Z618⟩,⟨Z1377,(R Z5434 u107 107),Z1377,Z1377⟩,⟨(R Z2427 u63 63),Z7308,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R Z4909 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1642,(R Z5805 u107 107),Z1642,Z1642⟩,⟨Z2757,(R Z7594 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z292,Z4092,Z292,Z292⟩,⟨Z1054,(R Z5096 u84 84),Z1054,Z1054⟩,⟨Z1869,(R Z6841 u28 28),Z1869,Z1869⟩,⟨(R u121 Z3046 121),(R Z7843 u40 40),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4267 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u56 Z1195 56),Z5301,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7090 u40 40),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3382⟩,⟨⟨Z652,Z4438,Z652,Z652⟩,⟨(R (R Z1442 u84 84) u90 90),Z5483,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2538 121),(R (R Z7357 u28 28) u40 40),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z873,(R Z4950 u90 90),Z873,Z873⟩,⟨(R u1 Z1672 1),Z6281,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R Z7668 u40 40),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z320 71),(R Z4136 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5130 u84 84),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1914,Z6885,Z1914,Z1914⟩,(R Z3120 u122 122)⟩,⟨⟨(R Z545 u107 107),(R Z4305 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1242 57),(R Z5338 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z7174,Z2210,Z2210⟩,Z3441⟩,⟨⟨Z695,Z4490,Z695,Z695⟩,⟨(R Z1498 u125 125),(R Z5553 u107 107),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2608 u122 122),(R (R Z7451 u28 28) u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3619⟩⟩,⟨⟨⟨Z160,Z3866,Z160,Z160⟩,⟨Z917,(R Z5023 u107 107),Z917,Z917⟩,⟨Z1770,Z6713,Z1770,Z1770⟩,⟨(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56),(R Z7724 u40 40),(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56),(R u56 (R (R (R Z2901 u40 40) u52 52) u54 54) 56)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4183 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,(R Z5188 u84 84),Z1121,Z1121⟩,⟨(R Z1974 u110 110),Z6901,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u76 Z589 76),Z4347,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1341,(R (R Z5382 u90 90) u107 107),Z1341,Z1341⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7248 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3495⟩,⟨⟨(R u7 Z725 7),(R Z4602 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1565,Z5606,Z1565,Z1565⟩,⟨Z2646,(R Z7512 u28 28),Z2646,Z2646⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z785 76),Z4695,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1600,Z5696,Z1600,Z1600⟩,⟨(R (R Z2715 u84 84) u120 120),Z7581,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨Z266,Z4056,Z266,Z266⟩,⟨Z982,(R (R Z5075 u84 84) u90 90),Z982,Z982⟩,⟨Z1833,(R Z6813 u40 40),Z1833,Z1833⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7787 u40 40),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4248,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z5252,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2057,(R Z6995 u28 28),Z2057,Z2057⟩,Z3351⟩,⟨⟨Z628,Z4400,Z628,Z628⟩,⟨Z1385,(R Z5445 u107 107),Z1385,Z1385⟩,⟨(R u48 Z2461 48),Z7320,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3801,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R Z4919 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1649,Z5826,Z1649,Z1649⟩,⟨(R Z2766 u125 125),(R Z7613 u40 40),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z296,Z4114,Z296,Z296⟩,⟨Z1064,(R (R Z5106 u84 84) u107 107),Z1064,Z1064⟩,⟨Z1876,(R Z6851 u40 40),Z1876,Z1876⟩,(R u121 Z3059 121)⟩,⟨⟨(R u106 Z473 106),(R (R Z4278 u90 90) u107 107),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u56 Z1202 56),(R Z5314 u90 90),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u121 Z2128 121),(R Z7120 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨Z663,Z4447,Z663,Z663⟩,⟨(R (R Z1470 u30 30) u61 61),Z5501,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z7384,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3833,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z880,Z4964,Z880,Z880⟩,⟨(R u65 Z1701 65),(R Z6409 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u56 Z2832 56),(R (R Z7692 u28 28) u40 40),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4147 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5146 u84 84),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1922,Z6889,Z1922,Z1922⟩,(R u126 Z3203 126)⟩,⟨⟨(R u76 Z576 76),Z4315,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u57 Z1251 57),(R Z5346 u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u48 Z2248 48),Z7195,(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3447⟩,⟨⟨(R Z703 u110 110),Z4506,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1536 126),Z5564,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2613,Z7470,Z2613,Z2613⟩,Z3635⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3875,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z938,Z5031,Z938,Z938⟩,⟨Z1787,Z6751,Z1787,Z1787⟩,⟨(R u57 Z2933 57),(R (R Z7739 u28 28) u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4195,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1126,(R (R Z5199 u90 90) u107 107),Z1126,Z1126⟩,⟨(R u7 Z1990 7),Z6920,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u76 Z593 76),Z4355,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1362 u28 28),(R (R Z5388 u90 90) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2336,(R (R Z7267 u40 40) u98 98),Z2336,Z2336⟩,Z3503⟩,⟨⟨(R u71 Z739 71),(R Z4614 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1579 u63 63),(R Z5621 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2651,Z7518,Z2651,Z2651⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z796 76),Z4704,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5730,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z7586 u52 52),Z2735,Z2735⟩⟩,⟨⟨Z270,Z4062,Z270,Z270⟩,⟨Z1025,(R (R Z5082 u84 84) u90 90),Z1025,Z1025⟩,⟨Z1854,(R Z6829 u28 28),Z1854,Z1854⟩,⟨Z3018,(R (R Z7808 u40 40) u98 98),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R Z4256 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5277 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2079 u120 120),(R Z7000 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3357⟩,⟨⟨Z635,Z4414,Z635,Z635⟩,⟨Z1390,Z5452,Z1390,Z1390⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),(R Z7333 u28 28),(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3808,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z853 65),Z4931,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1654,Z5858,Z1654,Z1654⟩,⟨(R Z2771 u125 125),(R Z7624 u40 40),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4123 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1073,(R Z5113 u84 84),Z1073,Z1073⟩,⟨Z1895,(R Z6867 u52 52),Z1895,Z1895⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z509,(R Z4283 u90 90),Z509,Z509⟩,⟨(R Z1229 u84 84),(R Z5319 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R Z7147 u40 40) u98 98),(R (R u106 (R Z2186 u98 98) 106) u122 122),(R (R u106 (R Z2186 u98 98) 106) u122 122)⟩,Z3415⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4461,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1479,Z5519,Z1479,Z1479⟩,⟨Z2556,Z7404,Z2556,Z2556⟩,Z3610⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3854,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,(R Z4982 u107 107),Z897,Z897⟩,⟨Z1713,(R Z6473 u40 40),Z1713,Z1713⟩,⟨Z2863,(R Z7705 u98 98),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z329 71),(R Z4167 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1107,(R (R Z5161 u84 84) u107 107),Z1107,Z1107⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z6893 u98 98),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,(R u127 Z3243 127)⟩,⟨⟨(R u76 Z580 76),Z4322,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1279 121),(R (R Z5354 u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 (R u76 Z2283 76) 106),(R Z7205 u28 28),(R u106 (R u76 Z2283 76) 106),(R u106 (R u76 Z2283 76) 106)⟩,Z3456⟩,⟨⟨(R u7 Z710 7),Z4535,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1547 u90 90),Z5582,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2634 u52 52),Z7490,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,⟨Z954,Z5049,Z954,Z954⟩,⟨Z1794,Z6761,Z1794,Z1794⟩,⟨(R u57 Z2940 57),(R (R Z7752 u28 28) u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4203,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R Z5213 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z6926,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u76 Z597 76),Z4364,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1366 u28 28),(R Z5406 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7283 u40 40),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3510⟩,⟨⟨(R u71 Z746 71),Z4641,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u127 Z1583 127),Z5628,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2660,(R Z7525 u28 28),Z2660,Z2660⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z811,(R Z4904 u84 84),Z811,Z811⟩,⟨Z1637,(R Z5790 u107 107),Z1637,Z1637⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7590 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z288,Z4074,Z288,Z288⟩,⟨Z1046,(R Z5089 u84 84),Z1046,Z1046⟩,⟨Z1864,Z6835,Z1864,Z1864⟩,⟨(R u57 Z3032 57),(R Z7823 u40 40),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4262 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5286,Z1182,Z1182⟩,⟨Z2083,(R Z7032 u52 52),Z2083,Z2083⟩,Z3375⟩,⟨⟨Z647,Z4427,Z647,Z647⟩,⟨(R u76 Z1426 76),(R Z5475 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2512 57),(R Z7338 u40 40),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z864,(R (R Z4943 u90 90) u107 107),Z864,Z864⟩,⟨Z1658,Z6057,Z1658,Z1658⟩,⟨(R u126 Z2815 126),Z7637,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4130 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1077,(R Z5121 u84 84),Z1077,Z1077⟩,⟨Z1902,(R (R Z6876 u40 40) u52 52),Z1902,Z1902⟩,Z3115⟩,⟨⟨(R Z517 u12 12),(R Z4294 u90 90),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5325 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2196,(R Z7163 u40 40),Z2196,Z2196⟩,Z3425⟩,⟨⟨Z683,(R Z4478 u107 107),Z683,Z683⟩,⟨Z1490,Z5527,Z1490,Z1490⟩,⟨(R (R Z2582 u52 52) u54 54),Z7419,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3615⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3861,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z913 u84 84),Z4996,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1733 u42 42),(R Z6633 u40 40),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u127 Z2869 127),Z7714,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4172 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1114,(R Z5168 u84 84),Z1114,Z1114⟩,⟨Z1960,Z6897,Z1960,Z1960⟩,(R u127 Z3247 127)⟩,⟨⟨(R u76 Z585 76),Z4338,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5361 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2310,Z7224,Z2310,Z2310⟩,Z3470⟩,⟨⟨(R u7 Z719 7),(R Z4592 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1556,Z5593,Z1556,Z1556⟩,⟨Z2642,(R Z7499 u52 52),Z2642,Z2642⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3915,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z964 u84 84),(R Z5059 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1814,Z6795,Z1814,Z1814⟩,⟨(R u57 Z2947 57),(R (R Z7760 u28 28) u40 40),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4219 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5233,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2012 71),(R Z6972 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3321⟩,⟨⟨Z605,Z4376,Z605,Z605⟩,⟨Z1372,Z5425,Z1372,Z1372⟩,⟨(R u48 Z2402 48),Z7295,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3519⟩,⟨⟨Z754,Z4674,Z754,Z754⟩,⟨(R u127 Z1589 127),Z5648,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2664,(R Z7530 u28 28),Z2664,Z2664⟩,Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32400 ok32400)
