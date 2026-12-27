import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s19735 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 134699570298892) (lf 155653) (lf 155653)) (node (lf 12953460881) (lf 9932374036) (lf 12953460881) (lf 12953460881)) (lf 1144036915530023070) (lf 3375485)) (node (node (lf 5435957257) (lf 134701314785312) (lf 5435957257) (lf 5435957257)) (node (lf 106115624304816) (lf 108862791794726) (lf 106115624304816) (lf 106115624304816)) (lf 17114718439) (lf 119858310889516)) (node (node (lf 18143888236565) (lf 1130522265537675312) (lf 18143888236565) (lf 18143888236565)) (lf 1486237360290619458) (lf 2089211) (lf 136351656640566)) (node (node (lf 127005875364007) (lf 7969732104954111623176) (lf 127005875364007) (lf 127005875364007)) (lf 8120901717) (lf 3227943) (lf 139654620758136))) (node (node (node (lf 4630585349) (lf 1130507970007253012) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669479) (lf 7305766419586253045782) (lf 135802102669479) (lf 135802102669479)) (lf 827491) (lf 9371720694350722990108)) (node (node (lf 12013723795) (lf 138003608223776) (lf 12013723795) (lf 12013723795)) (node (lf 55531042054213) (lf 13557497930) (lf 55531042054213) (lf 55531042054213)) (lf 2056437) (lf 1572928)) (node (node (lf 6375612447) (lf 2007224) (lf 6375612447) (lf 6375612447)) (lf 13893198023) (lf 1720444884563640414) (lf 9371981917422762115126)) (node (node (lf 11678343330) (lf 7305577262904345001996) (lf 11678343330) (lf 11678343330)) (lf 16711950553) (lf 3227973) (lf 1130480481410842632))) (node (node (node (lf 1122313) (lf 1130500273559961622) (lf 1122313) (lf 1122313)) (node (lf 12953559213) (lf 972862187813208090) (lf 12953559213) (lf 12953559213)) (lf 9003074083391570215076) (lf 109961632350236)) (node (node (lf 10671546515) (lf 16443015204) (lf 10671546515) (lf 10671546515)) (node (lf 1630279) (lf 118760409858116) (lf 1630279) (lf 1630279)) (lf 958565) (lf 2031736)) (node (node (lf 10625756950164884652048) (lf 16443293766) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14698586323) (lf 3449251) (lf 8486457142587358347328)) (node (node (lf 8707709976289488486564) (lf 891789696731185164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 9224371956382669815962) (lf 3490133) (lf 138001058430984))) (node (node (node (lf 94568470151309) (lf 1103472078994309146) (lf 94568470151309) (lf 94568470151309)) (node (lf 1144019871287656622) (lf 655392) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 1108016365720617126) (lf 1409068)) (node (node (lf 118757323341960) (lf 134702523826218) (lf 118757323341960) (lf 118757323341960)) (lf 48933703852101) (lf 17114800375) (lf 139653278580836)) (node (node (lf 8338730055520019054755) (lf 16443441240) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121510330671253) (lf 3293455) (lf 9150593976835685220424)) (node (node (lf 11879702695) (lf 6051225691885624573972) (lf 11879702695) (lf 11879702695)) (lf 6510338139) (lf 3391851) (lf 1103464381473275916)))) (node (node (node (node (lf 1161964990027153412) (lf 1130525561656688652) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12282388643) (lf 111060607123476) (lf 12282388643) (lf 12282388643)) (lf 53332689952801) (lf 3473789)) (node (node (lf 9731940489) (lf 16443179040) (lf 9731940489) (lf 9731940489)) (node (lf 4765294659) (lf 972878685991010346) (lf 4765294659) (lf 4765294659)) (lf 17114718383) (lf 8265096202707324796972)) (node (node (lf 86322065875085) (lf 134702926594110) (lf 86322065875085) (lf 86322065875085)) (lf 119860593516738) (lf 2056429) (lf 9150539923744552026166)) (node (node (lf 126456052433063) (lf 7969786148149640167432) (lf 126456052433063) (lf 126456052433063)) (lf 53332287332425) (lf 3457321) (lf 9371954912317672259668))) (node (node (node (lf 2483200005) (lf 134700107169812) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925158) (lf 108861718052886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369789603) (lf 119857237147676)) (node (node (lf 1220629) (lf 1130496975964553252) (lf 1220629) (lf 1220629)) (node (lf 125907571876035) (lf 15973417070) (lf 125907571876035) (lf 125907571876035)) (lf 2056439) (lf 1638472)) (node (node (lf 4228112407) (lf 138001460625470) (lf 4228112407) (lf 4228112407)) (lf 16040714439) (lf 140203773386943) (lf 8265042170506912530496)) (node (node (lf 24741897609229) (lf 6125012663782550487052) (lf 24741897609229) (lf 24741897609229)) (lf 52233044189259) (lf 3342663) (lf 1130485978969063432))) (node (node (node (lf 13490069641) (lf 1130512368188047382) (lf 13490069641) (lf 13490069641)) (node (lf 1564735) (lf 12349292570) (lf 1564735) (lf 1564735)) (lf 13208400242012121219142) (lf 123155772080156)) (node (node (lf 100066162565266) (lf 134702523793446) (lf 100066162565266) (lf 100066162565266)) (node (lf 113263121064130) (lf 13288210502) (lf 113263121064130) (lf 113263121064130)) (lf 2007253) (lf 126458065109076)) (node (node (lf 2617548835) (lf 1130522267282505802) (lf 2617548835) (lf 2617548835)) (lf 14698569875) (lf 3227913) (lf 9150593972437638709312)) (node (node (lf 1433647) (lf 90169349013516) (lf 1433647) (lf 1433647)) (lf 6241869853) (lf 3391835) (lf 1130514566271811592))) (node (node (node (lf 1433745) (lf 1130500273828397082) (lf 1433745) (lf 1433745)) (node (lf 1144019320927797406) (lf 7969741127546529169444) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1630363545496207434) (lf 136350985551916)) (node (node (lf 1269787) (lf 1130514568553513002) (lf 1269787) (lf 1269787)) (lf 12101460473106039095364) (lf 17114783927) (lf 8043645207327418089526)) (node (node (lf 125905692565667) (lf 1130534363252768862) (lf 125905692565667) (lf 125905692565667)) (lf 9003002017000365523092) (lf 3211543) (lf 123159530176596)) (node (node (lf 12819226795) (lf 7231817312605183361044) (lf 12819226795) (lf 12819226795)) (lf 105785658228184424664121374) (lf 3359091) (lf 134699569905676)))) (node (node (node (node (lf 1335443) (lf 1130488178797658132) (lf 1335443) (lf 1335443)) (node (lf 30239992635415) (lf 693636808134836246) (lf 30239992635415) (lf 30239992635415)) (lf 12986944728738600517664) (lf 3408255)) (node (node (lf 1543675923) (lf 134703328296992) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 12349472816) (lf 13624713411) (lf 13624713411)) (lf 15973843120) (lf 105565330604086)) (node (node (lf 990878240020267148) (lf 138001998348358) (lf 990878240020267148) (lf 990878240020267148)) (lf 6376005711) (lf 2007261) (lf 9371927874227233570870)) (node (node (lf 3288637449) (lf 108860778528776) (lf 3288637449) (lf 3288637449)) (lf 123709622493385) (lf 3391803) (lf 9150593986731289870426))) (node (node (node (lf 11074084997) (lf 16845537300) (lf 11074084997) (lf 11074084997)) (node (lf 12953526455) (lf 122055857782806) (lf 12953526455) (lf 12953526455)) (lf 13134604257418382426180) (lf 136349911810076)) (node (node (lf 117108525670547) (lf 1130507971080994852) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907571875973) (lf 972881979022901310) (lf 125907571875973) (lf 125907571875973)) (lf 2056419) (lf 126457259802696)) (node (node (lf 12819095707) (lf 16443228222) (lf 12819095707) (lf 12819095707)) (lf 1513254010252492816) (lf 1148555359906676926) (lf 116561118134336)) (node (node (lf 97318390292621) (lf 7305604284502109274124) (lf 97318390292621) (lf 97318390292621)) (lf 12765570287955625000986) (lf 3211601) (lf 137997836353544))) (node (node (node (lf 1206980094371930116) (lf 1103500666028621846) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 8523341879) (lf 11140382752) (lf 8523341879) (lf 8523341879)) (lf 131407143526567) (lf 139648446742556)) (node (node (lf 12416376969) (lf 1130514568285077542) (lf 12416376969) (lf 12416376969)) (node (lf 126457663250626) (lf 999910174259544138) (lf 126457663250626) (lf 126457663250626)) (lf 991351) (lf 126458467762266)) (node (node (lf 11476967587) (lf 1130534361910591562) (lf 11476967587) (lf 11476967587)) (lf 102762974726248130400632900) (lf 3195149) (lf 9372062987713613070400)) (node (node (lf 7449485359) (lf 855785093665898508) (lf 7449485359) (lf 7449485359)) (lf 15101305051) (lf 3490145) (lf 1130522262853320712))) (node (node (node (lf 1695919) (lf 1130512368456482842) (lf 1695919) (lf 1695919)) (node (lf 175926223028256) (lf 96768029491236) (lf 175926223028256) (lf 175926223028256)) (lf 892973) (lf 7822239236948668891180)) (node (node (lf 120407060603027) (lf 1130525563669954602) (lf 120407060603027) (lf 120407060603027)) (lf 119310502109321) (lf 206716307161204) (lf 9150449851752004452406)) (node (node (lf 125355399856260) (lf 630578716770140168) (lf 125355399856260) (lf 125355399856260)) (lf 5973270551) (lf 3162395) (lf 125358956118106)) (node (node (lf 16040583343) (lf 738671705165398036) (lf 16040583343) (lf 16040583343)) (lf 140202833862863) (lf 3408249) (lf 1130494775330652172)))) (node (node (node (node (lf 1089541) (lf 1130494775867523092) (lf 1089541) (lf 1089541)) (node (lf 101717107957911) (lf 91269531746326) (lf 101717107957911) (lf 101717107957911)) (lf 15101313240) (lf 94568469331996)) (node (node (lf 10403094675) (lf 16844980256) (lf 10403094675) (lf 10403094675)) (node (lf 14161600707) (lf 12752191550) (lf 14161600707) (lf 14161600707)) (lf 974965) (lf 126456051843126)) (node (node (lf 1302559) (lf 16845832272) (lf 1302559) (lf 1302559)) (lf 7449731147) (lf 1810621) (lf 9371954895824997842998)) (node (node (lf 385067) (lf 6051198665889813790732) (lf 385067) (lf 385067)) (lf 14564368585) (lf 3408193) (lf 9371981940512506298464))) (node (node (node (lf 13221601413) (lf 1130493676490096662) (lf 13221601413) (lf 13221601413)) (node (lf 4228276267) (lf 855768595756744730) (lf 4228276267) (lf 4228276267)) (lf 130307497435301) (lf 100066027552796)) (node (node (lf 117108525670533) (lf 134701180911652) (lf 117108525670533) (lf 117108525670533)) (node (lf 1026930679425286276) (lf 118760007204926) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1859763) (lf 1785946)) (node (node (lf 14966841503) (lf 1130514570432561222) (lf 14966841503) (lf 14966841503)) (lf 1728595) (lf 3219847) (lf 126456722931776)) (node (node (lf 103915728511141) (lf 747674506507845644) (lf 103915728511141) (lf 103915728511141)) (lf 9224371956933029675210) (lf 3375445) (lf 1103475376321282056))) (node (node (node (lf 95118293049477) (lf 16845553686) (lf 95118293049477) (lf 95118293049477)) (node (lf 140200686117023) (lf 972881979022753824) (lf 140200686117023) (lf 140200686117023)) (lf 1108016365720846534) (lf 9150593952646429409308)) (node (node (lf 14563844233) (lf 1130525563401519142) (lf 14563844233) (lf 14563844233)) (node (lf 40136939708425) (lf 122060286967896) (lf 40136939708425) (lf 40136939708425)) (lf 8523800631) (lf 136354475212896)) (node (node (lf 12013854883) (lf 2007120) (lf 12013854883) (lf 12013854883)) (lf 121510330785989) (lf 3162383) (lf 139651399532616)) (node (node (lf 4228243495) (lf 111060070252556) (lf 4228243495) (lf 4228243495)) (lf 15101304989) (lf 3457381) (lf 16845438984))) (node (node (node (lf 2214731789) (lf 16442933274) (lf 2214731789) (lf 2214731789)) (node (lf 106115691389105) (lf 7305703377987562766374) (lf 106115691389105) (lf 106115691389105)) (lf 15906676909) (lf 8043645201829859950636)) (node (node (lf 119857371906203) (lf 1130507971886301232) (lf 119857371906203) (lf 119857371906203)) (lf 118760746287240) (lf 136905708437720) (lf 119858981978166)) (node (node (lf 3691372583) (lf 81372987424776) (lf 3691372583) (lf 3691372583)) (lf 12618104419557378146326) (lf 3211553) (lf 125359358771296)) (node (node (lf 11879702701) (lf 882786895388737556) (lf 11879702701) (lf 11879702701)) (lf 1144037465621479630) (lf 3506553) (lf 1130507969470382092))))) (node (node (node (node (node (lf 548869) (lf 137998105182220) (lf 548869) (lf 548869)) (node (lf 864788446912544912) (lf 972878684514615316) (lf 864788446912544912) (lf 864788446912544912)) (lf 1843297) (lf 3391869)) (node (node (lf 3288604689) (lf 137999849668640) (lf 3288604689) (lf 3288604689)) (node (lf 106115624272048) (lf 11140726822) (lf 106115624272048) (lf 106115624272048)) (lf 16040911055) (lf 123156845821996)) (node (node (lf 18143888236557) (lf 1130525564072607792) (lf 18143888236557) (lf 18143888236557)) (lf 13826089154) (lf 2056411) (lf 139650191573046)) (node (node (lf 100067236438178) (lf 7305658325498614562824) (lf 100067236438178) (lf 100067236438178)) (lf 6510288969) (lf 3260711) (lf 8265123246295321624660))) (node (node (node (lf 1409392645) (lf 1103489670777962516) (lf 1409392645) (lf 1409392645)) (node (lf 105015642841239) (lf 7969849206241004863510) (lf 105015642841239) (lf 105015642841239)) (lf 843875) (lf 100066027552796)) (node (node (lf 14161207443) (lf 2007072) (lf 14161207443) (lf 14161207443)) (node (lf 11953868501719538221060) (lf 1507408) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2007267) (lf 125357211287616)) (node (node (lf 2080595991) (lf 1130511271360757822) (lf 2080595991) (lf 2080595991)) (lf 14966972619) (lf 1720444884563640382) (lf 9372062982216054931510)) (node (node (lf 1417261) (lf 7969660049559096819724) (lf 1417261) (lf 1417261)) (lf 16711885001) (lf 3342661) (lf 1103463281693196296))) (node (node (node (lf 1188989885118226436) (lf 134702523662358) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12953559197) (lf 10335027226) (lf 12953559197) (lf 12953559197)) (lf 1099008066820014244) (lf 9150485866255372320796)) (node (node (lf 12282159251) (lf 16845668388) (lf 12282159251) (lf 12282159251)) (node (lf 5302198343) (lf 909835981749305414) (lf 5302198343) (lf 5302198343)) (lf 958549) (lf 2080894)) (node (node (lf 10625756967207516225552) (lf 16845946950) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 14295916739) (lf 3383707) (lf 9150539929242110165056)) (node (node (lf 8707709976289488486540) (lf 76971182915596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1810525) (lf 3359063) (lf 1103486371437723656))) (node (node (node (lf 94568470126724) (lf 1103473178505953306) (lf 94568470126724) (lf 94568470126724)) (node (lf 1144019871287656606) (lf 14496235552) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7315480619) (lf 123156845821996)) (node (node (lf 118759605059732) (lf 138001058709546) (lf 118759605059732) (lf 118759605059732)) (lf 44535120437257) (lf 16712130791) (lf 7379562420672666271798)) (node (node (lf 1351717) (lf 16846094424) (lf 1351717) (lf 1351717)) (lf 9003002018649834406084) (lf 3326223) (lf 9371954905720602493000)) (node (node (lf 12819243183) (lf 6125012668180596998164) (lf 12819243183) (lf 12819243183)) (lf 69825498701915) (lf 3457387) (lf 1130485979237498892)))) (node (node (node (node (lf 1204357) (lf 1103512759985618956) (lf 1204357) (lf 1204357)) (node (lf 12282388627) (lf 9932767252) (lf 12282388627) (lf 12282388627)) (lf 53332555800609) (lf 3506557)) (node (node (lf 11879456909) (lf 16845832224) (lf 11879456909) (lf 11879456909)) (node (lf 5033730115) (lf 12349423658) (lf 5033730115) (lf 5033730115)) (lf 1144045712428351662) (lf 8265123224305089069100)) (node (node (lf 103914386186381) (lf 138001461477438) (lf 103914386186381) (lf 103914386186381)) (lf 1695823) (lf 2056413) (lf 9371900852629469298742)) (node (node (lf 3288653861) (lf 12349145096) (lf 3288653861) (lf 3288653861)) (lf 66526963769429) (lf 3391789) (lf 9371972926716181774420))) (node (node (node (lf 4630683653) (lf 1103500665894404116) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 111060741341206) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 15504007363) (lf 123155772080156)) (node (node (lf 10182981046450943836164) (lf 1130500274499485732) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 125908377182403) (lf 7969885257028256448574) (lf 125908377182403) (lf 125908377182403)) (lf 2023651) (lf 116561655005256)) (node (node (lf 6375596055) (lf 1103500668712976446) (lf 6375596055) (lf 6375596055)) (lf 16040845519) (lf 1148555360443678942) (lf 8486403099391829803072)) (node (node (lf 26941055082509) (lf 828747003226963980) (lf 26941055082509) (lf 26941055082509)) (lf 51133398278219) (lf 3408201) (lf 1103466580228128776))) (node (node (node (lf 109960827576452) (lf 1130514567211335702) (lf 109960827576452) (lf 109960827576452)) (node (lf 4362592311) (lf 108861986488346) (lf 4362592311) (lf 4362592311)) (lf 13208400242012121219110) (lf 125354795368476)) (node (node (lf 10134659209) (lf 138001058676774) (lf 10134659209) (lf 10134659209)) (node (lf 1035941177416278210) (lf 118760544075846) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 2023543) (lf 136353669906516)) (node (node (lf 2885984291) (lf 1130525565817438282) (lf 2885984291) (lf 2885984291)) (lf 981901281160872082) (lf 3260681) (lf 9371954901322555981888)) (node (node (lf 3288719403) (lf 91268860657676) (lf 3288719403) (lf 3288719403)) (lf 6510321749) (lf 3440987) (lf 134699301863432))) (node (node (node (lf 1695889) (lf 134702523695130) (lf 1695889) (lf 1695889)) (node (lf 1581121) (lf 91270471270436) (lf 1581121) (lf 1581121)) (lf 1630363545496207402) (lf 139649520484396)) (node (node (lf 6107144219) (lf 138000118448170) (lf 6107144219) (lf 6107144219)) (lf 119310502125765) (lf 16577781943) (lf 8265006136212335362102)) (node (node (lf 125905692565637) (lf 16846274670) (lf 125905692565637) (lf 125905692565637)) (lf 9003002018649834291348) (lf 3227927) (lf 126458065109076)) (node (node (lf 16040452267) (lf 7305604288900155785236) (lf 16040452267) (lf 16040452267)) (lf 123710025195727) (lf 3391859) (lf 137998104789004)))) (node (node (node (node (lf 1597587) (lf 137998641659924) (lf 1597587) (lf 1597587)) (node (lf 34638307581975) (lf 7010456384819777716246) (lf 34638307581975) (lf 34638307581975)) (lf 123710025212121) (lf 3441023)) (node (node (lf 1812111379) (lf 138001997414432) (lf 1812111379) (lf 1812111379)) (node (lf 14161584323) (lf 108863462883376) (lf 14161584323) (lf 14161584323)) (lf 15973843120) (lf 109963377180726)) (node (node (lf 990895282651873428) (lf 134703731900490) (lf 990895282651873428) (lf 990895282651873428)) (lf 7449747535) (lf 2007229) (lf 8412724203990356328502)) (node (node (lf 162730942431240) (lf 9127460872) (lf 162730942431240) (lf 162730942431240)) (lf 136904298930389) (lf 3473723) (lf 9371954915616207143002))) (node (node (node (lf 13221568645) (lf 1130488178931875862) (lf 13221568645) (lf 13221568645)) (node (lf 16711622839) (lf 738675003700281370) (lf 16711622839) (lf 16711622839)) (lf 13134604257418382426148) (lf 139648446742556)) (node (node (lf 10537312389) (lf 1103489671851704356) (lf 10537312389) (lf 10537312389)) (node (lf 125908377182341) (lf 999903577189777470) (lf 125908377182341) (lf 125908377182341)) (lf 2056403) (lf 136352864600136)) (node (node (lf 14966579355) (lf 16845881406) (lf 14966579355) (lf 14966579355)) (lf 1513262256791076880) (lf 3162371) (lf 119859653066816)) (node (node (lf 130304007577771) (lf 693631313797922828) (lf 130304007577771) (lf 130304007577771)) (lf 122610379350227) (lf 3244369) (lf 1130493675550572552))) (node (node (node (lf 1206988890464952324) (lf 1130522263792844822) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 8523341871) (lf 104465953177632) (lf 8523341871) (lf 8523341871)) (lf 135805726941383) (lf 8265096193911231774748)) (node (node (lf 14563860617) (lf 137999850012710) (lf 14563860617) (lf 14563860617)) (node (lf 1646665) (lf 118760812511306) (lf 1646665) (lf 1646665)) (lf 8121147447) (lf 139652607492186)) (node (node (lf 12013838499) (lf 134704670638160) (lf 12013838499) (lf 12013838499)) (lf 102762974726248130400632852) (lf 3244301) (lf 116561655005256)) (node (node (lf 3154468903) (lf 972878683977744396) (lf 3154468903) (lf 3154468903)) (lf 14832853205) (lf 3514795) (lf 1103503963624030216))) (node (node (node (lf 113261375897744) (lf 137999044706330) (lf 113261375897744) (lf 113261375897744)) (node (lf 175926222913568) (lf 12349374500) (lf 175926222913568) (lf 175926222913568)) (lf 7315693613) (lf 8043600165833586163756)) (node (node (lf 120407194820755) (lf 16443064362) (lf 120407194820755) (lf 120407194820755)) (lf 118760746303684) (lf 1693419988264583256) (lf 109963377180726)) (node (node (lf 1026915284114751620) (lf 76974940848136) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 6375923735) (lf 3195163) (lf 126458467762266)) (node (node (lf 1450033) (lf 747678904554356756) (lf 1450033) (lf 1450033)) (lf 140202833862815) (lf 3424633) (lf 1130496974353940492)))) (node (node (node (node (lf 872488965) (lf 1130496974890811412) (lf 872488965) (lf 872488965)) (node (lf 105015777091751) (lf 93468555034646) (lf 105015777091751) (lf 105015777091751)) (lf 15101296856) (lf 8043555121041219354652)) (node (node (lf 12013707411) (lf 134704670638112) (lf 12013707411) (lf 12013707411)) (node (lf 15235342531) (lf 13154844740) (lf 15235342531) (lf 15235342531)) (lf 974947) (lf 136351656640566)) (node (node (lf 2214846491) (lf 134704671424600) (lf 2214846491) (lf 2214846491)) (lf 6375989319) (lf 1126034063100707004) (lf 8486529194683838267446)) (node (node (lf 95669055742114) (lf 6124985642184786214924) (lf 95669055742114) (lf 95669055742114)) (lf 16711885013) (lf 3440961) (lf 9372063005305799114848))) (node (node (node (lf 11074183301) (lf 1103473178237517846) (lf 11074183301) (lf 11074183301)) (node (lf 4228210715) (lf 882790193923620890) (lf 4228210715) (lf 4228210715)) (lf 1099008066820260036) (lf 9371765730346996776988)) (node (node (lf 954848892909928580) (lf 1103500666968145956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8412670170696942895236) (lf 122058542137406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1728691) (lf 1835104)) (node (node (lf 999903581552459926) (lf 134703462613062) (lf 999903581552459926) (lf 999903581552459926)) (lf 696403) (lf 3227907) (lf 136352327729216)) (node (node (lf 97318390243469) (lf 101164465258508) (lf 97318390243469) (lf 97318390243469)) (lf 9224371956933029675162) (lf 3391829) (lf 1130496974085505032))) (node (node (node (lf 774704907479523460) (lf 1130534358420930582) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 140200551833775) (lf 999903577189629984) (lf 140200551833775) (lf 140200551833775)) (lf 1108016365720846502) (lf 9372062967922403770396)) (node (node (lf 14564139157) (lf 16845684774) (lf 14564139157) (lf 14564139157)) (node (lf 48933703852103) (lf 130856380121176) (lf 48933703852103) (lf 48933703852103)) (lf 974951) (lf 139653010145376)) (node (node (lf 15235080355) (lf 2056272) (lf 15235080355) (lf 15235080355)) (lf 117112149942421) (lf 3211535) (lf 8265096218100487585864)) (node (node (lf 7449468967) (lf 9395896332) (lf 7449468967) (lf 7449468967)) (lf 14832803997) (lf 3506533) (lf 1103512759717183496))) (node (node (node (lf 5435957261) (lf 16845586458) (lf 5435957261) (lf 5435957261)) (node (lf 106115557171377) (lf 7969786164642314584102) (lf 106115557171377) (lf 106115557171377)) (lf 1957999) (lf 9371810775139363586092)) (node (node (lf 119857237680274) (lf 1130512369932877872) (lf 119857237680274) (lf 119857237680274)) (lf 1663051) (lf 136905708437688) (lf 123157516910646)) (node (node (lf 6912663591) (lf 82472499068936) (lf 6912663591) (lf 6912663591)) (lf 1777753) (lf 3244321) (lf 136354475212896)) (node (node (lf 12953460911) (lf 891794094777696276) (lf 12953460911) (lf 12953460911)) (lf 1008928926708908190) (lf 3539321) (lf 1103489670241091596))))) (node (node (node (node (node (lf 286739) (lf 1103500665357533196) (lf 286739) (lf 286739)) (node (lf 1466419) (lf 12349243412) (lf 1466419) (lf 1466419)) (lf 53332690018385) (lf 3416479)) (node (node (lf 5436088337) (lf 138000118136864) (lf 5436088337) (lf 5436088337)) (node (lf 106115490054320) (lf 122056931524646) (lf 106115490054320) (lf 106115490054320)) (lf 16040911023) (lf 125355869110316)) (node (node (lf 15944730714125) (lf 16845766704) (lf 15944730714125) (lf 15944730714125)) (lf 14631420107) (lf 893021) (lf 8412670160794827784246)) (node (node (lf 126455515504802) (lf 7969741112153366380552) (lf 126455515504802) (lf 126455515504802)) (lf 8120967257) (lf 3309863) (lf 8412724220483030745172))) (node (node (node (lf 2483134469) (lf 1130512368053829652) (lf 2483134469) (lf 2483134469)) (node (lf 100617327796375) (lf 8191210135125922136086) (lf 100617327796375) (lf 100617327796375)) (lf 15504023779) (lf 109961632350236)) (node (node (lf 14161240211) (lf 2056224) (lf 14161240211) (lf 14161240211)) (node (lf 11953940559313576148996) (lf 14497022040) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2007251) (lf 126456722931776)) (node (node (lf 4228112411) (lf 1130512370872401982) (lf 4228112411) (lf 4228112411)) (lf 16040714443) (lf 1720444884563509310) (lf 109964048269376)) (node (node (lf 26941055131685) (lf 81373255860236) (lf 26941055131685) (lf 26941055131685)) (lf 1117015867454554312) (lf 3227975) (lf 1130484879457419272))) (node (node (node (lf 9731907717) (lf 138001058545686) (lf 9731907717) (lf 9731907717)) (node (lf 12684992669) (lf 855785094605422618) (lf 12684992669) (lf 12684992669)) (lf 1892455) (lf 116558702215196)) (node (node (lf 12282224791) (lf 1130496976098770982) (lf 12282224791) (lf 12282224791)) (node (lf 6912811079) (lf 8191264204709729747014) (lf 6912811079) (lf 6912811079)) (lf 2040053) (lf 123159530176596)) (node (node (lf 10625756967207516209168) (lf 1130534361642156102) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 14295916691) (lf 3178761) (lf 9371900858127027437632)) (node (node (lf 8707709974640019669132) (lf 972854491231813644) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510321755) (lf 3408215) (lf 1130507969201946632))) (node (node (node (lf 1216014783430770704) (lf 1130494776270176282) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1144019871287591070) (lf 14898937888) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 7449698347) (lf 125355869110316)) (node (node (lf 118759605059720) (lf 1130507971483648042) (lf 118759605059720) (lf 118759605059720)) (lf 48933166948361) (lf 16712130743) (lf 105565330604086)) (node (node (lf 6778298403) (lf 16443490398) (lf 6778298403) (lf 6778298403)) (lf 9003002018649834406036) (lf 3227925) (lf 9372062992111659581512)) (node (node (lf 16040468655) (lf 828747003763834900) (lf 16040468655) (lf 16040468655)) (lf 8523620447) (lf 3285391) (lf 1103466580496564236)))) (node (node (node (node (lf 1335429) (lf 1103464382010146836) (lf 1335429) (lf 1335429)) (node (lf 100067571941522) (lf 118757188632596) (lf 100067571941522) (lf 100067571941522)) (lf 53332287299617) (lf 3359103)) (node (node (lf 11879456905) (lf 134702925594656) (lf 11879456905) (lf 11879456905)) (node (lf 5033746499) (lf 108863060230186) (lf 5033746499) (lf 5033746499)) (lf 16040960177) (lf 9371927868729675431980)) (node (node (lf 121506572181645) (lf 134703329247300) (lf 121506572181645) (lf 121506572181645)) (lf 5436465227) (lf 2056381) (lf 8265123229802647207990)) (node (node (lf 2617548809) (lf 104462731952136) (lf 2617548809) (lf 2617548809)) (lf 66526426865737) (lf 3309873) (lf 9371981933915436531796))) (node (node (node (lf 9463472261) (lf 1130525562193559572) (lf 9463472261) (lf 9463472261)) (node (lf 9076626847213796245654) (lf 10066984982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15504007331) (lf 125354795368476)) (node (node (lf 10537312403) (lf 134702523777060) (lf 10537312403) (lf 10537312403)) (node (lf 125908377215173) (lf 8191246185913173721150) (lf 125908377215173) (lf 125908377215173)) (lf 2023635) (lf 119860189937736)) (node (node (lf 6375858207) (lf 1130522266477199422) (lf 6375858207) (lf 6375858207)) (lf 1513262256791076936) (lf 1148555360443678910) (lf 9150485886046581620800)) (node (node (lf 11068532859376786292772) (lf 7010456379322219577356) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 52232909905995) (lf 3195211) (lf 1130488177992351752))) (node (node (node (lf 1155085) (lf 134700241387542) (lf 1155085) (lf 1155085)) (node (lf 8523358271) (lf 118757591285786) (lf 8523358271) (lf 8523358271)) (lf 13208400238163494748198) (lf 126454307012636)) (node (node (lf 12416376981) (lf 1130507971215212582) (lf 12416376981) (lf 12416376981)) (node (lf 126457260597442) (lf 122059079008326) (lf 126457260597442) (lf 126457260597442)) (lf 8523817079) (lf 139652204838996)) (node (node (lf 2886000675) (lf 16443326538) (lf 2886000675) (lf 2886000675)) (lf 1744981) (lf 3326217) (lf 9371972915721065496640)) (node (node (lf 3288719399) (lf 93467883945996) (lf 3288719399) (lf 3288719399)) (lf 6510321693) (lf 3277151) (lf 137997836746760))) (node (node (node (lf 1433759) (lf 138001058578458) (lf 1433759) (lf 1433759)) (node (lf 35738356162593) (lf 93469494558756) (lf 35738356162593) (lf 35738356162593)) (lf 1941613) (lf 7379517379178834346028)) (node (node (lf 10404368998033204142098) (lf 1103500667370799146) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 110514274869385) (lf 2039929) (lf 8412580088802280210486)) (node (node (lf 94569074278532) (lf 5460866824533992112136) (lf 94569074278532) (lf 94569074278532)) (lf 6376071239) (lf 3277079) (lf 139652204838996)) (node (node (lf 12819226791) (lf 693635711844433940) (lf 12819226791) (lf 12819226791)) (lf 140202833862875) (lf 3252619) (lf 1103472078054785036)))) (node (node (node (node (lf 1597603) (lf 1103472078591655956) (lf 1597603) (lf 1597603)) (node (lf 105015777091763) (lf 84672461881366) (lf 105015777091763) (lf 105015777091763)) (lf 123709958095064) (lf 3539327)) (node (node (lf 1812127763) (lf 138002265882656) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 118759067680816) (lf 15235326147) (lf 15235326147)) (lf 1949872) (lf 1490998)) (node (node (lf 990895282651873420) (lf 138002266783818) (lf 990895282651873420) (lf 990895282651873420)) (lf 5302214727) (lf 1941725) (lf 8486511180285328752694)) (node (node (lf 3154485291) (lf 118756383326216) (lf 3154485291) (lf 3154485291)) (lf 15101272277) (lf 3350935) (lf 9150621008329054142554))) (node (node (node (lf 10000375941) (lf 137998775877654) (lf 10000375941) (lf 10000375941)) (node (lf 16711688377) (lf 747682203089240090) (lf 16711688377) (lf 16711688377)) (lf 13134604257418382180388) (lf 7084369465202851627036)) (node (node (lf 14295474325) (lf 1103492970386636836) (lf 14295474325) (lf 14295474325)) (node (lf 1026937276696404162) (lf 12751339582) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2056371) (lf 139651399532616)) (node (node (lf 12819095703) (lf 1130534361105285182) (lf 12819095703) (lf 12819095703)) (lf 12396644407632502259728) (lf 3187075) (lf 123158187999296)) (node (node (lf 95119232770189) (lf 7969687071156861091852) (lf 95119232770189) (lf 95119232770189)) (lf 122610245066907) (lf 3260753) (lf 1103473177297993736))) (node (node (node (lf 1206988891270283277) (lf 1130525562327777302) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 140200686117047) (lf 1507360) (lf 140200686117047) (lf 140200686117047)) (lf 135805726941351) (lf 9150539909450900865052)) (node (node (lf 14564139159) (lf 1103500667102363686) (lf 14564139159) (lf 14564139159)) (node (lf 44535120453701) (lf 14496235600) (lf 44535120453701) (lf 44535120453701)) (lf 8523800679) (lf 125359358771296)) (node (node (lf 15235063971) (lf 134705073340496) (lf 15235063971) (lf 15235063971)) (lf 102762974726248130400518164) (lf 3260685) (lf 119860189937736)) (node (node (lf 4228243499) (lf 12349177868) (lf 4228243499) (lf 4228243499)) (lf 14832853149) (lf 3391845) (lf 1130525561388253192))) (node (node (node (lf 1187857) (lf 1103500666297057306) (lf 1187857) (lf 1187857)) (node (lf 106115691421881) (lf 11006509092) (lf 106115691421881) (lf 106115691421881)) (lf 1941733) (lf 9150404810258172526636)) (node (node (lf 86871888846994) (lf 16845717546) (lf 86871888846994) (lf 86871888846994)) (lf 110514207752328) (lf 206716307144792) (lf 9371846809433940754486)) (node (node (lf 125355869642884) (lf 5682263782215928414216) (lf 125355869642884) (lf 125355869642884)) (lf 12618104422856315781190) (lf 3244315) (lf 136354072559706)) (node (node (lf 4362477613) (lf 101165002129428) (lf 4362477613) (lf 4362477613)) (lf 140202699612367) (lf 3449251) (lf 134702523580428)))) (node (node (node (node (lf 1409359877) (lf 1130500273425743892) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091735) (lf 96767089967126) (lf 105015777091735) (lf 105015777091735)) (lf 1859683) (lf 8264916049926136627228)) (node (node (lf 14161191059) (lf 138003205521440) (lf 14161191059) (lf 14161191059)) (node (lf 15235375299) (lf 13289062470) (lf 15235375299) (lf 15235375299)) (lf 13651122103079349665842) (lf 139650191573046)) (node (node (lf 2214846487) (lf 134705074077790) (lf 2214846487) (lf 2214846487)) (lf 7449731143) (lf 69826975096895) (lf 9371972910223507357750)) (node (node (lf 11678351531) (lf 828743704692031500) (lf 11678351531) (lf 11678351531)) (lf 136904298930377) (lf 3522881) (lf 137997837049864))) (node (node (node (lf 13221666949) (lf 1130494776001740822) (lf 13221666949) (lf 13221666949)) (node (lf 172627486720042) (lf 891797393312579610) (lf 172627486720042) (lf 172627486720042)) (lf 1099008066820260004) (lf 105563585773596)) (node (node (lf 1237015) (lf 1103503965503078436) (lf 1237015) (lf 1237015)) (node (lf 1026937276495052932) (lf 108864805060676) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9224480056518695862450) (lf 1867876)) (node (node (lf 53330676293661) (lf 138001997496390) (lf 53330676293661) (lf 53330676293661)) (lf 6107603027) (lf 3285391) (lf 139650862661696)) (node (node (lf 130304007577765) (lf 855760899175350284) (lf 130304007577765) (lf 130304007577765)) (lf 9224371956933029609626) (lf 3424597) (lf 1130500272620437512))) (node (node (node (lf 85771571798148) (lf 134700509429786) (lf 85771571798148) (lf 85771571798148)) (node (lf 140200551833759) (lf 13288128544) (lf 140200551833759) (lf 140200551833759)) (lf 1071983720075411622) (lf 100067101294636)) (node (node (lf 14564139145) (lf 1130534359494672422) (lf 14564139145) (lf 14564139145)) (lf 44535120453641) (lf 7986798647) (lf 126459138850916)) (node (node (lf 12013887651) (lf 138004682096720) (lf 12013887651) (lf 12013887651)) (lf 121510599237829) (lf 3244303) (lf 9150539933640156676168)) (node (node (lf 7449600047) (lf 118756651761676) (lf 7449600047) (lf 7449600047)) (lf 1008927827197329564) (lf 3424615) (lf 1103463281961631756))) (node (node (node (lf 2214731785) (lf 134701180551200) (lf 2214731785) (lf 2214731785)) (node (lf 869299194305118384) (lf 12349390886) (lf 869299194305118384) (lf 869299194305118384)) (lf 8523735143) (lf 109962706092076)) (node (node (lf 119857371898002) (lf 1130514568956166192) (lf 119857371898002) (lf 119857371898002)) (lf 6107553867) (lf 1121531563521802424) (lf 125356540198966)) (node (node (lf 10847144912193109418018) (lf 693629111553441800) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 6510288981) (lf 3277089) (lf 136354877866086)) (node (node (lf 12953460909) (lf 81369229426708) (lf 12953460909) (lf 12953460909)) (lf 1144037465621479582) (lf 3187075) (lf 1103492968776024076))))) (node (node (node (node (node (lf 548883) (lf 1103503963892465676) (lf 548883) (lf 548883)) (node (lf 450611) (lf 108861583835156) (lf 450611) (lf 450611)) (lf 53332690018337) (lf 3441021)) (node (node (lf 5436219409) (lf 138000520839200) (lf 5436219409) (lf 5436219409)) (node (lf 1597507) (lf 96768432144426) (lf 1597507) (lf 1597507)) (lf 17114718415) (lf 136350985551916)) (node (node (lf 18143888187405) (lf 1130534360165761072) (lf 18143888187405) (lf 18143888187405)) (lf 14631395522) (lf 208914994790492) (lf 8486457137089800208438)) (node (node (lf 126456052375714) (lf 91268592222216) (lf 126456052375714) (lf 126456052375714)) (lf 8120901705) (lf 3408169) (lf 9150593983432754987092))) (node (node (node (lf 4630618117) (lf 1130514567077117972) (lf 4630618117) (lf 4630618117)) (node (lf 105015642742935) (lf 104463671476246) (lf 105015642742935) (lf 105015642742935)) (lf 15369789635) (lf 1277980)) (node (node (lf 7748434236364146507923) (lf 1130494776941264932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 117111478853827) (lf 14899675230) (lf 117111478853827) (lf 117111478853827)) (lf 2007219) (lf 139650862661696)) (node (node (lf 6375596059) (lf 1130514569895690302) (lf 6375596059) (lf 6375596059)) (lf 14966972615) (lf 140204310388959) (lf 7822320312737077985344)) (node (node (lf 26941055131661) (lf 6051225687487578062860) (lf 26941055131661) (lf 26941055131661)) (lf 1794139) (lf 3260743) (lf 1103464381204840456))) (node (node (node (lf 13490004101) (lf 1130507970141470742) (lf 13490004101) (lf 13490004101)) (node (lf 105565801250972) (lf 972878684917268506) (lf 105565801250972) (lf 105565801250972)) (lf 61029808136231) (lf 119857237147676)) (node (node (lf 100615985488019) (lf 1130500274633703462) (lf 100615985488019) (lf 100615985488019)) (node (lf 12027736546106405347394) (lf 111063962566726) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 2007269) (lf 125358553464916)) (node (node (lf 1335331) (lf 138002265931850) (lf 1335331) (lf 1335331)) (lf 14698569923) (lf 3211529) (lf 9371927879724791709760)) (node (node (lf 8707709976289488437388) (lf 9395503116) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6241869909) (lf 3490135) (lf 1103490769484300296))) (node (node (node (lf 1302673) (lf 1130496975293464602) (lf 1302673) (lf 1302673)) (node (lf 9371810785588483047582) (lf 7305658340891777351716) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 6644391979) (lf 126455380754476)) (node (node (lf 118759605043336) (lf 1130512369530224682) (lf 118759605043336) (lf 118759605043336)) (lf 48933703852041) (lf 17114783975) (lf 7822284278442500816950)) (node (node (lf 6778363941) (lf 16846143582) (lf 6778363941) (lf 6778363941)) (lf 9002984002601856041108) (lf 3162391) (lf 119860995244116)) (node (node (lf 11745452199) (lf 7010456383720266088468) (lf 11745452199) (lf 11745452199)) (lf 8523604059) (lf 3482023) (lf 1130488178260787212)))) (node (node (node (node (lf 1597573) (lf 1130485979774369812) (lf 1597573) (lf 1597573)) (node (lf 1499191) (lf 122055723565076) (lf 1499191) (lf 1499191)) (lf 12986944728738600517712) (lf 3383707)) (node (node (lf 1204243) (lf 138001460477984) (lf 1204243) (lf 1204243)) (node (lf 13356277955) (lf 118758665027626) (lf 13356277955) (lf 13356277955)) (lf 1949932) (lf 8412724198492798189612)) (node (node (lf 846763051944411276) (lf 134703463465030) (lf 846763051944411276) (lf 846763051944411276)) (lf 5436465223) (lf 2007277) (lf 9150566945342316298294)) (node (node (lf 3288653833) (lf 107761266884616) (lf 3288653833) (lf 3288653833)) (lf 66526963769417) (lf 3359035) (lf 9372062998708729348180))) (node (node (node (lf 10000343173) (lf 16442884116) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 118757322850326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1876069) (lf 126454307012636)) (node (node (lf 14295408787) (lf 138001058660388) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853765) (lf 108864402407486) (lf 117111478853765) (lf 117111478853765)) (lf 2023603) (lf 123158724870216)) (node (node (lf 10671579287) (lf 1130525565012131902) (lf 10671579287) (lf 10671579287)) (lf 12396644407632502259728) (lf 1148555360443547838) (lf 9371846814931498893376)) (node (node (lf 97318390292645) (lf 7231817308207136849932) (lf 97318390292645) (lf 97318390292645)) (lf 52232909840411) (lf 3178833) (lf 134699301470216))) (node (node (node (lf 9887652997286160605188) (lf 137998776270870) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 69823350956087) (lf 11006148640) (lf 69823350956087) (lf 69823350956087)) (lf 131407143526599) (lf 136349911810076)) (node (node (lf 14563860629) (lf 1130512369261789222) (lf 14563860629) (lf 14563860629)) (node (lf 126457663258823) (lf 130855172161606) (lf 126457663258823) (lf 126457663258823)) (lf 8121147495) (lf 123159932829786)) (node (node (lf 11208532131) (lf 16845979722) (lf 11208532131) (lf 11208532131)) (lf 48933972254741) (lf 3178765) (lf 9371981922920320254016)) (node (node (lf 4228259887) (lf 96766418878476) (lf 4228259887) (lf 4228259887)) (lf 6241820701) (lf 3440993) (lf 1103500665089097736))) (node (node (node (lf 1695903) (lf 1130507970409906202) (lf 1695903) (lf 1695903)) (node (lf 175926223028272) (lf 7969786163542802956324) (lf 175926223028272) (lf 175926223028272)) (lf 893029) (lf 100067101294636)) (node (node (lf 87421711769747) (lf 1130522265135022122) (lf 87421711769747) (lf 87421711769747)) (lf 119310502125705) (lf 1693419988264583256) (lf 8486367065097252634678)) (node (node (lf 125355869642914) (lf 5682227753418909384712) (lf 125355869642914) (lf 125355869642914)) (lf 6376071191) (lf 3326231) (lf 123159932829786)) (node (node (lf 16040452263) (lf 7969687075554907602964) (lf 16040452263) (lf 16040452263)) (lf 123710025195679) (lf 3375481) (lf 1103473177566429196)))) (node (node (node (node (lf 106663500726404) (lf 1103473178103300116) (lf 106663500726404) (lf 106663500726404)) (node (lf 101717107957927) (lf 855766396733489174) (lf 101717107957927) (lf 101717107957927)) (lf 15101313244) (lf 94568469331996)) (node (node (lf 10134659219) (lf 16442327072) (lf 10134659219) (lf 10134659219)) (node (lf 13624729795) (lf 972881985465417790) (lf 13624729795) (lf 13624729795)) (lf 1933488) (lf 116560447045686)) (node (node (lf 990895282651824268) (lf 16443179088) (lf 990895282651824268) (lf 990895282651824268)) (lf 6375989323) (lf 1941693) (lf 9150593966940080570422)) (node (node (lf 368683) (lf 122054918258696) (lf 368683) (lf 368683)) (lf 136903762026697) (lf 3375425) (lf 9150621011627589025888))) (node (node (node (lf 11074117765) (lf 1103472078725873686) (lf 11074117765) (lf 11074117765)) (node (lf 136352328261814) (lf 101165404782618) (lf 136352328261814) (lf 136352328261814)) (lf 125909316706469) (lf 7379517370382741323804)) (node (node (lf 14295408773) (lf 1130514568150859812) (lf 14295408773) (lf 14295408773)) (node (lf 954873085387358340) (lf 8191327250706466537534) (lf 954873085387358340) (lf 954873085387358340)) (lf 1859795) (lf 1736788)) (node (node (lf 14966579351) (lf 16443277380) (lf 14966579351) (lf 14966579351)) (lf 1513262256791027728) (lf 3195139) (lf 125357211287616)) (node (node (lf 103915460059277) (lf 738667307118886924) (lf 103915460059277) (lf 103915460059277)) (lf 122610245001371) (lf 3342673) (lf 1130494775062216712))) (node (node (node (lf 95118293082253) (lf 16442900502) (lf 95118293082253) (lf 95118293082253)) (node (lf 140200686117039) (lf 104458973855776) (lf 140200686117039) (lf 140200686117039)) (lf 131407143297191) (lf 8265123215508996046876)) (node (node (lf 12416360585) (lf 1103503965637296166) (lf 12416360585) (lf 12416360585)) (node (lf 48933166964805) (lf 14898937936) (lf 48933166964805) (lf 48933166964805)) (lf 1040503) (lf 126458870415456)) (node (node (lf 11476983971) (lf 138003608223824) (lf 11476983971) (lf 11476983971)) (lf 119311307530437) (lf 3326221) (lf 136352864600136)) (node (node (lf 7449468971) (lf 108861046964236) (lf 7449468971) (lf 7449468971)) (lf 15101305045) (lf 3424613) (lf 16442785800))) (node (node (node (lf 1140957193) (lf 1130525562596212762) (lf 1140957193) (lf 1140957193)) (node (lf 106115691421873) (lf 122056797306916) (lf 106115691421873) (lf 106115691421873)) (lf 1941677) (lf 105564659515436)) (node (node (lf 981871590655615122) (lf 1130534359763107882) (lf 981871590655615122) (lf 981871590655615122)) (lf 118760746303624) (lf 136905775325369) (lf 116560447045686)) (node (node (lf 1368103) (lf 666607513789169672) (lf 1368103) (lf 1368103)) (lf 12618104422856315781142) (lf 3178785) (lf 139652607492186)) (node (node (lf 11215908654132681342992) (lf 855765297221861396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 140202699612319) (lf 3473785) (lf 138001058463756)))) (node (node (node (node (lf 2483101701) (lf 134702523645972) (lf 2483101701) (lf 2483101701)) (node (lf 101717107859607) (lf 12349259798) (lf 101717107859607) (lf 101717107859607)) (lf 6913040483) (lf 8486276978811053899804)) (node (node (lf 10403111059) (lf 134705073340448) (lf 10403111059) (lf 10403111059)) (node (lf 1613893) (lf 972888582535184458) (lf 1613893) (lf 1613893)) (lf 2023669) (lf 109964048269376)) (node (node (lf 4228128799) (lf 138003608961118) (lf 4228128799) (lf 4228128799)) (lf 7449862223) (lf 69826438225983) (lf 9150620988537844842550)) (node (node (lf 11544125602) (lf 7010429357724455305228) (lf 11544125602) (lf 11544125602)) (lf 15101272265) (lf 3547567) (lf 1103458883646619656))) (node (node (node (lf 13221798021) (lf 1130496975025029142) (lf 13221798021) (lf 13221798021)) (node (lf 172627486720026) (lf 84667764310042) (lf 172627486720026) (lf 172627486720026)) (lf 1099004218327990436) (lf 9150449837458353291292)) (node (node (lf 1252030385236402194) (lf 1130525563267301412) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1026937276696404100) (lf 13153992772) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 991349) (lf 1884262)) (node (node (lf 10625612834976808796176) (lf 1130525565549002822) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 745555) (lf 3318163) (lf 8265096213702441074752)) (node (node (lf 103915728511117) (lf 882782497342226444) (lf 103915728511117) (lf 103915728511117)) (lf 9224362949183415074970) (lf 3473749) (lf 134702523547656))) (node (node (node (lf 94567664820356) (lf 137999044313114) (lf 94567664820356) (lf 94567664820356)) (node (lf 864796144030826654) (lf 13556596768) (lf 864796144030826654) (lf 864796144030826654)) (lf 1108012517094375590) (lf 109962706092076)) (node (node (lf 101165137297544) (lf 1130500274902138922) (lf 101165137297544) (lf 101165137297544)) (lf 48933166964745) (lf 974903) (lf 136354743648356)) (node (node (lf 15235113123) (lf 1103503968992739416) (lf 15235113123) (lf 15235113123)) (lf 119311307415701) (lf 3260687) (lf 9371900862525073948744)) (node (node (lf 11879702699) (lf 122055186694156) (lf 11879702699) (lf 11879702699)) (lf 1826911) (lf 3457383) (lf 1130484879725854732))) (node (node (node (lf 3288473609) (lf 137999715434528) (lf 3288473609) (lf 3288473609)) (node (lf 106115624304824) (lf 104464745218086) (lf 106115624304824) (lf 106115624304824)) (lf 7449927759) (lf 116559775957036)) (node (node (lf 1286173) (lf 138000521101360) (lf 1286173) (lf 1286173)) (lf 6107521091) (lf 136905573990584) (lf 126456051843126)) (node (node (lf 127005875298467) (lf 9127067656) (lf 127005875298467) (lf 127005875298467)) (lf 5973385289) (lf 3326241) (lf 139653412798566)) (node (node (lf 11879686289) (lf 972858889278324756) (lf 11879686289) (lf 11879686289)) (lf 1144037465621381278) (lf 3219847) (lf 1130514566540247052))))))
set_option maxRecDepth 524288 in
private def p19735 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3034036818d181e302c5a28131096a12a40bb822f026604640378c11174e17943888133114a304c4b347118a0614041268710982715f42b681190a0602fc04783e101f603fc0a04c0d831a303c6068c119186067c47a4c0f80fa2292606cc0b02660464037806d174e17942b6857d114a301e08c8503017e04fc0478c06981704c460582131265302e0988b451816063c5b44c0b968a016c3f1801b026621546048131108e076441a807d023201b403285590bfa15dc2a780670a062c6407d80ff027e013c13581a304052c665a288350132203c083805080b72d140998855181204c442381d9106a01f408c80650ab217f42bb8ba3031a20e458c805a9813140c18b831b10962bfc4244c0781fe03ea5b4c8f90426210258cc0ff168a046441c883516d22c6243fc11900ce01b42868509038a21fc5b48202974f074c0a685010abe160c032817d088a11fc2458b3d12d12d6e28081e3174d2d66004806516b214da455c8ab16b6237a602c21d176d300e0f2848a833f05440cf45a18bda1682600c151038516a62ca85a897ff06c40ce4b7f96fe01925fec15102d92bae032833515d615625fdc1e5091d2e662818b99017e023c07d4bf982322d3c5c447f781fe040c02d87f6833f06bc0cf4bf781fe04fa5b5c14f16d52fd603b804f17e7010c5f8cb930aa52fbe04a80be87630f1419f83e107612fb62808beb8262078c1324bb5897e2ed25f4c50d0a16140c0f0820300ce022c07c8be784c6026408b427383ea09ca5dec50d0a16140c005803b006e2ef25f2c24d04dd2f8e0ef81a097c312c4250850908792f7e5a284b50952037c59f822a97bb18442c8c6050b212f6e03e811d027e02fc5ecc5610af52f5e28585030a022f5620d83f897a716dc2ca855697a30a3c1644bcf811606ec101405b811606ec02d459b8be6166a5e6c15703ce06825e5c40307f12f260dd805e978f2d1442c4bc583c2060a5e1c4f11783141c2f886050c0516262f38588977f002c0168bbd822e03ea5ddc50d01ae09fa5dcc1e116692c66286850b00da019c58c8202976f140413c8260976b13342784bb38a0603f407c850d0a160044005809902da2c660dd81168b9318142e4458f9632163a2f9c5f50be52ec64378b45108d2ebe118827e975b2d1443645bb8c0a16ea5d5c1a111c92ea626b83e50a492e9e0988268968b04bc5a24ba38a062e8a5d2c503003600743fc88211747026408480fa9743081c128823e8c1b183c3068b2287fb0ff43d64b9186360c5c5c84b3f81322d22408c067167d1f7e5d088110fbe04043f34811820e040c4084ba19026217c08287ea973f1404134823104c92e7644a811d10952e265c48833023620d25cdc119110a046c08e8867168a20fa5ccc0bf012a02444084b978a0623a457f88e6972b15ec5c9c5ed0a910c762818319063a2e464688aff119d2e3e0438064971b183c2c74b8b810601fc3d84b89823a048c42f4b878bfe1542573c49d0a0e2b9c2f445438a8614925c2c4bf0a862c8a02dc03700b52e0e1938b749703046c081806500a22dfe2ac85fd0a9d2df6065811296f715740324b798bda16925bbc50306092dd6281850108012dce00881a091f7140c18c831d11fa2bfc47d4b7195fe24fa2c6c56b017d14fe29f80648a7b14f403245618bda15aa29fc56b0bda157229ec53d0abd07de032856103ee14fc2c64b6f88fa199a5b6c5fd0acd2d060328b410a892dae0f6821b03052da6135813e96cf140413c821b04c114f629e856d017d2d9609180be96c708c41424b618bfe15ca5afc095075e03b25aec50d0a12070c0e381e916b705440d04b598bfe156a29cc0ed0ae614e42ad80648a6b14d45abc57702812d2e04a8b4a96ab1404132807304d60c2c5a9c13f16a301945a08576969f140c07c4b4d80ce080a5a5c5590ab614d429c85770ae605041f080ec969304c41314b478ace17f42a245e18c0a17822c2c58500ca14fc2b04b458a062d0a0bac1e9033905be0b7800d02e92d0e04f80fc968317f42ac4b3f806a016a59ec50306360c5c4a2c94515fe254259dc5011673019c0348268966f07b459ac14f03052cce1ef8416966313342918ae195c213ba597c509091d2cb614782cc9657003c594c01502d9150e30685430c03180428342638a0603f2130c26300da0982593c06f04c9056e240852c82b305640ad84bc964b13141cb84f8964713342924b0f961e163a2a0c5f30a82166c1374b218a6a16bc1984b1f89b60b141ba4b1d82aa005a58dc4d90a492c662a1859704e12c5e1d18b0c962b04f41384b13816a044a2dec5f50b792c4628084e10a592c3e30785ee961b131427c4b0b86ea16e62dc85c38c1e170a584c20103f601ca583c2430a352c160f3819a8b9f103c2f985f50b9d2c0e263843b0a2a0d8a580c00b00260ada57fc321052e0c2257ec06700d60fea57dc2db1321169e2d38af98bca15b22ebc5070bae17d4303415582a6055425e4af786420b2257ac48f092e0794579c32b00e52bc604e834a95df0c3419944ff898a13fa576c08d00952bae2fe85ae87fb1f241d787d487f30ff403783f895d3141c13786030c0a1662573c60f0c012b9625f84f108662b8e2f885d58c0a1752570c5ef15bf183c30644f3897e134c279434386860d1400b4add840e092c11e44ef897e13ba174c2c505d1) (ReplayFast.packedGroup 6 0x25164a2896696430c341468b1985ba0b1a575c065164215624a2c503128a0ebc4a748b791d22f340f588b692d7117c2454945864a0c1245bc1a111a205440c688b69287206449e404d981e013249ac8e704762492026c04d165d248e2af85e50b9a239444288f111ee147c1f4840911d5241e42a83af1095241642d8319109523ee2f6853a9073140c4a2404d90720134037806d11b320644a148c3972e0ebc478483990722cba458c37311e1206e4428101103522be03780670a060c1402e87ff075e2022455c373109522a6033805c914f083c0c1483980de140c41c8315061e0c144a3483980de1404036848b088a01345e681190a0620e447a895b03aa0b74032855d0bda169418282c7051a253a2b1c5030b6616dc2f685950b4a158c1638065050e0a340ea830911d121fe433887303aa21a62048aea907324cc09a8139105b21641b989668a931524450481d972616ca40cc501163120465bb89388ff3142424b47f78ab201923f8cb3d039e2392026c04d11b5016e18b8946809b016c026818f031a21ec48287479186067c388c23b11e9016e02d81351265076e38881db03ba2332388c8dd03b224d2374cb711295016e02d88588bd701b40a3814d034220fa2c1c1fd02e9152609c888e80b7016c452431f8c0a17ac24e41b588060cd20cac24b0e2105e628185010dd209443a3405b80b60c7c46d8139032a06d42a4857d0bca157c03e811900de063c0bc890300ca0c5c5bb88fc8a93046403e813f028614040ca820f04c214340da8285027201340c7886912060404203881d01b624020dac195041e04e45db891f036a063445741b5809a21b403e811900de067c3fb88e31696074c032831716ee245202dc1b500b60652161c1fd050106d602d804d063e01b443288cd012a0b0c5ed87f101fe040440c8811036a08ec462405b863e016c46d41b597fe06d44638191114d0b0e0268865063e01f408c806d020604fc2be823b0bca23142aa819d0346006c027405b809a01f408c806f00da1434285821310de21fc04a858301fe044c08a805b027e00d4140857b0afa2ffc2f685e511ca14ec2a4855f03a601943fc804300120b4c1618287059224923fcc067003e2f24458458384261fe218fc50104d60c7c10782610b06084c02d87f99072013405e813b0a0614043fc83f9080620b23fcc0670032006c02e87f8905b0134437807d0232010c2a485ed0af620b40a0487f80da051c0a68baa905b019c0808103104211fc3fc405b8a02083c130821300fa046407f882d028215ec2f6854900b620e649482d300de0b74171892517a2248a416c04d0a02083c13080bd0276140c5e5405b8a1a142c02681150a02083c130821310de02f409d83df00fa010c00f818f00b62da22c1c26b0a020c7c10782610496233223fc03500b90c7e0ca88da863b01bc0368503096a12c42548501063a25ac46e88d9091604e411788cd0e220bf44688aff08bd0656026887b0232063c03e8bef0ada17942af8583063e06340ca431f863e11fa2c6c445091511fe0c68c10863f04645f7856d0bca160c2af807d00de01b4280814d03a601940be844509162e9c23f823b027224d20cac11900de01b428088ab029a074c032817d11f61114245890680b701b45ff8bcf117e22a409c823b1161013602d806f00da140c280882d063e20b45e68839178e04c408c804d11ca221403e887f00ca15740ca85ed0002163243fcbcd00de01b428081dd11ee122c22b837311cd06565e38bcd110a01f409888e5105a20e408c806700da140c2ac855d0bfa17b42a785770ad602fc603808f04d609b407d88df01fe080c0ca81a3009d01366078839178e04c408c804d00022e942a8c0bf03aa14fa026cc0f105a20e45e38131023201b4281804d01f6004404780bf0ada17942af806503aa075c0c2887f12690136020804d181604c40268b3d01fe20b408c8065032a065c2a84b3d83aa072c47c404d81fe20b45e38131023201bc0368501009a303c0ca806503aa075c49a848b10ff115c409c3731249065641c8bc70232140c28085590aba157c2fe85ed0bca15dc2b580bf01220654609814107ca1b4a0cac7eb1746204a026c0ff179a046402680770aa2068c0ca81a900ca15642fe857710fe053c5de816c8aa301dc4168bc702620464037804f17ea154416985ff0ab601941b981d503ae249449a8457059d20b65e68839178e04cc098811900ce01b4281892f114223c403e81d5167a01942ac855d0bfa17b42a785770ad6301c05f826b04da023c0008091120603ec416820301fe2e8c0d1804f10112cf6099850312d2252c57f893f061e255a4b4c06f00da140418a8319127e25a458cc457091520e641c813312cd20e641c805b80b6236a4b5c50317210c7e18b831f06362cf42458457060a24e241cc839041e01bc036850303060054184894e90732f3441c846511e920e61078bc700da06241b9896b08ae250a0bbc4090669016e0998131168a04642818177106a211c42a807d03b23024606805b00ca1f8c2ac801b0bfa153c0c68839033e20fc58c80fb01fe065c0274c0d968a05dc0c7884082ef01046068177181701f45c5888682ef30346058b45026212d42548177045e04cc08c806f00da063c0c688f91206221c4558ba70bca15b42be8c130e22301a606c1311266)) (q (ReplayFast.packedGroup 6 0x21cc42f887708120cca3a3c3af123d04ae11d893280ff156c2ff857311ca23a443388e711e20ebc1b6805b97fe23ba026c07f1072013428081ed04d2086c132850d050a204c03f8839009a14040f68269041e099413587471796140c02680fd011e2d3c07f8b4500b621fc5ed812b114121fe41a812110a920b6195896a80b7303c03f8839009a14040f6826904362f34416805b009a01fc280826900822f7a02dc05b0332219a432c87706e621c2416c07f1072013428081ed04d2086c132850d10260a14281804d01fa023c0088b4f01fe01fc28081ed04d2089c3a3806b06162d54032882d1069216e5f68b5b04f208b241cc839173e01fa41cc07f00b6013425a84a90a02078c132826904f22eb4116482d8aba17b42b588a7017d1ba6136813e875b1ba442d43a9875a0ea4573407f80fe1fe23f8cb3d0fe2237a3a3c50d0a16140c3a3407f80fe2cba374c465107d16b647b8447118901fe02d804d0a1a142c28181e50dd2079402d804d0a1a142c28185ad107216b4416807f00b6013440c8bc7161221c40ff8be880ff16b403f805b009a12d42548b0902f208bc5a2887a905b0b0418782dd12d62e5c02d8195179a303c0268bc7161207fc5f4887710fe217a2d6c82d00b60cac0ca83290616303c0f2804d0a0616b443881d5168a03f40328849011e15742f6856b017e219410988ce905b0cac4098b45105921a60ec88c49027016c43d407f83ca016c026850d0a16140c03f86e990de2d3c07e80990dd2016c5d8832b06520536409892e80ff303c0f2805b009a14342858503029a01fc41cc8730e8f2d3c07e80990dd32364039407f981e053402d804d0a1a142c281807f0dd220644388b4f01fa2f1c04c88d88dd3140c607814d12d62bfc03f883903aa016c0268ba5032a1ba403285590bfa16bc4a78c0f15de259c20488a480ff303c0a6883903aa016c1878b97032a01fa0a6c05b06560654194830b10720754032855d0bda15ac0a6874710cb016c026850310e22d1407e88490022023c05f82ff841e2f120a6c83903aa016c1958195061601942ad85ff0a6e0ca4192886500b601342818871119e24e407e814d05fe023c04c8009003a209241cc1e500b60134286850b0a0620e45e68867169e03f404c8869178e2366045811690d3016c4338b45107e0cac19488f106e616b241cc1e5009a20e460a88f4907321a40f2805b06560ca441c85ad032a0764432486980ee02045de48658616016c3a3c07f10e61d1c5a28373109d16b602d804d0a0621c42d688e69073016c026850310ca23142d6cb7301f90656094812d10aa2d1443b407f85ba2baa02dc05b00fa01fc443819500b601f460e419580b6020403b807f11fe24a411d8bbc82f306540bc405b80b61fe2129c065051a16b202dc05b03c2094c185881110d22044185831516ee251a408c30b061e0c4c186883910322042434c943165d094e129895a8e8f0cac4ab45ad981a156a129c05b03c2013412981251811094e129805b009a14040f082650b5a2c22129c253165e16b446c805a84a716b41298b9712cd094e59782dd00b62f344a28747111e0f7c12988688e8f016c0f085ad0a02122c2228bcd05ba158c11d88848ac7158c0bb45ad80b61d1c5b385ad165e0ca448848ab97b2050a2d6cb2f0e8e016c5b3832b123e1d1c02d804d0a0207841348227049230245e68b210b5a066403245ad864a1d1c02d804d0a02078413482271156156c2ff85ad128a24d25bac1fd00bd2c861b9883e8e8f1d1c5974b1991e20c9c4734935851a0c023a3c05b179a0cac19488b70e8e24d245bc125024e24ba129c50b0812105c12947478e8e016c5e688e30476242a3a3c3250656016c5e6874700ca23d40ea89328e8f22dc02d81e10e8e11140c4821f11420dcc41a48b780b62f344a2850b082e22dc0328253081224bc0ea88f084a7140c28087930332094c47248b780b60b740f085590aba17f42f685af0ad61d1c2228189041e087c0bb8bef10a91d1e2ae85ed0b4a2c8458c88b7124d016e026874706162dd4597896b1706016a5bac30b061e2dd4374474798361d1c0f1804d0a022c241324c1d809a14040f1826504f2222a60dcb2f009a14043a381e304ca09e448c874706562d2c19481e3009a14041328279183624425a5c1271695306e3a381e3009a1404132827911960cac3a381e3009a14041328279123e1d1c0f1804d0a02099460d81d303fa067447a4c1b85ba01942ac85fd0b5e05dc452405b8616140c4b58aff00b6255a60cc5af0669305e2ff85ac8e8f1d1c49946e98a060c4418686e891b7077c60a47478e8e236a60ac19d182707fc0394747831a1d1a608c96b165d30362ff85ad0601302e204876e97ff12d42548bff019203541144bff824a01c4008808f012e0684076823b103522de146823b116d2e7e597850103e20134132850d173e0a124a2c9450a0614040268bff08013026074850102362e24447822704d1301e281830897ff25145e5c32b165d2f1e0f08072977b200c5b888ea92d712c4254850112d52eae171832e903307bc40c4ba5896212a428081e509162e0c22f48d983c223624b5c1e512d52e5e0268b74918f231c49c893d861a24f2463c315061e251a0e7c1cf03b2231a5c8c32b08012dc60ef8bfe96d3006c0294945928a2cba5a5c11b1141) (ReplayFast.packedGroup 6 0x2f3402d8b45041e1c3406b8195173a23a4425882703aa024405f856d0bca157c5a28b9d0b5a251c4088064832b1424247870d00b61604000808d01ba142c20d823101ae012c169820f01d2140c280871105e60fe40ca81db0a06140402d8b450e1a000406e83f9179a075441f88ef06de23c20edc5030a02142c20d8b4509661c441fc879303c212841b284b10a120fa45e7843d0a7e01bc245844503b60af414385a50bda15742d980650b5e227444c88a1080a0cb22d7c5030a020fe4042894306e6255a2d2c5a50ad60b1c05f8091104914fe28180fd0a3f004c15e43e9968a143428581170fb2076c29f8b9883b7140c280850b08360fe4429885506da2122095c04d0f81000602d8001124e01343e2850d0a16140c0958b7103be068400880fb022e035c485412b809a1f142c0808d00960b4c44780e91762047409589290ae60c3403285590bfa16bc485830d009a1f1406e892d000b1034197400180b62d1425a84a9045e1c34286850b0a0600045b881df0009000602d8b45096a12a4117800103b6143428f827f07d11606017858087d32d141f489148b0314342858503177d0fa61d6867307d1147e38680dd01ae12a428f8839011a160228fc50d0a16045c5a7813302322d14286850b0a0614043ec811701f6023c40188d1112a2544425882712961ffc109851f020e18ea401c3ad063201942ae85ed0ad602fc339c213118a119446e400183ca016c5a284b5095208bc386850d0a16140c0008b71000b068400880fb022e2eec06b858c8003016c5a284b5095208bc286812b0002001413f858d90b20fa410988ca87d30fa437240058e1a128425480dd000a13e627c8236800b1c3406e80d7168a09ac00288d1173a22542d6884b128e209c4a482130122103445580be800b1c3404680050b0300b45ba40058a161c3406b808d03ca00145a2850d0a0614240e2811701f6002c047804b05a6065c28185010b1a1a3412886728003016c5a284b5095208bc386808d03ca04ac286803115da0b4c2c0827f04062f3c0d189150fb205e417e8845025201944078559000217f419985af0662200a2c0c70d095203742c08839961a08da2c6c2fd0fb21434285811717f21634407c0650ab215742fe85ed0b5e15ac19880bf0426234a2c6c50d0a16045c5fc884f0fc620d4407808500460cca2c0c03115da12842588509176601bc4b582ed03fa10ec0b74005968a23a44628885173620fc4758213061a0214032855d0bda15ac2c080bf0a02023c002826302fa01bc2c6405b80b621ea40cc2ef08b1204e0a781708fe7030c0534319861a0c644ae47eb80ce01ac200405b80b624ca3ecc7cd113201ec3f547cd810a01e44014793862a24f2386c04d0fb1016e386805a8e230ca440c470d979a1c4228ec03100950fa6280824d0e05016e02d87f887530c345c7413b861a01940438085110d016e02d887a80ff00b4454405b9266253c02d850100da0134286850b0a0612d425483a9045e04ec5b8819d03fa05e41f4811500fe14743db879311951476109885880ff05e4075807e827712d425483a9045e016c09d851d04761c323c9c0dd17a91c36033804d0a16140c28087bb005a0fe40258639873e106a28ec50d0a16045411d8885118a1fcc41f8103042618e209dc13b0753016c03684b5095204dc28e819f16e206740fe83a901a208a40bc83e9875e259a1d4c04d0f6e1e843ea87b107d21ecc0ec83170751147602d81370a3a0b043e6823b0a16105c281850111d6221446188f108121c3412887928f9b031402d46f98a16105c28188eb110a230c60588f08a3b147402d463581ae044a28ec06f182104ee09d805a875300945c0405b80b62cba03fc5010c76093431a405b80b6077c0d0804d11b60cac194807f10ee21c43d6851d06e620ca03fc05b11b60ca419581df0342013403f87c5125e249428e884680ff01fc02d81df033a068c0d08b71033e20b446383a90a3a1be441c884a8df320b425484b5045e2dc40ef81a1028e06740d1819f0df202543e683af03fa05e23e6c957127e22fc404828d004a01ec029800911f6154a37cc5030a02241c3bb82510df1147600884b50952034411480c8875301343db87cd0f661e840ec802500f60cce5bf805280b7016c597807f866621bc03f8194866722dc03fcb831059016e597805b009a079403f87ad011a0ccc419882d10c908e628e8239075101fe02d807f10d20ca44094869905a08ec492892f108f0dcc423483992720dcc4a5407f83ca01343dd808d00fe0cce194807280ff20fc41688b111cd016e59781e50256013402d87ad10e6217c046833280b7016c03f881383ca013411d87c50b9b0234039407f80b604ac03f823b0ae516b64a38085112915ce4948085111d0fa602687b1010a1f3202dc8e9102623dc18c804d0f760234433812b0a1a142c442805b07d2019403c87f3005a156e5be805c87d3140c280840111ee0c6447883af1245016e44288e911ee0c64095805b00ca0214475405b91ee0c6402687bb0aba17b42d2805b16320a342d688eb058e0b6c06988ee80b7157c2f285cd0ab617fc2b988850632239428f83af07d2101c02d481391d6079402687bb011a04ac4428333810a01fc039412b825607540e988cc825721a4472407f86520cac18580650ab217f42d7807f0256))) (q (q (ReplayFast.packedGroup 6 0x1742233c5d30b8d110e2e985c08883179c2f1443f8bce177a21ec5e70bb10ee630783b8887716542db43fd8b2a168a1f4c5e50af90ebe2ff83ae8783182c28343bf8c06141a1dec6090a0d0eee3038506877317a424e40098a7600221d7c53700110eb62998008875307a40d0436b812a2d921b4c3db1625056e280815a86cf131c21e43658a0214c21b1c5010a590cb6280852a863b1404297431989920d9217ec50307750bee28183bc8583140c1df42878a060ee213ec4c7087509a6263844284c7131c21f4253898e110211cc4c906d5076e2648366839f13241b141cd89920da20ccc4c509f5065626284fc82fb140c1e0402585f600920bcc4e3161905d614b8af6827700c4576404d809a1f42088c04d0f91043e02687b680cb01343e2405b8482070202ac1110a32043a012c001096a12a40128b4510b500960008501004a09842c18001004a2edc0958055005a0004280826116762dd202ac001004a2edc43680250a1a142c000811500aa2edc0f1850104d204e4130850311c6105c0fe805b032e186a02dc05b1142040c404405b8a0614040cb868d07ca1a2a02ac00103c614041348139176e1d1a012c00103c612d42548501004a08b409a82650b060154012805b095212d4116808d005a1434285855a80b7000425484b5004a08b409a805b170620b4597405b8a1a142c08a8055095212d4012822d00b6217c43b8873082e102432480cb0fbd016e0008b4b00aa023425484b5004a08b409a81e300e60c2c02d8883114222140e983af165e0ca43ec82531125016e5a58001095212d4012822d026a078c02a808d11c61f6406587df03322d5202ac12b004b083c02d800103c6140413c8265027230145c482490a1a142c032819f16e205d45f181150346003401280d717321f7c2b3856b0bfa17b42a7857500aa217c5af854880ab068c09d80550fcd04ee04a80ed115e015603c8054804b01343d687b107fa1ecc3d08095004a040c03c804f01da153c03fc5fd0ae1019603281990002078c280827904ca04e40378867165e25ac16086f880cb00040f1850104f209946028b890e1a016c09c8249027601fc3ec806510be152406b8095062e0ebc3ef853880ff00040f1850104f20994286850b0c6a01fa032c06f1712143428581150f9a035c5cc87df0ace15b42fe85e50aee157c5d3813f063a019209dc50d0a16140c433888511e20ebc06e80d7082a23bc089881b080e195a02dc00103c6140413c8265027201bc6028b89107a20d42f58855062e016c0008c0503c6140413c8265027220cc48388350a1a142c2818b71022a1f8c081864680b7140441f83ad03a6122c4278445010a16140be4001832a245402d8001032a12d42548b450456143413e890b0b1a04ec5e687f08277016c00081950256160425a84a9168a08ac286827d0a16140c284817905fa16345e681cd04c603ec03680670266060c0a781c100be045c06c81cf0276222a0e6c581168a12c425480110132060c0c380e300d207bc40c804a832b016c074804d032a07345d887c501ba24b4143805b01d22ec4447800111f2249c08e8bcd0fe2076c5a741cd80b601340e687c901ba25245a2884b06de2f5c4a541cd800206545e687f10a1a0a0402d81cd01ae03740e7823900da04cc196813b113a0dbc450413b82520c64041826d02750cb618b89688277140c09d80fb01fe2d4a18cc90106de240a09dc011011e060c107813b017d08e602d80010a1a0a045e687f1039a073c2858b4f022e022418c8239065904ee2b685e50abe04ea196c89d06de2f5c4504319861601cc0f783188473016c5a780ff00022f343f881cf025208e4041826d16a508e6000890106de2f5c48141cf80022f343f8805b168a073c18a89050e2221220e6cb45009a1ef45c587a90f6204a413681cd0f4a024411c81330faa0c5c03285590aba17f42f685770ad6050c05f820f07c205e211cc04d0a0614045a780ff027e15f42f2855f00ca0c2c18b84010fa9073602687bb0f7a1e7428685030a0214245d180990f42070c13181a70cf204cc33d846308ce08e43ea41958002016c074804d032a2ec43e2892711f2037449681cd169e0a1e099836f125d0736496888f119a073408e81db81fe24a404183a9081a14d42ac419580b62d14000804d032a1f2446888fd173a225442580d70426020c1368827029a03742b389490bfa15dc0a1840d128d065602d8001168a12d4254822f0a1a0a040ca80dd094213e209dc13b00ca23fc0418898839f2d1441a8841023e020c13680650ab217f42bb8143027e214c20380ff10aa04cc5a7419582f20bf40e78b45009a140c3db87bd17161ea43d88213025209b403285590aba17f42f685770ad605343d2809917ee03ea0a6c091017d0006000805b032a249c48580e9176201343e28581011a035c410809101ba24b402582d3111e04744948573061a10340ed8bc500222cbc1318711026605320edc20f017e159c2fe8c18832b00040f08bcd00b62d1428684b5095214240ca827f04562fa45dc8bc503120714386800d002211145d1808b0096098c07182d300de046409982ef122a05e417e888b1232244448f80850ac5065602d8001032a2f1400882630e1a003403380dd01ae00545dc8b2f0a1612cc2508365009612c4284871105e610f415e41958002) (ReplayFast.packedGroup 6 0xc0c192848e923f23dc181491989d20c7248ac38b0ef114ee1f2853a852f0a5c1908302922311bc1df41f183e2124a485c06f04cd178e12585e28f9b13443e6490789b2093c29148ff8846133c18f88fe920b0a74148827c82bf057c0a8836691df23bc3094903853e09f2480c12f013e03da47fc5f109e123f621284e308b123ee1d182f291f3127c28d48f7864a124a306c60d09dd1126162844891eb0f9420845e38bc613ca478c16b04a523be2f98bb491d70efc2f88bb491d3038c17880de91cf07ac24848e589c20c72471c8a312ca10244ac48df84a22e845ee852291bb2f0427a48db846e246a2cac0790b29164e287859291b301f40a0437989a20de2401c46f1005234e03d80508b5b008c2d64177810a05da468c01b17e9221601188848a6304e429843b582660ed240cc02d1031233e0388302919b0c9c2e848cb816a0732463c1e103112316008800b02e1230e0a78186917f2d1c02148b7807602ea443c3c7110d223e5508aa908ca2a2a1bcc38106760de2443c3cf0c8d1ece44787b3148121ce16e88868a0f13ac212845885bf0b7c4c9850713290b7e16f8872876b02941da456581121592299c0890a6522c61a082fc915f12f414a842d002d228626688a08c2f185c0b3862c915711dc10142bf87b20afa454c24304fd229e0f08184867b0f1c19e835091270f1c19e889291432b8429045418a8213d244ec16d04a522661d48280912b041c2e3c0790b8d224e2dd8350911f041c08089b4809b013428d488b8256146a443cabd05c62b222fec4d106eb0dd423385fc910b041c03c8050910712dc0e6487f88ea1fc243dc19715b921de1ef841485bf0b7c16e8ad4822304740a14025804a0442439cac905ce2b2a219c42108de10ca230c42506cd117623084ab08b921c64388a3d020a2702438c107020226c2305c4c70c1521be266852090db0934591486986820f4c06d81cc90cf219c4bb896d020625d2433c86712e204144be4867820e04044b745b9867616e458f48658406125a239c47504f910d6239843490bf0cec58f485b848207f4142485585ba265a429c4790a35213e19d83509097260c533819114f1062e0c5818d131121262708b0c908f093c58d826f0c2b128430a48458a360f6c15b484187f60c7241fc3d50a3516e62dc8350907b0b145404839831a264a41ac42508bd164e28985929067003c00a834303b50b2e19482ca8367055c0d98b04905b0a44184482789d20d8a1dac3b501f920960ac818290430edc57f481b8146032240cc089009520462f184f4901f0c9414e830290131204273832c90070a843ffc42108611fde1ec84168aeb15d408947f1884a09f2304c36704fa00fc30447e785520ac400b451f8016147a031c03900c51f8e0bd8a7c832b0e6c0ca47df951627540d38a9082b7139c0ad443582ce10d23ecc4e103311f5627181988a7714ec208444388860d42075c0eb07611f461fd83648f9b0efc2f8838509dd1f264fa89e5020626723e2c9f1020626623ddc4210865164e2d281c4888311042c943bd877a10f421847b18f6229123dbc7bb0f6e27dc08289bc8f771eec51c47c18036010c5f88b688f7b041c08089b286a70d4c1dd47bb93ce041c4d647b78202040c4cf47b3820a27123d8c9d10206294a3d6ca03148e04144e947a983ce055c0c247a5968e02fa3d0c1e10f39180623881970c022e3411e415d82ba057c25e479d829e06123c9c329059d1d1e4ea80231409183630685ee8e232b8c27846f9903a0cc229dc49d078100ae015853a8d1b07b40c1468b807e005a33dc4eb097919e6097809f019119ce045805e8caf0f5c28d463b89ca066231ac09901e9186e1a081ce8c1f11d424b460b88ea146a15fc24508ee146a15ac2b5001e0afa304c291056d181e1e98341063118161a081cc8c0712dc1b3827d007e0a4c15b45ff855a2c0a2fec5f909dd0d4e2de83528beb133427745ed8852109c00b45eb86820a1a2f4c4ad050d179e0fc8c128bcb122403945e38b3609c22efc0b5063117761c085d9978213ba2e9c00b02d9174614782eb0591171e09f856b009d170601c805c8b6f00ec0b845af804601e42d6814d16da153a2d6c107009d169626381708b470f6408b459f825e027c07a459d873e10622cac04f0ad605022c6c07b004e014a2c5c0f501f2029414345858072017a2c1c48d0a350c6e2c1831106362b0a2c1cad1061e2b12227c44f08a612f22c0c517091d0a6e1ed851a85330a6c14c84bc8afb0a5415b4579890e0cb22bbc27b0a3515d601a805e8ae70f141dd41e583ca080a2b8c08b006e2f222b6c1390ac915ae5c385788acf0c9c168456583e22bca2b1c327059d157e14783270591157620681408ab70a3c15b42b9802a0ae22acc4c50a35152628b84968a7f12cc5ab453b869e02aa29ac53504bd14e614782d08a6f0ca414782ca8a6b07c41964533805a0172298c52903e2099a14ac295052612f2297cb4706d514b61898330881f0f0424e840e8a5702045d54177862205da0a6c11d0299142601d816c8a0f0b9c57d435589860d521a9c4c306a513c625f84f089eb12fc27a435189860d4221ac4c1086910c626084308867130421944fd8bea17721dfc605077d13ee302858a801317b400444f98bda1592259c5fd0fed0eb62fe83ac8943167c2ce449d8ba6)) (q (ReplayFast.packedGroup 6 0x21fc39382ab08ea118401f84250a462cfc0b6814f06f62b144b8472796ae0da61b48ae10a451b6e1c0872687c7253c35b4389878e1cc21b4c52306d21e041c286da86d30da41c4852306f602d430343898706148a1b4c36908ea02cc3ba43698166148c59f838906f60da41f184b70bbd0f8e23a83670ba603f4036806f169a2c621c4c3890bb61ca41f18668959b0e5420a47758eea1602291c5230d851dd659184968a471b0405984cd09de17ec2508661159a1a8224cc13300a90f8e3438775049a2b342cc8597077e2b7c24c852307c614925a4c50d00022d2408a48f788ea23dc5ae469d84961a725b3c51b17ce04525aec29d06051426038850896af11d45ab4729897e1ca45b38b6e96af21fc5018460967f2cfc3074b4d80da2d3259fc0b307b611d459f848f1646280c43f4b3f88ea1184059895b16472c8c0f24af388ea0d9a284c06b040502ce3398475098e090c05983d911de045408b8509167e0b0a059c2430ce611d426380b307b6146c5ab847507b61422469c02711a5142626382430a3612c45b9850904a502ce121867308ea131c57980b30a3614245abc1fd16ba0a02284c243022a045c5ab850894af12e40a98a56816702cc23a8b5a95c704c407e40b395e611d457180b302da005421482b704f92b8e1ea8af30ce601542e980fd00ce14740978ae28ba700442e94b75807e09f2579c2430ce611d42638af30a3612c41298b73822a045c5ab8099167e00f40008b718522005a5b7c68311d52da618384270522094a5b3c38b0cfe23aa579c67312b611d423083d506ce09a424b8427160207ec15b848b00de00f4579431b83fa071a18bc317063522660fe889903812d960cb866896bf05b45adc1fd092d2d5e00a80110a0603f45a4806f16ab301c0004b4f88ea2d523c8c3e707ca1e42594c0ad16512d1e11480d5045d19ce5a7867308ea2d1c01b8b5582da10a413e43e387c61b62391c24b0e452d4e1268270969f19cc23a8b4504d12d1e33989b481e30f541a480f1168e2d2e4f282c0968f0f5417e80f1002d1b4636986ba87c70f8c23e86d0968b06ec24b4b3d87061d6452688a0967713ac59084bc8f3709343cd4b31849a2cc2566c24d0f0d1d2659184928ce700e43a486730c1d2156566885515ad2cbe1ca841a964308245904b29846e030c0704b2380d201ac24548ff897e23fa590c20b002d1d263a48b1b8376183a58cc48b09292c4e0f78184949b1b4c3574845951e2ae411d8a4c8f370944378478387ca1e0a3c7c0ef02251d6e15b842706cd1d2601c824508ea131c1b384b1084e21123a1c0ad00a91cfe02a80e1025e030c07e47298f1e2c4c3ad43898e521cb43a183890e911ca639f838d07161ca23c7c7650f1e0e243cd4b13871a0e2c3b1478387ce1e0a582c20d05292c0e12886e695f7026c04e84bc95ef0f6c08b4af381fa0152575c99511a227723cbc17b0f2d23be1ec851a90df23bc4374ae780ae070a571c3a501c12b861bd83d908352b461a383028e4f0e1c393426780d2019c1334ac5895a177a561c3a116192ace1d08178873b138c1ce4ab1874221223e6c4bf0f9925de14f89769293108423789488c1b13343064a6788de299a53cc481091d1eee3dd84f494cf13bc3ddcae30f75296e05a839b0631112e0bd844a94b30e6c42442a185421aa22dec5bd0761295e13e8a53807e05b2523c3a31091172e19183048b7b172c2de833c948b0e8c4b44a418fce09f251ec36704fa280e01f8b29056d27de00880150695211e0fa884693eb0f2c35b49e780d60ffa290c3bf0c2214824f2c3230605274e14f847293a3121c24749c583de060a2eec4d10bb927061ef831c928f11d423045db928e176a4dec29f136b11d413449b3853e21fa337c4710cdd173e2e784ee8cff11c433f4893801a005415b478991261e2233dc4c7084a19ea3c4c4710d011a0e23886828eb71e241c7875e8e7f1d6c39f478783ea09ba3adc38f0e4d0e0e3ad837d070a0e0a3aecad514c6102456c475b8eb60e043ae475b8f0e0e1c3ad475d86fe1d821c1c3830eb926c626684d3099e1c82369c3e507c21b4a46ec4bf11b926b61e286b8933f267c559840d14b5267e203840514ad267652c8ab108122ada4ccc29106051a1e238868693130f6c05a83990471260e23a855892fb12b41ab8b0c92ef0ce40e7497587ce21ba4b8c45f08b60ca4164496f82aa05b24b6c291060d25ae1cd8969846a13fa4a5c24f17511dee0f084908eeb1dd41e2877a91970f8c4a5462b87b6232a314c6290c561b3e1e486ce8c530f141e6862892cf145424745d9897e17624b2cae309dd1dfe26684cf0efd22be27588ae92bb1aec1e68626853b11d414e495b88ea123a2edc5db0ecd255e45584948e2311bc38887fe8bb70f143b444438ffe110c2ed495188ee123a2ebc5d70ffd253e1e386b8929711f426a85209293059c5724947878e0f2c3b74945893e128c22c494387ca148249fc20309291126211847d08911e161c28784927b2fec24b49399806125a49ac3e50a8524ce119863a8cd72dbc335492f89c20cb21cec39d1619227644e83028d0b11bc342429d802a003c14e489d80e201ac44e492d88e21982342c4710d09077e0cd81df11cd227610188f6853b0a74148889c9253249c32283cd0ed1249e1e583cf0c912496237864a9247) (q (ReplayFast.packedGroup 6 0x129c25284dd045a04c406b80a6866f11dc2478013066e2eae19482d0866f07fc04f8477066e037406980d9174e2e6e48e884306e6243a19bc1ff0016027c02584c70992147c179409f8f962e6c3d781fd0b6a083c047809f012e02643d387ab024602fc2b7843b066d16d626282370f7d0cde0428337081a1f3c06d87be813f07f40ff8477174e1e8c3d780850a22105c3e98177081216cc2da856107d20484005814102022eac43587bf013e012c42180e306e60bbc4874bab898a08dc10780c3029a1e9c5bb80dd10a22e8e1c086d8913f131c462889f003e2e8a44fc0810016068c41780430a8e15345c3843b1756227c2d6805d100d2eae1888330974f129c2528af5026e04cc0534ba597a60cc25d1c01d10292e863d487a103892df62628b7c8b2700540078592973f25645cdcb9b05c20b8c4b087d7173b03744904b9b85a6131c2648b99856a24da5cbca7314fa06344c5474594ae05ba385c70b04961d125cacb53092d2e3e16e82d5131d2d4e0468b0f8066012a56ec609056928ce1e7876a93e312fc57449e187b218e24d1c4b7095a2d4a279c4f3161e2b723d9c7b313450e461c8841a8f8b1f144f049b7936e28cc08289f0937301dc3e049a1820a26e2438c87113412e3642480dd0fb12e2e128854292cb040c0a047ff92ca1ffa5c4c5010a3523c623c82b311e12e0e0e28b81811601725bfc3cd077d2df611b89208cc71b540b3866296ef13243624b578102222a2ebc46f0bad2d56288841a89bb13ac117444b89ba112a463cb57118e1242585c057038d0a6e264824505350ae600682b8948707b410d8824947711e41b34a378902256a093c123024e28c22dbc14f0b6d27fe264850307a6146a02fc02d00bd27ce5aa82910001200e401838d12c9278e427833b161526ae4f18a37135527be1ed81cc8227144c288811293c7041c4d549a9820e04044d449bf8e9e0944377468d829e089c34641eb83d606824ddc75b063926be4d78105020226fa4d7c9af020e28ea4d0c9e31341266e4dd899a9347268c4f7810313fd27ae4f4810313f1278e4fd810313d526ee4f1810313e526ae4dd8101135528de0828a36910b041c0828a428dbf059c36f456b806225ba0a2c079020e22142b5814496e7007c021418983120614110815896df090c08a4a13823e284a5b3c01b0085206e09b881a847f081c11f4173807e005c1558172960b00540098b0496c30f5c59743fd87fa155a4cfc03102e205b44cec47904f91576042855c83cf267c4ce415782ae079c0c1400585b6001202dc47700b52d761e883ed05f92d5e0f7818896a7120422c4b49861a0cc20b9c03f02e52cfe0bf816c967b140c59e44d587920efa161c2410585111e2238a9c81270074049810100fa03b426a804291630f4c4584b3d87aa15624e0c249138122fe03e814d003a22fa594c61516a5177e1ed85de827f01f409f8b9500852c6616c8abe95ef0f6c5834ae1855a11ca562c5f114b716ec42748839106094a4d6c2ad0fe105760ae81a0929f115c589431787be0c5a49cc3db14b522be280860a8fff11bc3ff4565827215922d6c0790b59057e23c815e8c370f4c30d488b85c60084021479180622c723a8c3d10ea11e2621582c88f07145c2494781807a0ada2f2c4870bc907c60f181f08eeb0fc42bc475b84b2095c039475187da105a208c13d079a104239fc939091d1cee01c803d00a91cae061822c80bf022402f4729935a1aea339c427055609f21c4c3890e65168e3ad82688b2f11f4395450b897212ac11544d596c2151a22fc0550cf2037a22ac45509790da62f887890cfd0d56275845e860f01340e1419f860e0002012c02506d2091433980b515ed057e214816906cd02ce0af81a0809b12140d04025804a109423a860910fe0da4230816b056e0a3c3018b0102d209140598673098e0d540cf81c30276222c5a4804c86ab0094212847510fe0da4230816b056e0a3c3018b0102d209140598673098e142c1ea83d90eea04ec0268355177222bc11283a501c90d5622f845d09d611ec26a83a505be2cf2026c23709d622bc10b845e804b19cc23a8369048a00940e381c302a21dd2012c369048a19cc23a84c7004a0d5439f85a3009913563a88780809b04ec1b4824508ea01321aac1f306aa02cc1ea83d90f021cec3c8824d04de165c56f84d4804b0d541b4824508ea131c39487a1027605a4580816b16e2009447782b7051e0e9416f87568ea308dc130879b15311ca623a83690ce6091439447238e461d4226ac52509aa1df2026c4c7074a0e0c026435586d209143398475098e0d542d18782833f067c0d081eb0929168e47785a3022a2d9c28180ad15c601bc473c30500011e0e3398369048a0d543c1816908ea131c1d2838311ce070c09d804c91cf067c3ba435587b20d541d2838315491e0e23a8729838a071c39483668beb10a4579435588ea0d542fa83690ce609141aa873f02d205ac05983d908ea0e943ba813b1652005a3bac1c311ce068239fc475038a071c129872983f210a40d045f5884e09f2291c0ad0fe50d56361829f016608dc1ec83d507860da4122867308ea1ca400a8727092e04ec1d283f9070617d42f885bb0e7e02a41aa85228e530da4122867308ea0adc006816b0e4f07140e381f90341148e3c18ad8881f0f94207436986d2) (ReplayFast.packedGroup 6 0x127c253851303fe07e423b822b018200340168185009b01340e240c181ba012c177848f0ada2e6a056c0310151027e03f801f01a6030203fc5110836027c03f404d809a123a04fc077003e017426384c503fa08dc10f821b013e03843e185b7015a13240d880350f72042411d87aa815b144c23b8bcd0389027e06b809f0d9620aa04fc0d7098a07f403b82370436087c0d186cb10a2027c495811d012205340d888190ade23b4169843b047621d44a9808502ee1544056895e81270ca404940a9898e204a049c94f08ae00541684077803e127c25384c503fa11dc0d180770f6a024c46a88c9046e035c068822f102e20ec2d7836f0fde235c2b2848e812703744644077803e01dc04980a9018303543df40a9803e1b2c3e7409380ee034c5aa80d100ff0cdc48d4005861e001203bc077003e127c25384c503fe07f423b81a300fe08dc11780930f4e1e7c2d787a301b61f3c247856d06de1f4a049c4a7093e07f4262807700fe08dc11780d701ba068c04f85110a26045c26284c90836024c20680a90fc22034083865307021962054c82f03fe11dc0d185af06de201c09c8af4813f201442885af1055024e40088290b5e213203fc01f0a22127c25381ff03fa068c11685b50fea210c2d7881f005e0364025891b0c72245c20686fa80ef127c25381fd00fe01dc253849f098a07f423b8237045e123c00f83290bce04c43eb80d7022614ca03fc1b1003e07f403f87d711e6215c4ac894101ae074c08e8085061e010c417407f893e129c03bc22d16f9010e048853c803f01fc03e892103fa131411b801f043a086c107804300ee01745cf8b730a8a2db40c684c9107605341b5881710c6042401a407f924207f42628237003e086c03b818d1101007e451892100fe035442b892100fe036c417807d00ee07f42628921046e083c00f87a5029901fe02181b111e6010c02084c503fa248403b8237012601fc07084c900ba00d4084809f111a08ec42e409f898a07f44908077046e024c03f89310086010407084c900ba00d4084809f047621d204fc11f0086010426281fd12420384264805d006a042407f8237041e027c46c857b0ac206d204fc403066d01fe066821f00fd024e0fe84c5124208dc03b80410a2202a4070821f0b52063446a407f831a205a021c077003e07f45cf80930102010c2a28b6d00fe1fd426282370182083c3ee809f01aa1fa40a687e0813f144404f40c18a22036c04fc5a9100901fe0498081173e01fa049cb9f034626e4400407f83461f0201ac035017501de0fc81fd00fe01f403b887d179e1fa203fcb9f00fe017426481a30126027c06088910ff6234407f8107116e208a060c1af0b26131c264803f057902b618581330bcd027e264887d11661fb446880ff020e205404bc03d0175024e0dd88c080ff07e40fe81a30042027c04b81bb11720b8c0218b930a9a16cc03f8b49116901fe0dd88b900ba10ec0bb88bd06460c141d383b710c2046c2648043012615142a5881500fe0fa401a80bb01fe157407688bb012a033c41b4097834607f40fc809f0042017428885130992025c40087ed05c606bc2c980430a9a10ec0bb8807015a0cac5a487fd06120e9c1db87e5022a046c04988b70fb902b6296880a812f01740d18b9f004202b404b88b8815b0084264804311a2151c07f8107170e22dc2c68828813f008443e8897179e0b8c3f4809797e6163202ec4c7098a07fc0fe800b118a027c06080970132052411b80ad041e0a2c41b886110fa0dac03e8af90a962e7c5b3805d0fd90a2e04f80c1015a002c0ff828b00fa01dc02e87e88517052406080db0a2216a40fe84c5029208dc10780c101b6026404b809f10ea2e7c428852f16e506d642b836b10f1052604f814900fa22220a4c0c1012e027c26388c5115a05242f3830b0082004c00584c50992039448b8955057624345d682e30369052606080971086026443584c7118a22b404f80110a2212940fc86f90272247417e888900fa0eb44868bad051615140a48b6d11920bfc1b543ad898e132428f428b813e030404b84c7118a22b4444807d1086007c0478bad0a8a0eb41b9828b121e2bfc48946f9893e129c11581831115030604f8041098e231404784c503fa1be408c80c101be08dc107878f102a20dc43e801d017e01f43d2caf90a962e7c021478f813e007c37c84a7094a030405381fd098a027c02080df046e083c099811916ee023c28884c91746105c1d282d30f1e010c3d2884c913f253c247478f8df2129c25280c1014e027c09985130a221e3c0ff82d3113d1be65bb809f098e231400881f90df2030c06a8183115a222e0c688c88df3131c462809f16ee179c5d1830b0026002c49d88b9102a007437c830b098e131426482bb11660b8c0da888a9277027c5bb85e717460c2c26284c9003e24ec4aa8b9f008606d62a6843b036a0e924aac09f003e0c2c37cc2d30df2010a49dc5e703fe11dc4268bb112760dcc5d3895497630ca42474bad973e2dca5d1c08100fa225a5bbcb7712c1236e26288da96ef0dec365c5110b53106c19bc4c509920cdc1be83850d950cde2628ba316ed027e0ff800b013e012c0fe81f908ee123c19b848300e6030408c844505a6023c4ac8b7d10ae083c05f856f0b522eb422b8941061e0b1c1b8828912c20bc449b4bad893e))))) (q (q (q (ReplayFast.packedGroup 6 0x15fc203409d85521f9c0528b3a811f2f3416982ed05e20274088820f017a02240a78031011e1e7422280bf02e2038c1548b6b09060c0c3068085023a02440a685a70329069e1928c06832b06545468aaf158e0c342a84195861e1baa05fc4eb01120bc417680310a0e065422c8515096e10ac18c82bc811f0bb4178809d0222083c042811d017a02240188071039207bc0f681e113e6195c306808f017e02445698acb151e2ae418a85508223021408e814f02ae2ee40c18b3700d207240f78657017e2b2c5478ab9061e09b40fb81a3034e16144ee40bf810a04742068371155e2b3c136831316a2044204ec2f105da2b541b88ac8811f053c5b8820b015205c40718437044212f41a4896c8113022406b8aa28113180404c808f0c2a1b2c08e868b041e0bc417680bf0ac215ec04e8acb149610342ae823d01fe275c044847e813b023c08e8085041600c40a7830f0a6a0dc44b1809c8c03053c01886008dd703041b88ad28caf195c549409d813a19ec0b846cb8196035c50f468b829e2ee40c181ef0929195e1b88a948c2b035c52a46018fce05c20cac1950c0118365068371140d18060188812832b141c17687f082530d6c5784097916e025c1294123846613940ca411b8236048c08e81291471046e300811b024a285a300ca131421101e00b818503060d2433d4109864a2c4c4168349021110162038a61080a1d720a3c1470095101e203875c8bd70e0436645dd8656124a2c9c4790b26057c3f345d986da0dbc51045d7895e12e422d45b78a2e251c2dac1b9092d16a628c86388b4b082c3f9458f8982175a11fc24b0b1e08fa2cdc31d093a0f7c2084271849a09c2199c07b06650996211844a817702ec07041f183e20992138c2710b362ed22c9c59304f902ee009800f0175164e2f6816b04d11636580809686670c34199407980f2014a11fc24b047d162e25c81128aff12e41058a408adf11f43a0404f849a1832026c04d009d033605080cc86eb0a34160433f89a20cfc1f083748a7b02bc05b8016847b046c29e4005810a0012078c4d71285004600880f083ab128c0ea4227844e08f202dc1fd00b50c6e23b831a8ad30f4c2f5412f825e2d0a2b2c4771131153626185dc8a8f11dc393444388de110a078c00b01e10c6e120831a8a8b00ec58e453d80f2259229ac187030a083c0e4853c83ab12ac25c84b103a914be49683be86a30ce425b89d306a10a6e23b829a8a5b06143d0842906cd1496100860e8a3f0f945c544a787ea15e2235c4e311fa20d423081ef1669115617c853905ed11061218bae855f02dc15781da883f135c1268be50c2a14921fec4bf11d50ede20f844a875f131c42943ad87ae2b321b5c4c90cad0d4e49685d8866f05ec54043318b160bea116c0a1041908ae2e988b6822708ac11681ed02250c462618352860b134c17fc4bf17850b46103831e8547009c15183fd00a10b1e1c284f4857709345d4429782de05c423b8c00828304740a042958972082c10487e708e50a3607a80fb02660a1a145c2990591097e29a831c847b04d40f6825e8477092c128872e83af11ac220823c835f09040d740f7813203da0eac2990599074e0e98a4f14ee102453a41d383a607540c68a5108122a120eac97f0812265a0e9c8391505071623b8b5a834b2a64545823b149105660ac89cf139206944e641b5855a076c25b8472836309140d7c47713fd06a609c83fe82ff12e4255822882b3056454381a914e105660d581a714d9052e09880548293053c3d0816f14a621fa0a3c069030504560a780ac822705640c2410988a21152076c4eb02fe116a066c1350191030614682c6815b0a54345409f859201ac02540958bca124a03fc2070c0101de4d587c880bb26fc1258720809f1c74125874c809b093412886ec806b09344df402d8f361c8a014c2510dd5007e03d830d174a013a00ac01f002a1ebc00a802901ba1b2c44d40299112005600f805d098a13240ff81fd002a083c11b85b5005200bc065804b0176036442182d301fe236c08e8917010a10342ae857f0876001419a890f061a0a5c489402983fa131400a820f046e207c0d180290fea007c2da8511122e00b442180d30b52236a016c5ad0aae10ec2aa83e9020e008c03c84c5046e132408e85950aba100c46d83a505de0b4c487830f066100a60fe84c5002a083c11b881f003e16d428881ff08ee06c40dd8819005a2384456863902960cdc01488db01a60bbc17888430182245c487890d023a02444848085061e0a240ea8b58802b007c0fe81a300ee027c05685b50f961e9c042811d002a037c3d1821b0b5e02443e1879f03621ee42a8823b06160c443d585e702661f4a00ac1fd003e02b404f87a70f9616d403f807700ba127c253851303fe07e423b80db0456013404a8ba1030a00d400a830b05a102560bf889e809b127c253809f03fa007c05685b500fe036c11587a70f9601dc02e851303fe11dc3e3830f006a2e840bf804d00761692026c07703fa007c05685b508ee144c5d0817f009900d608e8085099206c401a81090f7203fc3d5809506d614f42b081d70af61f6c0a0856d08121f4a056c07f01b201dc056807f01ba027c2898477019a055c5e28843115a207c0e281470122053401488190ad20bbc17883af121e0a2448640cd80ee02b403f80dd013e) (ReplayFast.packedGroup 6 0x1343bc837b09a613c42f78adf016a0c442168183053e1c443c4404d89da08dc2e7839507ae0c443d08305077201340fb864a8773134c27885f10baa17bc25f82070771173e35e86a10f3e134c27885ef15be10b43c4842d016a134c27885ef15be1ffc3cc829f131218ac0e486bb06721b444a585fd0b9e0b5435a41a7834e0e1c35447a188de1af23bcc7790f3f25743cd4779870a1de23cdc46f06090b4626984f10be212fc21087ff053e18ac19c82d08f33134c3ff8729053e07223c8c39f154910c61ca8aa48773108421889770771107625f8910863f16ec19d884f083a0c7a3c7c341169622c2058c0b9016217b23c6c17b0d491e26370894b0da919de1e688dc889b11c433b437990f61982108c33b09a6108c47f82c5089a08441bc477b88e22dfa216c50105350a4e1628292867f1dec3234293870a0cfa076c42d01d9088e09880f882530a4c094401180260042066c2230199159626083ba8a5b09042b241e183c214b2302c8030d6d15461c2860486471544181806f0c6a0c8a376c5db11b90e461c383908c971bb4325468f870a1a3a044c88701121e161e487668ef70f143244771946619321e7c627079e1ada2ebc2ad136904d625d84af104a175a02ec547021a12dc25c84ab014e04dc09a831c806b00d402e449989320fea3afc3f70ad11d364cd89a9134228d23a0c9150f091cf6247847b07691c563c6838b0f311c1e38a838b0e0d198e1c286628e5711d42638b068e4727d435d46fb84961cf237bc6fb07961bda328c651079e1db2390c731079e18f238ec3810d6d1be645780248deb1544303467d88e219f2376c3c90ee113ce58282b6809b09840268a96832f065c2794601898e10dc30046eb848a0eba365cbab0ace0cb2344c7a90d1108a627482310451045e01b803b022d1a362128835051e25c210fc21f01c11a2e09b822e84b7096c2448826883b1074481406980d21702344c18503c2070213ac2750a35024e04982f68caf11d439f46538a121cfa30bc2ad131118560c28b130ef512163c887e705e90be606b82f8830313ac242818108b51846176801f10691836341838b0cfd18161c086528c030d5c25e45ff8972295c1b3441187ca10422d9c4290a7906260f08188868f13a412e83468b4f10444e08b148af70f4428d432391620c8c2a8457581be038c0e68399161d15862ba8b6e8aa30d041e9853586ea026416044dd8402125a24ac06713cd120e30b83cd0cc511fe2648503068212f222ec8ab15e9116652d861088a300dc02a44458a1e125a049c09309b911061ff8133058110e658780e08857117422d83270f11105634283be880f082c39543b587ca0e144504349869219021c8c3810ebd08ee1c8823b0dc50e46125824d0de9075e12581d686df132457b41f787ae07da1a4c3c90ea90cd61da833506390d1e1f9831c866b15a4571432f853e060a18ac3850d5d052e12f814b06390c461ed8b2e8613134417f40618116018217dc3ed16ba2b4417d430787da1fda0ebc19703ad0af612a844083d306840f581e906c508f611a87d884730e6c586422187da0cb20fbc3ed0829072e19d831083930f4c30241bd949e25fc0c68a50814b02945124191832226120d9c0a51445069e1eb8390832b06544c98b19159106564398b8f1321060e1ed823882ef12ac25683970bfd05361cc81b48293132457d835b0a89051e214814f06cd049e1c283810d1104460888aa6824b2b1c1b98a2a82232a74084c373143d00c60188457092a123c0d98108820f041c3e2410982ea115c44741058212041408189fc8213269408089c2820f26dc0838101134d030653089db0b5e282a05fc3d107ae0d2a04fc9d5020e2952018c09f001a00c404f800d008a206422b801f030208c42c08547127d02f65188a6513be16bc507408f94ca103456b4031830601c4164402385da2cb200fc031029e007c025806900d61e740118bd1011d02a65608acb05aa2b52011c031029e007c02580690f3a008c09d8171011e10e40b688190b6e0c1a011c031003e012c034879d029e008c0a3401f829e007c589803102e2229c0b684790921014e186832f17a6014a052c0a506e60dbc55540a5955a0dc455b40a38a7a076a04ec503097a0d241a38016803f007c0a7808f806205c4212899e8113191432788870a99021e0dc85488047053c2838170803f023c00f8a2d01a22a8a00fc031029e05c45e68439055202240f78b35029e2c4c228801f00460bb40478111006202a42bf87e7010e1a3405180011675021e1548b1308a211140f7830f05a621645158a1d1436101c04e80c1010e072c50a8b7916f604640938125065610042948a268113007c24a4023829e008c044818300e22662044c291029e02fc05e4023852200c40a78b71015207bc59a87f91642042200fc14f00621e845dc81e1029205c405f81bd0552007c0d380a4803f00c40a68bb90112053c0b8814903461e8405f8451037602a416988a51402271c52f809d0046221400f414d97720224018814f02e20aa40a481a30f4202fc22281bb05a60bb4178808f02220c3c042848309020c0c0a68005066a05dc5178ad9080603141ff414d85a616cc2d88b79170e030450485ad13b1044651480d1153902f64678184811f023c17880bd06e2298a05ec08f05da2972052c3250612)) (q (ReplayFast.packedGroup 6 0x1912141c77f009e13c42f885bb1252066e4de884e80c71aec2088626809f1dfc031847902ae013c27885ef0bf62b7c250829303361d9c3668157050615bc4ba419b86f6131c24183d1033605642d486da85270e04027428397ca07cc307419b8b520e420acc87710d9049e2c680e0809f26d40ab8159024e14640ab86a10eda2ccc02741598efe056439087710ca211f45984159853e2b142774127936a018c23c85f5024e07fc2e08546824f071c3a485c080c7055c14982830caa016c12d85f5033626d4031847513a20b6c1bd81270c96056216dc929053e237433f8ac509e90a0e14184ed070624b449488dc85070a4c02d822105b61b44268828285b713b404482bd925a2372149c15704810a0e17d82fe848311d4329860e84630c7c30682fe82ff01c45934157928e055a058c4b7016227ba0abc05b02fe055c307827908ea2bcc4da85f50c2a12ac21382b1080e005a0fec4b70962162a0bfc94702fe016a0abc05b02ae09544a3817f846205fc141415789da009412081fd02ad0a4637a86070c360a44191415780b6055c1498335128e08c423a82bd04820b6c13b817e85b70c6c4ff827f0692092416d433596c20a4e0ab84ed0706055c368815706f60e4420d83c307f90906276802500b609040ab829316c20dec18d82bd11ee1bd41a483fc86370e141c3876285b72e141c38a4c857b1b94341429389da055c1c1805b02ae0dec5b185190835055e02d8157057a055c131c4ed004907ee1ec82430ac1055e4a3815683c32bec04b41578c1e07f40ab417f84fe145c57981e102fd055e02d860f02ae2d8423a82690462080458781fb06ba0d8407341fb954a0d5c1af85750b3e0de449682da82af26d40ab88930c1e08040fd8b0f030a2e5a120c2310481044e28684c704c602dc25b84b9019e044a142c5dd07fd0a0e11882828483090414241578462016e276805b02ae0134121818a830712b419a4157809a07140c1894702ae1bdc337840a830701340c185f50a59060e02d804d0306090c276818a8307055c269892d030506be281872a82af016c0ab82430099062e1ed85d70df1055e23a84c717c223ba02dc05b0d6e055c2fa804d0a5a24b20abc05b07020f3c46e410f871619da02dc5d70d2a2d84108804d0daa016c4a381af0d521afc14986b880b72d8436a8479009a090435789470636016c0fe86d71032055c0bd818b021e182c1ae8253058a0754425470986ba15da36acb610e1224b44a386d5099e257417f470996c224b427a85f10e0f257437ec4bf077d1b961c7867c8dab1ac41c786d686930e1c1a443c987920efa034c06903411a06238867f067a1a02368c67d071a19fa063c4e9018d1b3e0ca82f50d511b162f6809c82c312f40b08342818f0974063822e8d1f01bc181466395fa080c04a44df8a6606520dac4770369102e46e840b05fd08fe09e823e89b7137c26d871e819303241fb817c8cb30df43844337858a0cda32ac475073e125c49e89d10c972d342e684548c2f19641be86548c0b01bc07a45fd8a2e17b412945e3935e27ac4d245698a4e15a207cc0f9026204cc18e42fb910e0bea1e3c76b078e1dca205c4cf09a61c1a16dc40b11b900a616d824d0051173e3c9848e84a3094412686e48b2301c4485457b8a0620fa16dc74b04961c62054c0a90af62afc16d8abc8af70b8416b8ac88acb263455a82dd155d158e5c181c08a6f1c2c1268b02899b0bf40be85151245120e281857a87930f241e6876e88cb14dc16f44578a06239a00ecad3003a2a3a083c10710cd0b9e53082dd14b906464c6897b12f225cc4bf81910b5d0b96438886705b226bc4d282e5020627a2172c9f905b227ea171c2e305ce0b94170899285cf263c1738abe85c72b0456a82e31329084e23a842904a5041e083818d0e9906464bd8213130d062e0c8818b1302063c537419194f60644534444b88ae1e4a0a1c3e1163d00762328ada8037007400d89a480fb01f40a1443193162a8c16e8a9c8843158c3c9892e875f140c1ea83ae81730acc05c81c8866b0d1419a440b8a0a084419f86770d9d0ee6224877286631c94224873885f71e143224221868e13a41e883ed04420cc4192830305f6004c07a437986821e3c14882c0863f133c2668714809b013434a431589a213c2182c46f0df90b4627885f30ac909ce211847d089507de4f08024836b179c5858072834f164c37c40898a0a022205bc5190a2e220a026c1f7009a02dc0d3871c816f0dec0cb8387062a06d457080af016e17b2108c387062907de13981f7009a0c142768211046e1e42108c6b7079e134c27885f10b760b44108430584e6013435083d909a613c42f8859109da278437c824506f10b464d9884e8423134c27885ef0b8617dc21f86b70d52084435f4273809a07dc391847509a613c42f884bf0d6e081c18f41f783ee0e542768237154907de35081f70c4e1aec09e85e283ef013426986a109e217c42c884ed0c2e00942168378832f0e041c286c4809b01340cb86bd079e1e6a0cbc6bd032e01344f084d30c0a1aa20cbc6bd009a134c23781838e460bfa026c6a1009a060c0d384d309e217ec25081970d1e11c4139830508161b520cbc4d308de10843318ae4830713b411b8431009a1a840cb818309a611bc53384830609065e1688183832e1992026cb610d42) (ReplayFast.packedGroup 6 0x91c25d8b210a8a11421adc47b12b50c4e1f883f31611077e584824683bb174c579415182a2077a0e5c4c30d2d010e26b83e506760df4261853b0396103c1e085210a86047c0428467062607740218376869f01bc0358af4869301bc035807108b90d0e09e881109ea09242cd85f8867f109413e85d108d5073625b843703990ce64638a6a858f1fc4230846b007e156a075cac5058d023e075808f0eb90cd60168a98860f29f42238aa8854704cc183801680f711041fc402b807e0bdc15b400791a6154c27c807b069e00ac00382a28107020c37443318c1e04ec579426396ae2074131405180f62e94028400588760012197c14713890c7e418882f0a350c6e1bf885e86230f6c05886f88367119417140a5814a06ca029caa30e8e2a8402989d4860f12dc25c80a6843f130410f42ff874e0fe2081c10313a90bee0b788c105cf1b7c33442db801e1c34280804b00d62ce422b41ef884a138c4b88b3500e207bc16488fc85772ca415d41d788e2075a168c6ad07ce1ad20c7c2c5031d0b2e0b58169002d0af6173897e818712ac25c80c30a150ac62a88616853711d4247880f064a2664239422d8cb6107c31f415382a608b2138c13d04e1063e5498991031e2a0214cc69d0d4d06c6083863082c311d4482830313ca0c941b240b9816a0c440b081b10171059e01f80390e4d02e618880b50e5211bc05c4161885e1a140b0837b0c0e1ca405c4161885e1a140b387ba8173058405c88dc82cf059c330419d833a0132149c79502f61c3a141c2cb091d098e186852a84ab27dc0aa425385321b2a052c5d9014908c6474827c81630ab4058827c820b041451f81050f7a27b2060c0c1145908a625b88f10685089e5a685090801053623a8ae1029a19cc2d9422189d621fc4a3868d007e2cfa10fc4c30d8d082622c80f0840b01b4037848a836f12a447c419d885e066e0e28176831710bc0bbc16f0145043e02c86bd021e11bc4ae87cd0d75043e5b081770c4e1adc35d846f021d05de0bb84ed0316066c110865083371adc237854c83170f3c23783fc82ef028c0264161897e0b4424d83bc82b30f4c3c741578a020dba063c20b018d050e0bb8b248227135c28f40ef84aa08a2075c3df08090316104857e8187062411740a3838a134405189490cc102e61bd832e8147016435e406385421ada02ec245075d016e2818341167501664a3804f809e018c02c805b0bea028c5798593048a11e412d88af13a206d4077805c8147013c02c80630b2617d4579847902ae016c25584b9096e091434480c30a4608bc5f580a280c701642eb89b500b60314274805905620a7c031804f15e617d425c80b902260dec57984750562185423a89d10972096c2f680c700e6183c0468454818b018c02c82b1053e013c57985f5097212ac05c85db0462044a05cc4c700221b1205bc2ab05662c8400885ed08fd016605b804f0172140414d85f5048a11d42a380590b4502e623a804f01d602e40588252817303ac1598063009e016c05b84e909da062c05c825b033a055c23a84c702860dec2ef84b7097603120a1c0eb009e018c02d80b709d213b40c580b9125a1ca446e40c5816a096c274850102c212f41ab80c50cc62464113821b01c502e600880b90bda17f423f82ab164103ae03184ed070603aa089c4f506d21bb2075c723057902de131804e80c7018c4f0804e80c7018c188804e80c726d4027806307b2131c23a805b09d20d1c18385010dd6055c25f829f160203f439d857d040a106c1bd84f50be216ec34083bf016e133c1e340b789ea17c42dd86810bc20bfc1c483c7084623fc05b847b104e124c12481f30a8102de23483ab06761d9a051c3a90381014e03d805280c7013c1ec8475091e1cfc1958416809f018c1bd80a3009e175c14883490611018e149805b02ae013c0318475014613a40cd829113fe091c0a188690225028e02780a30bae0a4c10840a38526018c02d825b009e13d42fd84a10bf212742f885c908da13a40ab847102b2028c0a1821304a606840c284b9084e2d1c141853d049202dc0e081f304de1cd431e80eb0e65050e15982ab06ae0d7c0db40a388da013c0a180a2836f096c2748501098e2c8425e84290bda061406387f301f2129c0aec5e70c1d050e02d804f00c6175c149829109d211b412d815709ea17e424e85fb094211c40ac815d0a320aac15985ef0b86140459082db067206dc32386490c9a050c32041b780b6055c27484f50bf212742fd84a108e20564148850108da096c0ae851905560acc59082db06b612dc07c8b69043e2a7c3d68463036e2a2210fc05b09d203e426384e90a021ecc0db8533043e0582062c067018a10e216dc4c7097a16cc18c415d8566140426388af0ac60d640ae4159889a056430c429396c2013a0cdc4bf09ea23740cd85f082b3169c3414063809e175c03181590421028e1298213096e109c051415980c6013c2eb8159070e1d620acc04f0bae1dfc1eb806306f6055c0ac8bb480c71b0c3bf84ef0bf212742fb843f009e175c0ab829300c60cc2149c77f009e0f5c2eb8157072a13bc0acc5ef15be17dc21f815906610a0e29e81c883370f2419f404f8d6e013c02d84ed0336249c110c2210111066e1c084f50be216ec0cd404f809e065c3bf8157009e13c42fc849d05061a843b687690822))) (q (q (ReplayFast.packedGroup 6 0x6b20f7c4ab06ce138417384e70efa13a434d817b067107961fa83f71611032625685df0521028e16180a3019205bc23a89fe81930a0424f81f30586132c051816302de174c23a81610af608ac08f84ef0bee162406480e10082064a064c4e9095a19e406441279656174c09341df85260f8405840898a4a0a6c0ef85e5002609fc1fb808883bf0d941fa83f704fe2c243c141d589b2237a0d3c0250c65004600881a6836b0e844b441b380ee193a0d8c2370efa06963f1870080d314542b1851500d21c9a0cfc8bf10ad06460c2879d04250636262850109c2094a0b6c2cd165a20ca095c2df165a0b8a093c30306e9047e38e8b61023d04962378308823f0e1435d411b83f2122424841058022091a041c11f0105040e1058522819f026c45b40cd89a2136a02dc4c900b5031e12281b4818b098428182db033d02fe3b087650c861cb409e82ba817b2eac4ad40b18f2e1c5a053c593018e0572044c5190bd100fe23a80b1004900e60bc803788ea21fc23582eb051e07bc230401b92820b6449b4013890e17941fb89ba800300041e88639006e00041e8847500760a1c1f6800108ea00ec01b83d1003600e40098374807300041e88475007600dc14383eb0e7e251c43f803f16c20ada01bc475120a00da00dc4c708ea0004241805d048600e400d808904420902044c089003600e400084c708ea120c121805d0a06123c30780c50cf62c8a044c47500020f4431c803a8037000423a83d1082e0fac20d84c70072120c12182610036123c39f887f065e233441a84e3010308dc19a403b8682180a01cc7510001006e0008751003613b40fb403780020f444f2841680370164000801b07d60fbc26384750906125c0dc81de803700041e88416800302fc093800109520e5423a84ab04fa224c0a8801b01020a7c26584af0c060e841bd82370cf613a401d84f50be217dc2dd843f006e0cf43a9876d08921daa01bc77707721d5200dc127074202fc000801b09d2009423a839509560d9c13e8b01006e068c45b8038806f049c05f8001072a00b623a84ab1479006e0938395017e11d400084ab06ce09f40a882b70036013414783a10206002e21886b2800302fc23a8127072a002c13e815111260204000401b90b62caa000c127017e11d4005803700020e5430183a102061c3426384bd042a08da000c127072a02fc23a800b04fa2c0401b8151056e0d9c4498609000200b418e83a1004a180c26384bd051e040c06a80db02da08dc0d1820f042e03ec08d84971702030405e82d103220b7409285650036275c54081d9066500de23a800b04fa049c1ca80bf02a22c044498367074200b401b831d004a22dc0b681a30073049c1d080bf004a11d413e839502a20adc14786090206100c24b84311702014a01bc475001609f40938395017e0d9c30180bf1602040c263818d116e04ac06f80cd0979002e0938395017e11d425884290016168c01b83d90dd605b201bc425085211d430a80bf024e002c08180370072240406f808109720e8411b8223168d02061ca847516be168a01bc127072a11d405f800b0b4610a406d8037024e036c06784c7084a00ec0fe804c8077049c1d086c08073049c1ca8475017e002c25884c7097215f421281d50852109c30183a1020600e400b85a5009a1acc26f82e50c9d00e625c84750b4610a42138603002e029c06a803790b605b2005c0890206049c214800b007211d4134803b084a185401b818d01f602fc0ea802d034a0c740d8851904fe065439f80d50616046c32085e3020a219c3a687b716ae02040ec8b40836300b420b41a5884a11d405f81d50206125c13c819500ee1902044c103024e0e8401c847504d205ac212818d017e07541ca802d0112125c0f98509032a1cfc33e8725063a09244f886b2831b00b43fb4039805a1fdc09383a1084a00fc02c8039084e02fc1ca8781001610a4081847501f618540d8415196ea0d9a093c02d0831040e05f802d08ea131c0818367136a12c425c84ab00660eb42be4103817e11d409d849681fb29240818a54817f00b42ce40939392272c0c68972805b02fc23a802d06de0fc40a8402d81fa02fc2e583df08ea131c033806f026604e409b83f30586000415f860f03e6123c39f894710fe16dc2b8802d0a360dac2758413024e18440628092805b013411b802d0f6208b2093c51d024d03f605f847501fa0fc41f981518bce125a07ec0bf0b9611d41b7806f0272000407e820512b503f623a84c7128e21fc0bc84e3073a1f5419f816b0d1a0e4c10b857c817f11d405f80fd14f20da207ec0bf08ea03f4558822706de081424840fd81fa1b0205fc95b06261fac07e8b91040a251c05f851d073a1b0205fc313172204cc10285cb0fd615b400081fb16c211d424b894710fe04dc263815108261d142e98b2b017e113c0154151928e11d426385770456037a07ec0fd08260f0c23a8967092e0cac0a881e5044e023451b8455036619f4184415188ea03f424b8967065601640a8841307ae0d6c1ef831304022c242b6813310de17ac42240fd8b9611d407e831306de04cc09c800108ea131c02c8151092e15dc0d2436f8fd62bd2189c4750626125a07ec47500b2131c026836f0a0228dc1f98b8904b613a4247841b0f3a14a407e436f88ea0da6113849681fb2cac2e980fd168e) (ReplayFast.packedGroup 6 0x27c51b806100b6004c14f800708ea17fc026805f0e46007c0c68a4711ca0f7c03a808900ee2c4423d80450d62092c2b2404588460cdc022865e8113022434f83370d490226371883d0ddd01d603a878d0d2101d647283df0e4601dc0bd824b00e901de34986990b721a5a02fc37b109208dc02f8a7c80b708f402d405f8efa02c40bd8658808f274403985e50922078c1b1402b89320c72009c47504fa12ac51b826916561b2c367800788ea001c13e84ab015d001e23a893d0c1e123c046848704061d6c0038013011209ec015401388ea24f4307808d0406001c247852700be09ac0028b8d008e004c06b86c1023e298c506808f028a2772009c475127a183c0468203000e12ac00281dd091e121c3ad805f171a011c00088a9012e03ec03b82b11549001e3078475127a123c046820316a60bb41548b8d000a004c00380590d81001e28085d3000d02be28084c704d209f425b856a808f11d400083a505e2011c5a78268813f24cc02d408b84ba1a2c48c406188ea051c51b861480b71b0402ac00109a2047c002872306a50016002860e803f01340d8400580b611d43398005135a0ab4365839905e50016002801f08ea016c28080518ce614f42148050800b02d4002405195e6052413e400588ea0144002805480a315c4045858504d1001602d80af08ea27443398303127a001400f831100a204bc0c180df16a618aa028c3db06820b043af81c90216173405b845e803f007c23a8051048e27fa028c47513a202bc33982c9000a016c030805101f206ca028c059027610c454e8aa3140a27543a3830f013e0142002c475000a032609d8b5304d1001623a8673015e28dc1418005032a09f4134867d039a1d5c1e18308800b032451b80af0a02016c002805915e60d7445784c706ae0624159801f000208dc2848b4d04b617b4039810515fa074c36c400586ae0012064c01f015e016c000860701c208dc2848b4d043a2102057c05b04710016263800480b7139c00f84e9009a12ac570800108ea19cc1b3828300b601c627384e10efa13a411b88c3060e29f4293806d83be2a9a02dc4ab15c2139c23a867305060d9c0a884e1003e13a4026877d13fe041400b814f046e22742b48306803f11d40ab801f055a0aac03684ad09560d9c198807107a627fc0ac805b0ba60a32038c47500da139c0008157003e18a41568b2d09c2132c26380710d6604ac218850106ba15dc24b406d803e032423a8157055601b41e989ff02b2129c02d828d01e62c2424b406d88ea01b412c84dd0bca123a036c01f0002032415582b3098e0d8c18e848707f604dc0368af3085217b405782a281930ab423a8501098e12dc25d803b068a0d64094835706ce045407783310a02039c070827510360c7202dc475123e09dc0b0401f88ea055c00f83d30682072429a829d0645007e02d8487003e0964584860e803f0534000801f10fe064423a815701920c7457e862900b6121c1fd81370a02131c3c980cb136a174c595874504fa065411784b70a8a076c1bd839b0d6603341a940cb88ea147413440c988ea12ac13e4071823e0d4a036c50112dd016e23984ab065a0d8c12c800108ea2bf457a401f80da01c412b84890fa10076212801d15c228dc212801d00b213ac000847510fe1aec108867302a21a3402d801f0da60fe43868ad9154e085c300401d946e000439183150be612fc00e846d0775007600081970d761b0c43f842502a206041da847b0536141c076855b05d6068400e40b3871e1da2042c0850a7d02ae0b7810e8123131c0f040839602224c106407f865614a40d440798a2e0d9c4a384290c2901d63648667098601fa035c2cf0f26173c038806b12ad014e39783370e9d011610381d6804f04c409988e4801b13844048481085500260af8475016607ac0fc8490800f0d2c2638255090900160aa8a52800720644ea800700ce01ac03a808d15462a440028045001a0364065800914aa287c552840d13aa009c07f80fd01ee05d41d38aa1061a000c2d88aee8007305c5c38301000601e2013c11d0b2a009c5e88a9a801b001c022800514aa02345488075103227543a38a05001a027c2d685530aaa13e41f480831532014c50f80e3012204742d78141019202ac107840304d60d3413387d90749014e4ea8a050b5a15541f48aa301a62a94206855d02422a9c2af817515360b840294005953a001c551808d103201140848aa5000a032c1b88a1e800b29544ea8a05001a16b400285568213001c0228aa3061e29540468a9100ea20644ea80d301b2287c502811d06e62a9c00680c90b5e16b4135826d041e153c54c84b30a620744554400d95222754004c1a303561f7c5fe8a72800f001c553800d00122a72006c04b001e00340c982c8800f2064025802f000e027c50240078096003c084800705922a72084c327153a001e0038aa280130db455280d30211001e5878a9b0512012c0178a050a3a29cc00c881913aa234c16a8553000e168455282a501a6287c0b280910011064e03883210652068444740c9903203644ea8747112a2812051ca1906e62a02015c49f0a020b0c14081e506ca160c01583c306f6138426583530d8100ae161828109ce07941b2848d03e6138425580a301921a1c0f7816302de2cac13e8bab005601040d68587032506b627d866916ca)) (q (ReplayFast.packedGroup 6 0x13a4016c007009900ae27086c0800f0714003402780ca099432e4017800610c2003c177038a001a009c3d306822cac2e981270c0a0562005c01312d6002c5228235005a0662009c93308ea00e4307800b000e194a005c013002e002423c860f0192002c0af84250c2a074c0444017802612ac58b400b802610942138437001602f447d400b8026002c30781bb086e11e44ad8425038a005c10281f11266016a00bc013001212ac0cc8b0d038a24cc06d814a8017004c25884ab0016183c0dc860b161a00041cd83dc8017004c25584b102be11e42128615096e02240e284c700ba002c305849703fe005c21b800912b600ac23d80e90b3e014407985e7008e05fc19480c311f603240ca86f30c4a08fc0ea8052802f057c23c826902ce01a2005c013096e146400582fd050e004c212847912b6183c49e83250bce009c245401388f20d9c2da8933006a000400b87230026071423c899d053e022401b8a47162e0aa413084ad09c6256c23d8bab001213342cf803b05e2079c29b837d04120a6201dcb1705ee13dc08840378a060544263803b0c122c0415b82c7160a13844ad860f00be05f410280f4806b005c009800107ba11e40e28013126600d445780c50ab100d658b808b036d005e23c8017036e08e200bc99d02860cc423c89ff038a00041ae836102f22124586816d07f2139413082df0476293455d401388f205444ce84c71266019c009850109c2291c2794013800226740338723126611e459e81c506ce0a7c04483f904c200d4009801712b611ec30781bb0e86079c074853706fa08242de8776802f2674154847902a2057c00b401382f2004a01ac933074600dc009c331038a098423c8367092e07e400980350089019e4be893880a3109c0af84790596005c0b38268803f071402684ed001211e400f86c100020714028401f89d2246412e801f008d014635d86c30c4e09c4350401f83fe183a00cc1c5046e013400c81c50012202403a801e80571334482817c803f071411b804d0012057c00089471476061c25b84ab084e29f400c831d04be04c4266806c8033098419a400982be007c037800900160144000847907f2140c0158983003205ac39f84c7084a138c04e402b8012007c03781c508f200ac026801d0e7d00ae000800907f2007c0e2815f0272014423c84c7005610940a8809d09d60202015c009003e11e4037873e803f00240008479069e0ffa004ca370012002c23c801f005607044e885e6805711e45a2801f0012002c0e2800108f2070c015806706920fea033c00b115e140402881c5098e0ecc25e84e909c201d2015c4790012002c0e181ff003e12ac023401f82be11e430a800b115e01440e2806f07ee04dc09c806b009a00640b58b1b003e109c15181b11092036c3ec401f82be14040e28001098e267429c8071015a12f457d822900560f7200cc13700ce057c23c8a3b04d21c9c21381670b820434151400b88f201dc51d84ab000207144a38083084e159c03c824500a216042a4807f03fe06fc0238119026601ac0058b8d003d002e0e2804d003229642eb82370015006623c8269128e07140d1801f148e168c2c68019020e06f404980910b8e092c31140838e7e01bc1a4828480ef11e42da405188f212e41b3808700a101d6026808480a301d403b807500a211e44e8813702b901de0af84b908f2046c51b818513a207145c68331014e08dc04b40518972267403a8a3708f212bc4e88539115e0d9c25a8001034601dc04d8051019e043407f808312660e0c1d282df15d5026e25c899d115e000406f80e106ba0e941198082812315943db86370d6205ec53f407782be11e408d8a37030a27440e280a7148e164c11b809b01bd01d600083f9092a11e425c836702a2267425784b5038a01dc04b8b0f0122054c112855f164218ec1aa8673002210c403a40918002039406f835f01222cf41d24097897211e42c9809b014208c203bc4af038a01dc58b8295046d01de25c899d095e2c3c03b8233161a0e6c041407788f212e40a881c50002004411b8219164219cc03b408b8002050c1ee40858efa230c11b81a480ef0e9405d407587061c8c35780bf09ea17bc2fc864115be127435a88f501e204f42cb406b89d2022a032c66708e213b418480010d761c8c1e6862f000a00fa008c3d5048a0042030c42d0009017e1a48656802711d40648045047611d4064870d0026016c21b8bcf08ea0324022806b118e000407f83db07aa2b741fc843110aa0b7c1208317025a035406d81a3057a028c0ec817b01821024042405b88ea0324022806b032a08ea022c06b000201141ea83f915761594526404580ca004e23a86eb0ca5001e04f805b009a018451b80050002017c03b80450492000402d8013053e11d42ff8061146e027c0028723000e16ec427809703961b9c03a8670812f05ec53e8237031a291c19b86aa800f01dc0228249013e016c0268013053e001c23a85ff00c228dc00285990b561714044809702f629f411b818d148e0cdc32f87870d3d025e04b818d148e02bc37186e7058a0c6c174840914b902be137878703e6063c33640978cea1e1c378408980021aea03bc0450492027c02d804d0002004c14f8a37000a1c8c3be884906f601dc2cc86a50f0e199a03bc5bb109e1b2203ac1f508e22ba2022c001000a) (q (ReplayFast.packedGroup 6 0x5e5b086ba8023005c26c8019005600a4008800d06f6005410f87230036007c12786bb08de24d200fc723004a0a8419d844280370064008801708f6006c35d83e5108e2544332401988fa1afa00bc47d002e1c6c00887130052005438283050031005e23e86ff098200a400880150e461aec34b846f003d002e00580310e05002e00580168063002c128400195860002017c939000100b658680008057138c0004027872e0002012c00b0e61008e00586a08043002c130401b80161a8a00ac39b000100465598000801f24cc000400b80022914000800b001e1adc00082350faa001c00a800f036a1aec391896906f6004400081b5001e1c8c11a896906f6213c2df843d086a216c3304015801e018c35e40118dba1b8426b83e50041003e4b580008013000400d83d710920bfc58684e509c612b427f8969001e0024068802304c2009a004c02500022c3425680110012003c00584ff07b60ae40b88014804b00940004011800214544b480110056012449e8864805700040088025961a138c28a848f05ee0ca422a401180022c3427185150b9e009428a8b95002100a60bc8000802b145400480151702125a00ac5190a2a071c007801516a6009200ac0010a2a048c007817900360f5c00382ff12d20a9c00a8591091e2eac17b80d1004d005600081790029009e0478001000e25a401480a4802b145400a400f8002076c27f8b0d09c60be406b800e80130abc01381db005e0022013c033004b000458684e3001d002601e80088007003c06b8002803f044c00c401d800a006c1cc8025039e0a9c013801d13ca007a013c099051a1a3c31a40218042278a012c00500360c62010c2c50d51007e17e86b8803b0b0435c401b87a61ae200cc3cb00850056003873e8027000400586bc80230bcc05486a8801f04ac35440078002138458b800109c22c34000839b000213840cc8b0d00160ad4003842101ba1b3a003c4e7000e003658b8000800f0034000c0010d8100161a086b880030054002801d0022003c00a800707b606bc00a8011000e000435d834d001e13b435c83c5038a00641844007801e0714003801500b2004c0084007801e071435c83150be2001c25f892d09a9001e35c83150bde2b7c0008007003e006c18a85f3097e11c42b986ba800b0054008814d0009007e0e2800e8023003c0e283150be2000439184bf0a5d003e00a800f0022007c496401b8c421874465861e80230054276801100361ada00cc01b0cfd0046007892d000e0054000800f09da0094282804d062a17c42e485bb0022164c35c86bb07160d4408180e90761003e2768001002a003c184801b0e45003e18a85f100021c1a004c2e30d5100060008014800f00245b086bb000e00240308036800f002400c811f005a001c007842d0e6e003c27483430c59006602a80158d7a003e00780b90042043a007c021001e11bc00a400f8032043c122800e8043058c18a85f10baa10ca00cc18b0042006405c800880331a84361824d0031008621780aa80332ed42fd84a10f0e198200bc20f04a21bea00ac3e30611003627085010faa00340ad8809090207b410d80150032268c1938016801f11dc007401b80c200fa007c00f0af500660078134802f003c1454015801e290a002c04d0036001400a801b09da006400280090d52000402284bf136213bc2f885f7087e1aec03280170ef619ac0134017804a069c1398622800b006c0108475000a10944a3887f009a174c0b9814f06621a342478453001e1c343548497002e1c2416f40058036008400284ed009e26c401280010d52004c3148353071e1aea010c01b09da006200dc19b0099005643f8947038a280a007c445002a00ac007844b0041003e00d80150946127c01889710fae003c5764031805600543c9802180422502015c01b002a1aa401587d7011a2d4c0258937001e0b344a082d7173a2582015c01b002a128c24f845b128a1f5c046804b001e00c200dc015003605d402086a9098e131426482b505c60e94201894d12b2098c49b401b802a1aa426384c9056a006a010c6a9098e13244ac82d51731005600a82d30a22144c2878021041e248401a80dd01b603543eb88a3033e0c7a010c02100560e7c5aa402b80560a7c17a8b9d05e500ae26484d1098e06743a084ef0be216ec01580390992131c0ce874109a213bc2f885bb00561c8c075403989920024263819d0a1e1cf43c5402b89921c8c427876880430b4c28885130992143c25280150012047c4908961073e0bbc17580db01aa228c3eb8959126e0c7c42b802116ae22fc08e854b041e0fa45be826b027e01f408088e310f20c9c410807a802b00540154035823e2582015c4c7098a0bea004c009062a17c401a872308390026004802b006f00b400f809e80570c542f88009006a1c8c25f8039001200d4015803b0d760e2c01b403b800e00d401587690e62047c1a14039924a0efa01bc0070d7618b41a186a2801300b401d803700b205a4015800903d224642bc825d0bce00e2022c38d016500ee01a8723024a1af201cc477048a2b9c04a4037897e00d439183150be2027c20a4035806a00b418a85f1006e096c1a3802b0eea00041ec8501048a031c15f801500e6045c02b8296806f00043a8868507c61bf201ac001021e058c18a85f10baa10cc35e402b8056) (ReplayFast.packedGroup 2 0x26001c361800f085e004401180010d2a241c30984fd076e1afa000c02b001a00ac00080030e46018c2c74003800e003c00180170806002417f8005005e0072004c003002e0084005802703cd000e00a8009005a12b401580030631))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19735 : (runProg 6 (evenMask 217) (s19735,get4 s19735 0) p19735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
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
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h43 h52 h64 h76 h80 h84 h90 h93 h102 h104 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5329 u26 26) u38 38) u90 90) u93 93) u102 102)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s19735 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6082 u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u120 Z1228 120),(R (R (R Z7080 u52 52) u80 80) u116 116),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R Z2453 u107 107),Z3873⟩,⟨⟨(R u7 Z341 7),(R Z6298 u80 80),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z7616 u52 52) u116 116),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u120 Z2856 120),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨Z653,Z6520,Z653,Z653⟩,(R (R Z1893 u5 5) u38 38),(R u126 (R u121 Z3151 121) 126),(R (R Z5462 u38 38) u102 102)⟩,⟨⟨Z961,Z6802,Z961,Z961⟩,(R u43 Z2245 43),Z3501,(R (R Z5752 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6136,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1376,Z7258,Z1376,Z1376⟩,(R u57 (R u53 Z2512 53) 57),Z4936⟩,⟨⟨(R u65 Z427 65),(R Z6340 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1726,(R (R (R Z7757 u28 28) u52 52) u116 116),Z1726,Z1726⟩,(R u121 Z2950 121),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z6562 u28 28) u52 52) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u71 Z2016 71),(R (R Z3232 u61 61) u64 64),Z5502⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6894,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R u76 Z2287 76),Z3635,Z5956⟩⟩,⟨⟨⟨Z141,Z6192,Z141,Z141⟩,⟨(R u126 Z1541 126),(R Z7303 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2611,(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u76 Z520 76),(R (R Z6394 u52 52) u116 116),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1765,(R (R Z7813 u52 52) u116 116),Z1765,Z1765⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z780 u12 12),(R (R Z6646 u52 52) u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u121 Z2115 121),Z3333,Z5612⟩,⟨⟨Z1124,(R Z6939 u80 80),Z1124,Z1124⟩,Z2347,Z3713,(R Z5992 u28 28)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),Z6238,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R Z1601 u93 93),(R (R (R (R Z7481 u52 52) u80 80) u104 104) u116 116),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R Z2664 u116 116),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z6454 u28 28),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z1829,(R u121 Z3045 121),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨Z859,(R (R Z6694 u52 52) u116 116),Z859,Z859⟩,Z2180,Z3388,Z5691⟩,⟨⟨(R u71 Z1161 71),Z7054,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u43 Z2402 43),Z3803,Z6034⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6092,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1276 121),(R (R Z7161 u52 52) u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2463,Z3877⟩,⟨⟨(R u71 Z361 71),(R (R Z6310 u28 28) u80 80),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1663 1),(R Z7648 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2860 120),Z5270⟩,⟨⟨Z683,(R Z6534 u28 28),Z683,Z683⟩,(R (R Z1923 u69 69) u117 117),(R u126 Z3197 126),Z5471⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6835,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2253,Z3512,Z5773⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6150 u104 104),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1389,(R (R Z7276 u52 52) u116 116),Z1389,Z1389⟩,(R u121 Z2542 121),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z440,Z6356,Z440,Z440⟩,⟨Z1741,(R (R (R Z7768 u28 28) u52 52) u116 116),Z1741,Z1741⟩,(R u121 Z2954 121),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u7 Z722 7),(R Z6584 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u71 Z2022 71),Z3257,Z5591⟩,⟨⟨Z1082,Z6919,Z1082,Z1082⟩,Z2297,Z3651,Z5964⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6208,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1553,(R (R (R Z7360 u28 28) u52 52) u116 116),Z1553,Z1553⟩,(R Z2634 u52 52),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z6410 u28 28),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R (R Z7825 u52 52) u104 104) u116 116),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨(R u1 Z814 1),Z6660,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u121 Z2128 121),Z3353,Z5636⟩,⟨⟨Z1129,(R (R Z6957 u52 52) u116 116),Z1129,Z1129⟩,(R u62 Z2358 62),Z3735,Z6008⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6252,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1605 u93 93),Z7497,(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R (R u53 Z2740 53) u61 61),(R (R Z5206 u26 26) u90 90)⟩,⟨⟨Z599,Z6472,Z599,Z599⟩,(R Z1839 u52 52),(R u121 Z3057 121),Z5435⟩,⟨⟨Z897,Z6708,Z897,Z897⟩,Z2187,Z3424,(R (R Z5710 u38 38) u102 102)⟩,⟨⟨(R u71 Z1169 71),Z7060,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2425,Z3833,(R Z6042 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6108,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1355,(R Z7173 u80 80),Z1355,Z1355⟩,(R Z2477 u64 64),Z3882⟩,⟨⟨(R u1 Z389 1),(R Z6318 u80 80),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),(R (R (R Z7695 u28 28) u52 52) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R Z5314 u26 26) u90 90)⟩,⟨⟨(R Z700 u80 80),(R Z6544 u28 28),(R Z700 u80 80),(R Z700 u80 80)⟩,(R u7 Z1986 7),(R u126 Z3205 126),Z5487⟩,⟨⟨(R u20 Z982 20),(R (R Z6867 u52 52) u116 116),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2279,Z3591,Z5821⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6164 u52 52) u116 116),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u76 Z1426 76),(R (R Z7290 u52 52) u116 116),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2581 u52 52),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z473,Z6368,Z473,Z473⟩,⟨Z1754,(R Z7787 u104 104),Z1754,Z1754⟩,(R u121 Z2958 121),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R u71 Z745 71),(R (R Z6594 u52 52) u116 116),(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z2053 u38 38) u56 56),(R Z3261 u128 128),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨Z1105,Z6925,Z1105,Z1105⟩,(R Z2318 u61 61),Z3690,(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6218,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨(R u29 Z1566 29),(R (R (R Z7421 u52 52) u80 80) u116 116),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2652,(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u76 Z580 76),Z6428,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7834 u104 104),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R u57 (R u43 Z3021 43) 57),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R u65 Z843 65),Z6672,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2157,Z3373,Z5652⟩,⟨⟨(R u7 Z1139 7),(R Z6992 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u126 Z2377 126),Z3762,Z6016⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6268,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7520 u52 52) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u62 (R u53 Z2781 53) 62),Z5212⟩,⟨⟨Z632,Z6484,Z632,Z632⟩,Z1859,(R (R (R Z3093 u28 28) u52 52) u64 64),Z5441⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6716 u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u43 Z2198 43),Z3441,(R (R Z5726 u38 38) u102 102)⟩,⟨⟨(R u71 Z1175 71),(R Z7068 u80 80),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2435,Z3859,Z6052⟩⟩⟩,⟨⟨⟨⟨Z35,Z6120,Z35,Z35⟩,⟨Z1370,(R (R Z7225 u52 52) u116 116),Z1370,Z1370⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R u65 Z418 65),(R (R Z6332 u80 80) u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1700 65),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z2933 57),(R (R Z5322 u26 26) u90 90)⟩,⟨⟨Z705,(R (R Z6552 u28 28) u104 104),Z705,Z705⟩,(R u7 Z1993 7),(R u126 Z3209 126),Z5493⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z6887,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,(R u76 Z2283 76),Z3615,Z5846⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6180,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1458 29),(R Z7298 u80 80),(R u29 Z1458 29),(R u29 Z1458 29)⟩,Z2605,(R (R Z4955 u38 38) u102 102)⟩,⟨⟨Z484,(R Z6382 u104 104),Z484,Z484⟩,⟨(R Z1761 u102 102),(R (R Z7792 u52 52) u116 116),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2962 121),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u71 Z751 71),Z6632,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2083,Z3320,(R (R Z5603 u38 38) u102 102)⟩,⟨⟨Z1113,(R Z6933 u80 80),Z1113,Z1113⟩,Z2342,Z3707,Z5982⟩⟩,⟨⟨⟨Z290,(R (R Z6228 u52 52) u116 116),Z290,Z290⟩,⟨Z1589,(R Z7457 u80 80),Z1589,Z1589⟩,(R Z2660 u116 116),Z5040⟩,⟨⟨(R u76 Z587 76),Z6440,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1822,(R (R Z7849 u52 52) u116 116),Z1822,Z1822⟩,(R u57 Z3031 57),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z6682 u52 52) u104 104) u116 116),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2167,Z3382,(R (R Z5662 u38 38) u102 102)⟩,⟨⟨(R u7 Z1146 7),(R (R Z7025 u52 52) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u126 Z2390 126),Z3780,(R (R Z6024 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z6286 u52 52) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1637,Z7581,Z1637,Z1637⟩,(R u126 Z2816 126),Z5239⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6500,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,(R (R Z1870 u104 104) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z5456 u38 38) u102 102)⟩,⟨⟨(R u20 Z922 20),(R (R Z6746 u52 52) u116 116),(R u20 Z922 20),(R u20 Z922 20)⟩,(R u43 Z2213 43),Z3470,(R (R Z5732 u38 38) u102 102)⟩,⟨⟨(R u120 Z1212 120),(R Z7074 u80 80),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2448 u107 107),Z3863,Z6068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6084 u104 104),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1229 u84 84),(R Z7133 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2454,Z3874⟩,⟨⟨(R u7 Z342 7),(R Z6300 u80 80),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R (R Z7625 u52 52) u104 104) u116 116),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u120 Z2857 120),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨Z654,Z6524,Z654,Z654⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R u126 (R u121 Z3156 121) 126),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6811,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u43 Z2247 43),Z3503,Z5761⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6138,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1379,Z7261,Z1379,Z1379⟩,(R u57 (R u53 Z2518 53) 57),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z6342 u52 52) u80 80) u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1734 u38 38),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2951 121),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R u7 Z716 7),Z6572,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u71 Z2018 71),(R (R Z3233 u61 61) u64 64),Z5508⟩,⟨⟨Z1076,Z6897,Z1076,Z1076⟩,(R u76 Z2288 76),Z3641,Z5958⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6194 u28 28),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u126 Z1542 126),(R (R (R Z7305 u52 52) u80 80) u116 116),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2612 u116 116),Z5000⟩,⟨⟨(R u76 Z522 76),(R (R Z6396 u52 52) u116 116),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u43 Z1770 43),(R Z7818 u104 104),(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z783 u12 12),(R (R Z6648 u52 52) u116 116),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u121 Z2117 121),Z3341,Z5615⟩,⟨⟨Z1126,(R (R Z6941 u80 80) u104 104),Z1126,Z1126⟩,Z2348,Z3716,Z5994⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6242,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R Z1602 u93 93),(R (R (R Z7484 u52 52) u80 80) u116 116),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u53 Z2729 53),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z6456 u28 28),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,Z1831,(R u121 Z3046 121),Z5431⟩,⟨⟨Z864,(R (R Z6696 u52 52) u116 116),Z864,Z864⟩,Z2183,Z3390,Z5692⟩,⟨⟨(R u71 Z1163 71),Z7055,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2404,Z3806,Z6036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6098,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z7165 u52 52) u104 104) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2467,Z3878⟩,⟨⟨(R u71 Z363 71),(R (R Z6312 u28 28) u80 80),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2877 u117 117),Z5285⟩,⟨⟨Z686,(R Z6536 u28 28),Z686,Z686⟩,Z1977,(R u126 Z3198 126),Z5472⟩,⟨⟨(R u20 Z971 20),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2254,Z3528,Z5778⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6154,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1390,(R (R Z7281 u52 52) u116 116),Z1390,Z1390⟩,(R u121 Z2547 121),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z462 u12 12),Z6360,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1746,Z7778,Z1746,Z1746⟩,(R u121 Z2955 121),(R (R Z5353 u26 26) u90 90)⟩,⟨⟨(R u7 Z723 7),Z6586,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2023 71),(R Z3258 u128 128),Z5593⟩,⟨⟨Z1088,(R Z6922 u28 28),Z1088,Z1088⟩,Z2300,Z3653,Z5966⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6212,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u29 Z1554 29),(R (R Z7381 u52 52) u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R Z2635 u52 52),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R u76 Z574 76),(R Z6412 u28 28),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1814 u67 67),(R (R Z7828 u52 52) u116 116),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z3018,(R (R Z5380 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),Z6664,(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z2131 u107 107),Z3355,Z5637⟩,⟨⟨(R u7 Z1132 7),(R (R Z6969 u52 52) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u62 Z2360 62),Z3737,(R Z6010 u104 104)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6254 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1606,(R (R Z7499 u52 52) u116 116),Z1606,Z1606⟩,(R (R u53 Z2741 53) u61 61),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨(R u29 Z609 29),(R Z6476 u104 104),(R u29 Z609 29),(R u29 Z609 29)⟩,Z1846,(R u121 Z3059 121),Z5436⟩,⟨⟨Z909,(R (R Z6712 u52 52) u116 116),Z909,Z909⟩,Z2188,Z3425,(R (R Z5712 u38 38) u102 102)⟩,⟨⟨(R u71 Z1171 71),Z7061,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2429,Z3835,(R Z6044 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6112 u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1358,Z7179,Z1358,Z1358⟩,Z2481,Z3883⟩,⟨⟨(R u1 Z392 1),(R Z6324 u80 80),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1694 65),(R (R Z7716 u52 52) u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z5315 u26 26) u90 90)⟩,⟨⟨(R Z701 u80 80),(R Z6546 u28 28),(R Z701 u80 80),(R Z701 u80 80)⟩,(R u7 Z1987 7),(R u126 Z3206 126),Z5488⟩,⟨⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R Z6876 u52 52) u104 104) u116 116),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,Z2280,Z3594,Z5822⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6172,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u76 Z1430 76),(R Z7293 u80 80),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R Z2582 u52 52),(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u76 Z477 76),Z6370,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1758,(R Z7788 u104 104),Z1758,Z1758⟩,(R u121 Z2959 121),(R (R Z5361 u26 26) u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R Z6596 u52 52) u116 116),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z2054 u38 38) u56 56),Z3317,(R (R Z5600 u38 38) u102 102)⟩,⟨⟨Z1106,(R Z6927 u104 104),Z1106,Z1106⟩,Z2322,Z3691,Z5976⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6220,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨(R u29 Z1568 29),(R (R Z7444 u28 28) u80 80),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2656,Z5014⟩,⟨⟨(R u76 Z581 76),(R Z6432 u104 104),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1818,(R (R Z7838 u52 52) u116 116),Z1818,Z1818⟩,(R u57 Z3022 57),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R Z6674 u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2159,Z3375,(R (R Z5653 u38 38) u102 102)⟩,⟨⟨(R u7 Z1141 7),(R Z6997 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u126 Z2380 126),Z3763,Z6018⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6276 u104 104),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z7529 u28 28) u52 52) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u62 Z2790 62),Z5214⟩,⟨⟨Z638,(R (R Z6486 u52 52) u116 116),Z638,Z638⟩,(R (R Z1865 u104 104) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z5443 u38 38) u102 102)⟩,⟨⟨(R Z915 u90 90),(R (R Z6729 u52 52) u116 116),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u43 Z2207 43),Z3443,(R (R Z5727 u38 38) u102 102)⟩,⟨⟨Z1182,(R Z7069 u80 80),Z1182,Z1182⟩,Z2437,Z3860,Z6056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6124,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1372,(R (R Z7236 u52 52) u116 116),Z1372,Z1372⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z4929⟩,⟨⟨(R u65 Z421 65),(R Z6334 u80 80),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1701 65),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z2939 57),(R (R Z5325 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z6554 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u7 Z1995 7),(R (R u126 Z3210 126) u128 128),Z5494⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6888,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u76 Z2284 76),Z3616,Z5852⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6182,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1461 29),(R Z7299 u80 80),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2607 u116 116),Z4965⟩,⟨⟨(R Z491 u90 90),Z6386,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1762,(R (R Z7794 u52 52) u116 116),Z1762,Z1762⟩,(R u121 Z2963 121),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z754 u80 80),(R Z6634 u104 104),(R Z754 u80 80),(R Z754 u80 80)⟩,(R u57 (R u43 Z2086 43) 57),Z3321,(R (R Z5606 u38 38) u102 102)⟩,⟨⟨Z1114,(R (R Z6936 u28 28) u80 80),Z1114,Z1114⟩,Z2344,Z3708,Z5984⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6232,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1597,(R Z7458 u80 80),Z1597,Z1597⟩,(R Z2661 u116 116),Z5056⟩,⟨⟨(R u76 Z588 76),(R (R Z6444 u52 52) u116 116),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1823,(R (R Z7851 u52 52) u116 116),Z1823,Z1823⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z6684 u52 52) u104 104) u116 116),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2171,Z3384,Z5665⟩,⟨⟨(R u7 Z1148 7),(R (R (R Z7029 u52 52) u104 104) u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u126 Z2393 126),Z3782,Z6026⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z6288 u52 52) u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1643,Z7584,Z1643,Z1643⟩,Z2825,Z5246⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6508,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,Z1871,(R (R Z3119 u116 116) u128 128),(R (R Z5457 u38 38) u102 102)⟩,⟨⟨(R u20 Z926 20),(R (R Z6762 u52 52) u116 116),(R u20 Z926 20),(R u20 Z926 20)⟩,Z2242,Z3471,(R (R Z5736 u38 38) u102 102)⟩,⟨⟨(R u120 Z1217 120),(R Z7075 u80 80),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2449 u107 107),Z3864,Z6070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6086,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1235,(R (R (R Z7135 u28 28) u52 52) u116 116),Z1235,Z1235⟩,Z2459,Z3875⟩,⟨⟨(R u7 Z343 7),(R Z6304 u80 80),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z7630 u52 52) u116 116),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R u120 Z2858 120),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨Z657,(R (R Z6528 u52 52) u116 116),Z657,Z657⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R u62 Z3191 62),Z5467⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6814,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u43 Z2248 43),Z3505,Z5768⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6144,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1381,Z7262,Z1381,Z1381⟩,(R u121 Z2535 121),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R (R Z6344 u52 52) u80 80) u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1735 u38 38),(R (R (R Z7764 u28 28) u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2952 121),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨(R u7 Z719 7),Z6576,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2019 71),(R (R Z3234 u61 61) u64 64),(R (R Z5587 u38 38) u102 102)⟩,⟨⟨Z1077,(R (R Z6899 u52 52) u116 116),Z1077,Z1077⟩,(R Z2289 u107 107),Z3645,Z5960⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z6196 u28 28),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u126 Z1546 126),(R Z7353 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2613,(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u76 Z525 76),Z6404,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u43 Z1773 43),Z7820,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R Z784 u12 12),Z6652,(R Z784 u12 12),(R Z784 u12 12)⟩,(R u121 Z2119 121),Z3351,Z5616⟩,⟨⟨Z1127,(R Z6942 u80 80),Z1127,Z1127⟩,(R u62 Z2351 62),Z3718,Z5996⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6244,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1603 u93 93),(R (R (R Z7486 u52 52) u80 80) u116 116),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u53 Z2735 53),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6460,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,Z1833,(R u121 Z3048 121),(R (R Z5432 u38 38) u102 102)⟩,⟨⟨(R u20 Z868 20),(R (R Z6702 u52 52) u116 116),(R u20 Z868 20),(R u20 Z868 20)⟩,Z2185,Z3415,Z5707⟩,⟨⟨(R u71 Z1165 71),(R Z7058 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u43 Z2407 43),Z3823,Z6038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6102,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z7168 u52 52) u116 116),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2472,Z3880⟩,⟨⟨(R u71 Z366 71),(R Z6314 u80 80),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u1 Z1672 1),(R (R Z7671 u52 52) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u120 Z2908 120),Z5291⟩,⟨⟨Z696,(R Z6538 u28 28),Z696,Z696⟩,(R u7 Z1981 7),(R u126 Z3199 126),Z5481⟩,⟨⟨(R u20 Z973 20),(R (R Z6854 u52 52) u116 116),(R u20 Z973 20),(R u20 Z973 20)⟩,Z2256,Z3550,Z5782⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6160,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1391,(R (R (R Z7285 u52 52) u104 104) u116 116),Z1391,Z1391⟩,(R u121 Z2548 121),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R u76 Z467 76),(R Z6362 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1752,Z7779,Z1752,Z1752⟩,(R u121 Z2956 121),(R (R Z5355 u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),Z6588,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z2051 u38 38) u56 56),(R Z3259 u128 128),Z5596⟩,⟨⟨(R Z1098 u30 30),Z6923,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2306,Z3663,Z5968⟩⟩,⟨⟨⟨Z247,(R Z6214 u104 104),Z247,Z247⟩,⟨(R u29 Z1557 29),(R (R Z7393 u52 52) u116 116),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R Z2637 u52 52),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨(R u76 Z575 76),Z6416,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z7830 u52 52) u116 116),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R u57 Z3019 57),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R Z6666 u52 52) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2136,Z3359,Z5642⟩,⟨⟨(R u7 Z1135 7),(R (R Z6980 u52 52) u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u62 Z2364 62),Z3754,(R Z6012 u104 104)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6256 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1614,(R (R Z7510 u52 52) u116 116),Z1614,Z1614⟩,Z2772,Z5210⟩,⟨⟨(R Z621 u5 5),Z6478,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1848,Z3071,Z5437⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6713,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u43 Z2194 43),Z3427,(R (R Z5716 u38 38) u102 102)⟩,⟨⟨(R u71 Z1172 71),(R Z7063 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2430,Z3854,Z6046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6114,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1368,(R (R Z7186 u52 52) u116 116),Z1368,Z1368⟩,(R (R Z2503 u80 80) u128 128),Z3886⟩,⟨⟨(R u1 Z398 1),(R Z6328 u80 80),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),(R (R Z7728 u52 52) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z702 u80 80),(R Z6548 u28 28),(R Z702 u80 80),(R Z702 u80 80)⟩,(R u7 Z1990 7),(R u126 Z3207 126),Z5489⟩,⟨⟨(R u53 Z1027 53),(R (R Z6879 u52 52) u116 116),(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u76 Z2281 76),Z3613,Z5830⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6176 u80 80),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u76 Z1439 76),(R Z7294 u80 80),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2586 u52 52),Z4953⟩,⟨⟨(R u76 Z479 76),Z6378,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1759 u102 102),(R (R (R Z7789 u52 52) u104 104) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2960 121),(R (R Z5362 u26 26) u90 90)⟩,⟨⟨(R u71 Z748 71),Z6600,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z2055 u56 56),Z3318,(R (R Z5601 u38 38) u102 102)⟩,⟨⟨Z1108,Z6928,Z1108,Z1108⟩,Z2334,Z3692,Z5978⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z6224,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1586,(R (R (R (R Z7451 u28 28) u52 52) u80 80) u116 116),Z1586,Z1586⟩,Z2657,Z5019⟩,⟨⟨(R u76 Z582 76),Z6434,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1819,(R (R (R Z7844 u52 52) u104 104) u116 116),Z1819,Z1819⟩,(R u57 Z3029 57),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z6678 u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2162,Z3376,(R (R Z5655 u38 38) u102 102)⟩,⟨⟨(R u7 Z1143 7),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u126 Z2384 126),Z3776,Z6020⟩⟩,⟨⟨⟨Z334,Z6278,Z334,Z334⟩,⟨Z1633,(R (R (R Z7559 u52 52) u104 104) u116 116),Z1633,Z1633⟩,(R u126 (R u120 Z2809 120) 126),Z5220⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z6488 u52 52) u116 116),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R (R Z1867 u104 104) u116 116),(R (R (R Z3097 u28 28) u52 52) u64 64),Z5453⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6732,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u43 Z2210 43),Z3445,(R (R Z5730 u38 38) u102 102)⟩,⟨⟨(R u20 Z1193 20),(R (R Z7072 u28 28) u80 80),(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2441,Z3861,(R Z6062 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6128,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1373,(R (R Z7246 u52 52) u116 116),Z1373,Z1373⟩,Z2507,Z4930⟩,⟨⟨(R u65 Z422 65),(R Z6336 u80 80),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1704 65),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u57 Z2948 57) u61 61),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z6558 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1996 7),Z3230,Z5498⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z6891 u28 28),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,Z2285,Z3619,Z5874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6184,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z7300 u80 80),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R Z2608 u116 116),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z493,Z6390,Z493,Z493⟩,⟨(R Z1763 u102 102),(R (R Z7801 u52 52) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2964 121),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z774,(R Z6636 u104 104),Z774,Z774⟩,(R u57 Z2089 57),Z3324,(R (R Z5607 u38 38) u102 102)⟩,⟨⟨Z1115,(R Z6937 u80 80),Z1115,Z1115⟩,Z2345,Z3710,Z5988⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6234 u80 80),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1598,(R (R (R Z7472 u52 52) u80 80) u116 116),Z1598,Z1598⟩,(R Z2662 u116 116),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨(R u76 Z592 76),Z6448,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1825,(R u57 Z3033 57),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6688 u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2173,Z3385,Z5670⟩,⟨⟨(R u7 Z1149 7),(R (R Z7032 u52 52) u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2396 u102 102),Z3787,Z6030⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6294 u80 80),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1654 u128 128),(R (R (R Z7595 u28 28) u52 52) u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u53 Z2836 53),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6512,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u53 Z1885 53),(R Z3120 u128 128),(R (R Z5458 u38 38) u102 102)⟩,⟨⟨(R Z943 u3 3),(R Z6764 u80 80),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u43 Z2243 43),Z3472,(R (R Z5745 u38 38) u102 102)⟩,⟨⟨(R u120 Z1223 120),(R (R Z7077 u80 80) u104 104),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2450 u107 107),Z3866,Z6078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6090,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z7156 u52 52) u116 116),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,Z2461,Z3876⟩,⟨⟨(R u7 Z344 7),(R Z6308 u80 80),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1659,(R (R Z7641 u52 52) u116 116),Z1659,Z1659⟩,(R u120 Z2859 120),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨Z663,Z6532,Z663,Z663⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z5468⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z6816 u52 52) u116 116),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u43 Z2250 43),Z3509,Z5772⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6148,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1384,(R (R Z7263 u52 52) u116 116),Z1384,Z1384⟩,(R u121 Z2541 121),(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z436,Z6352,Z436,Z436⟩,⟨Z1740,(R (R (R Z7766 u28 28) u52 52) u116 116),Z1740,Z1740⟩,(R u121 Z2953 121),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R u7 Z720 7),Z6580,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u71 Z2021 71),Z3254,Z5588⟩,⟨⟨Z1079,Z6918,Z1079,Z1079⟩,Z2295,Z3647,Z5962⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6200,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7358 u28 28),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,Z2632,(R (R Z5004 u38 38) u102 102)⟩,⟨⟨Z531,Z6408,Z531,Z531⟩,⟨(R Z1788 u3 3),(R (R Z7821 u52 52) u116 116),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z811,(R Z6656 u104 104),Z811,Z811⟩,(R u121 Z2126 121),Z3352,Z5631⟩,⟨⟨Z1128,(R (R (R Z6944 u52 52) u80 80) u116 116),Z1128,Z1128⟩,(R u62 Z2354 62),Z3722,Z6002⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6248,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1604,Z7494,Z1604,Z1604⟩,(R u53 Z2738 53),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6468,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,Z1836,(R u121 Z3055 121),Z5433⟩,⟨⟨(R u20 Z877 20),(R (R Z6704 u52 52) u116 116),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2186,Z3422,(R (R Z5709 u38 38) u102 102)⟩,⟨⟨(R u71 Z1167 71),Z7059,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u43 Z2413 43),Z3830,Z6040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6104,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1341,(R (R Z7170 u52 52) u116 116),Z1341,Z1341⟩,(R Z2475 u64 64),Z3881⟩,⟨⟨Z387,(R Z6316 u80 80),Z387,Z387⟩,⟨(R u65 Z1689 65),(R (R Z7683 u52 52) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z5292⟩,⟨⟨(R Z699 u80 80),(R Z6542 u28 28),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u7 Z1984 7),(R u126 Z3204 126),Z5486⟩,⟨⟨(R u20 Z976 20),(R (R Z6861 u52 52) u116 116),(R u20 Z976 20),(R u20 Z976 20)⟩,Z2259,Z3589,Z5788⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6162 u52 52) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,(R (R Z7288 u52 52) u116 116),Z1393,Z1393⟩,Z2560,(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R u76 Z470 76),(R Z6364 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1753,(R (R Z7780 u52 52) u116 116),Z1753,Z1753⟩,(R u121 Z2957 121),(R (R Z5356 u26 26) u90 90)⟩,⟨⟨(R u71 Z742 71),Z6592,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z2052 u38 38),(R Z3260 u128 128),Z5597⟩,⟨⟨Z1103,Z6924,Z1103,Z1103⟩,Z2310,Z3689,(R Z5970 u80 80)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6216 u104 104),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1560,(R (R (R Z7409 u52 52) u80 80) u116 116),Z1560,Z1560⟩,Z2651,(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u76 Z576 76),Z6424,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z7832 u52 52) u116 116),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R u57 Z3020 57),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨(R u65 Z840 65),(R (R Z6668 u52 52) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2151,Z3372,Z5646⟩,⟨⟨(R u7 Z1137 7),(R (R Z6990 u52 52) u116 116),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u62 Z2367 62),Z3760,Z6014⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6260,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7518,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z5211 u38 38) u102 102)⟩,⟨⟨Z626,Z6480,Z626,Z626⟩,Z1853,(R (R Z3092 u52 52) u64 64),Z5438⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6715,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u43 Z2196 43),Z3430,(R (R Z5725 u38 38) u102 102)⟩,⟨⟨(R u71 Z1174 71),Z7064,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2431,Z3858,Z6050⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6118,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1369,(R Z7193 u80 80),Z1369,Z1369⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u65 Z415 65),(R (R Z6330 u80 80) u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u65 Z1698 65),(R Z7737 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R Z704 u80 80),(R (R Z6550 u28 28) u104 104),(R Z704 u80 80),(R Z704 u80 80)⟩,(R u7 Z1992 7),(R u126 Z3208 126),Z5492⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R (R Z6881 u52 52) u116 116),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,Z2282,Z3614,Z5845⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6178,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z7297 u28 28) u80 80),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2596,Z4954⟩,⟨⟨(R u76 Z481 76),Z6380,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1760 u102 102),Z7791,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2961 121),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u71 Z749 71),(R (R Z6622 u52 52) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z2056 u38 38) u56 56),Z3319,(R (R Z5602 u38 38) u102 102)⟩,⟨⟨Z1110,(R Z6932 u80 80),Z1110,Z1110⟩,Z2336,Z3696,Z5980⟩⟩,⟨⟨⟨Z287,(R (R Z6226 u52 52) u116 116),Z287,Z287⟩,⟨Z1588,(R (R Z7456 u80 80) u104 104),Z1588,Z1588⟩,Z2658,Z5029⟩,⟨⟨(R u76 Z586 76),Z6438,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1820,(R (R (R Z7846 u52 52) u104 104) u116 116),Z1820,Z1820⟩,(R u57 (R u43 Z3030 43) 57),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),(R Z6680 u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2164,Z3380,(R (R Z5661 u38 38) u102 102)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7020 u52 52) u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u126 Z2386 126),Z3778,(R (R Z6022 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6284,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1634,(R (R Z7564 u52 52) u116 116),Z1634,Z1634⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R Z647 u69 69),Z6492,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1869 u104 104) u116 116),Z3107,(R (R Z5454 u38 38) u102 102)⟩,⟨⟨Z917,(R Z6733 u80 80),Z917,Z917⟩,(R u43 Z2212 43),Z3469,(R (R Z5731 u38 38) u102 102)⟩,⟨⟨(R Z1206 u56 56),(R Z7073 u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2443,Z3862,(R Z6064 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6130 u28 28),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1375,(R (R (R Z7255 u28 28) u52 52) u116 116),Z1375,Z1375⟩,(R u57 Z2509 57),Z4932⟩,⟨⟨(R u65 Z424 65),(R Z6338 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1712,(R Z7755 u28 28),Z1712,Z1712⟩,(R u121 Z2949 121),(R (R Z5340 u26 26) u90 90)⟩,⟨⟨(R u7 Z713 7),(R Z6560 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1997 7),Z3231,Z5501⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6892,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u76 Z2286 76),Z3620,Z5954⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6188,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z7302 u80 80) u104 104),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R Z2610 u116 116),Z4989⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6392,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1764 u102 102),(R (R (R Z7810 u52 52) u104 104) u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z779 u12 12),Z6644,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u57 (R u43 Z2095 43) 57),Z3326,Z5610⟩,⟨⟨Z1116,(R Z6938 u80 80),Z1116,Z1116⟩,Z2346,Z3712,(R Z5990 u28 28)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6236 u80 80),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R Z1600 u93 93),(R (R (R Z7477 u52 52) u80 80) u116 116),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R Z2663 u116 116),(R (R Z5196 u26 26) u90 90)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6452,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z1827,(R u57 (R u43 Z3034 43) 57),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R u65 Z856 65),Z6690,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2177,Z3386,Z5671⟩,⟨⟨(R u71 Z1158 71),(R (R Z7034 u52 52) u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2401,Z3789,Z6032⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z6296 u80 80),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z7603 u52 52) u116 116),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u53 Z2837 53),(R (R Z5258 u38 38) u102 102)⟩,⟨⟨Z652,(R Z6516 u104 104),Z652,Z652⟩,(R u53 Z1888 53),(R (R Z3123 u116 116) u128 128),(R (R Z5459 u38 38) u102 102)⟩,⟨⟨Z958,(R (R (R Z6791 u52 52) u80 80) u116 116),Z958,Z958⟩,(R u43 Z2244 43),Z3475,(R (R Z5746 u38 38) u102 102)⟩,⟨⟨(R u120 Z1224 120),(R Z7078 u80 80),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2452 u107 107),Z3868,Z6080⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19735 ok19735)
