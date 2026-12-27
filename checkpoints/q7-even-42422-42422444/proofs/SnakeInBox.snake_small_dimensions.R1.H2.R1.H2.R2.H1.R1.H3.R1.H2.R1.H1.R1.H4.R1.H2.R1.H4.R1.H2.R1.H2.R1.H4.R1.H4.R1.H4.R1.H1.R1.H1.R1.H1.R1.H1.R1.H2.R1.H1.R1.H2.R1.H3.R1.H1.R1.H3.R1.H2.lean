import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s15584 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 1044936279357980704) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129757137707210) (lf 3391773) (lf 864785692227010604)) (node (lf 120958896832669) (lf 140202833862815) (lf 3277151) (lf 1144016568389894202)) (node (lf 7449600047) (lf 1957999) (lf 94561624227851) (lf 136354877866086)) (node (lf 140200686117051) (lf 9187586568371679461560) (lf 10469212184) (lf 999903577189629964))) (node (node (node (lf 13825851550) (lf 891813892429758502) (lf 13825851550) (lf 13825851550)) (lf 16040714443) (lf 3506485) (lf 136350985551916)) (node (lf 87045020344130017658339344) (lf 9445746397716005191840) (lf 3359091) (lf 123158187999296)) (node (lf 532529) (lf 7047094321) (lf 5771804683) (lf 134705745166440)) (node (lf 106115691389089) (lf 1810621) (lf 1035940071326973976) (lf 101165807435796))) (node (node (node (lf 47832447000599) (lf 1044936280431722544) (lf 47832447000599) (lf 47832447000599)) (lf 47834326425623) (lf 3473729) (lf 13690830902)) (node (lf 15436464295) (lf 131407277777063) (lf 3441021) (lf 119852807929940)) (node (lf 11437512784544503578662) (lf 2023651) (lf 1008911876090232843) (lf 855768595756695564)) (node (lf 178125984538690) (lf 1153061708313116862) (lf 1144037459110920216) (lf 118760006991892))) (node (node (node (lf 119859250970779) (lf 999913478834339920) (lf 119859250970779) (lf 119859250970779)) (lf 15101305051) (lf 3539277) (lf 1144034160575987766)) (node (lf 26941055131661) (lf 15906463915) (lf 5771558923) (lf 1035951066443415638)) (node (lf 846779546229620890) (lf 7986798647) (lf 139646433148939) (lf 936842186350477324)) (node (lf 1663051) (lf 3547567) (lf 1035913683047972892) (lf 1071947978161569814)))) (node (node (node (node (lf 106507) (lf 118758664650788) (lf 106507) (lf 106507)) (lf 5436465223) (lf 3522845) (lf 9371810775139363586092)) (node (lf 6375596055) (lf 1008928926708908190) (lf 3440993) (lf 8486484160886587736122)) (node (lf 16040468655) (lf 16040911055) (lf 94563637493771) (lf 130850138996748)) (node (lf 864796144299262110) (lf 1007675) (lf 11543085080) (lf 999913472794427404))) (node (node (node (lf 5436088337) (lf 999900283486847014) (lf 5436088337) (lf 5436088337)) (lf 1712209) (lf 3424567) (lf 12482723894)) (node (lf 105563922088092) (lf 1859683) (lf 3375481) (lf 9372062987713613070400)) (node (lf 105564995961004) (lf 1657384043480219696) (lf 139646432886795) (lf 93461307097100)) (node (lf 106115557171361) (lf 14093884496544902529118) (lf 688152) (lf 101166210138132))) (node (node (node (lf 18143619768341) (lf 1044953872617766960) (lf 18143619768341) (lf 18143619768341)) (lf 16711950553) (lf 3178821) (lf 119852807913526)) (node (lf 3288653861) (lf 8781695141208057757862) (lf 3359103) (lf 14630469716)) (node (lf 16644571321) (lf 1859763) (lf 981896874993221643) (lf 999883785980035084)) (node (lf 12027736546106338197510) (lf 17249067201) (lf 1144040757645852696) (lf 118760543928340))) (node (node (node (lf 18143888187405) (lf 127557845844072) (lf 18143888187405) (lf 18143888187405)) (lf 15101304989) (lf 3424597) (lf 15435874358)) (node (lf 11068532859376786292748) (lf 130857723248842) (lf 136347495104523) (lf 17046683734)) (node (lf 12953559213) (lf 17114783975) (lf 1117012562409111563) (lf 101166881308684)) (node (lf 14698537163) (lf 3244301) (lf 8265123215508996046876) (lf 127555697704982)))) (node (node (node (node (lf 42334217805837) (lf 14497021988) (lf 42334217805837) (lf 42334217805837)) (lf 7449731143) (lf 3391789) (lf 981879282807242796)) (node (lf 12819095707) (lf 53332689952801) (lf 3309923) (lf 136351925076026)) (node (lf 12819226791) (lf 140203773452463) (lf 11543085063) (lf 909811795379175450)) (node (lf 1144019871287591070) (lf 2105581) (lf 442392) (lf 1071978764487606284))) (node (node (node (lf 5704425491) (lf 999917875672891430) (lf 5704425491) (lf 5704425491)) (lf 15101206735) (lf 3440955) (lf 918839882200645686)) (node (lf 2617548835) (lf 1892579) (lf 3473785) (lf 1008918473160179788)) (node (lf 450611) (lf 1007699) (lf 102260353220619) (lf 114354578161676)) (node (lf 9445602264933595545776) (lf 141304358887615) (lf 123151745466392) (lf 118758396182548))) (node (node (node (lf 50031738724379) (lf 111063023042628) (lf 50031738724379) (lf 50031738724379)) (lf 12765696389844703002650) (lf 3211591) (lf 119852807929910)) (node (lf 1333122667527847972) (lf 8121032807) (lf 3506559) (lf 16643981396)) (node (lf 11585104751532957909018) (lf 8523817079) (lf 5772050443) (lf 1071944679626637324)) (node (lf 15638077639) (lf 1157564758855778496) (lf 837755298235498524) (lf 122060286967828))) (node (node (node (lf 1279039888305586188) (lf 1071984267011932264) (lf 1279039888305586188) (lf 1279039888305586188)) (lf 69825498701915) (lf 3424599) (lf 1144050653250650166)) (node (lf 1062952877965025450) (lf 130857051963562) (lf 864776894657298443) (lf 126458467762266)) (node (lf 35738356244535) (lf 25233924214) (lf 1144037459110920203) (lf 1044931877552914444)) (node (lf 44535388921869) (lf 3260687) (lf 126454307012636) (lf 828753601236353050)))) (node (node (node (node (lf 81605370723245044590002182) (lf 118760543928356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 14966989007) (lf 3375413) (lf 1035922479141011500)) (node (lf 35736342732825) (lf 123710025212113) (lf 3408241) (lf 112163071557696)) (node (lf 401455) (lf 7449944145) (lf 102258474139659) (lf 909820591472197674)) (node (lf 175926223028256) (lf 2007261) (lf 12482723864) (lf 12348211220))) (node (node (node (lf 5704491029) (lf 8191210146121038413866) (lf 5704491029) (lf 5704491029)) (lf 6107603027) (lf 3350935) (lf 1116998268757737526)) (node (lf 6912532515) (lf 57731273252903) (lf 3219847) (lf 123158993305676)) (node (lf 20669939748) (lf 2023669) (lf 918839882200645643) (lf 104457765568524)) (node (lf 9445602263833815416992) (lf 140203773386943) (lf 1008926169741606936) (lf 114361557975060))) (node (node (node (lf 120409073885339) (lf 1044943977549987910) (lf 120409073885339) (lf 120409073885339)) (lf 999920078253867210) (lf 3391821) (lf 139646433148982)) (node (lf 12550774955) (lf 16712016103) (lf 102258473893899) (lf 14630469718)) (node (lf 105015911211163) (lf 8523800679) (lf 139646433132555) (lf 792726996127137804)) (node (lf 1777873) (lf 3293443) (lf 112160655638556) (lf 14495809558))) (node (node (node (lf 120957017759898) (lf 1044953874765250640) (lf 120957017759898) (lf 120957017759898)) (lf 123710025195727) (lf 3440987) (lf 918836584202731578)) (node (lf 129754989985965) (lf 7315497005) (lf 981870486713761803) (lf 126458870415456)) (node (lf 69823216705591) (lf 136904835801273) (lf 774704900767711256) (lf 114361557975052)) (node (lf 1062970472298815690) (lf 3326231) (lf 981879282806997036) (lf 828753601639006240))))) (node (node (node (node (node (lf 188423) (lf 999917875270238240) (lf 188423) (lf 188423)) (lf 129757137731789) (lf 3440925) (lf 105564659515436)) (node (lf 2214846491) (lf 140202699612367) (lf 3318163) (lf 12482953274)) (node (lf 11879702699) (lf 8523735143) (lf 837764092583575563) (lf 139653412798566)) (node (lf 140200686117039) (lf 9445854496202495295672) (lf 1035913683047514136) (lf 999907975236206604))) (node (node (node (lf 3288473613) (lf 909828290939273254) (lf 3288473613) (lf 3288473613)) (lf 14966972615) (lf 3522869) (lf 139649520484396)) (node (lf 106113677910173) (lf 9445746397716005126304) (lf 3391859) (lf 136352327729216)) (node (lf 106114751783085) (lf 1657385143260479568) (lf 119852807667723) (lf 118761215451216)) (node (lf 106115691323553) (lf 1153055660864929980) (lf 1144026463994478616) (lf 118757993480212))) (node (node (node (lf 47832447049751) (lf 7453340386469849055280) (lf 47832447049751) (lf 47832447049751)) (lf 52232641372183) (lf 3506497) (lf 1035940071326974006)) (node (lf 1884327) (lf 131407143297191) (lf 3473789) (lf 704596)) (node (lf 11437512784544503578646) (lf 2023635) (lf 12885426187) (lf 909811792090447884)) (node (lf 1630279) (lf 1148553160883421374) (lf 15435874328) (lf 111055641018388))) (node (node (node (lf 1286173) (lf 1044949475108126800) (lf 1286173) (lf 1286173)) (lf 14832853197) (lf 3178833) (lf 15033172022)) (node (lf 24741897609229) (lf 16040878251) (lf 119852807421963) (lf 1144037459110920278)) (node (lf 12953559227) (lf 7986667575) (lf 1008926169741606919) (lf 118758664650764)) (node (lf 12175202411205714526218) (lf 3383707) (lf 1144000075715477532) (lf 118759067353110)))) (node (node (node (node (lf 221195) (lf 101166881308708) (lf 221195) (lf 221195)) (lf 7449747535) (lf 3178785) (lf 8265060173910305767468)) (node (lf 10805829787) (lf 1144037465621479582) (lf 3473761) (lf 9150566947541339553850)) (node (lf 11745452199) (lf 16040911023) (lf 94563771711499) (lf 87969184874516)) (node (lf 1144019871287689390) (lf 1007725) (lf 112155286749208) (lf 1071971067906097164))) (node (node (node (lf 5436219409) (lf 1044936279760633894) (lf 5436219409) (lf 5436219409)) (lf 6510223437) (lf 3522871) (lf 1035930175722176566)) (node (lf 123156108132508) (lf 6913024067) (lf 3408249) (lf 13690896460)) (node (lf 12886352046) (lf 1007735) (lf 864793387331960843) (lf 96760244633612)) (node (lf 106115288670369) (lf 14093884496544902529086) (lf 126450682986520) (lf 91264028819476))) (node (node (node (lf 1261025489527685140) (lf 1071975470382039088) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16644833497) (lf 3195205) (lf 688182)) (node (lf 7046750245) (lf 9076870068535266164902) (lf 3383707) (lf 1117012562409111636)) (node (lf 2031801) (lf 1728691) (lf 13690830855) (lf 1044919782924828684)) (node (lf 15503843527) (lf 17249018081) (lf 774704903452196892) (lf 1044943972181000212))) (node (node (node (lf 10477894764999764770828) (lf 130856380727406) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 14832738461) (lf 3490133) (lf 16643981366)) (node (lf 11068532857727317475340) (lf 130857723248810) (lf 774704900767711243) (lf 1144040757645852758)) (node (lf 12953559197) (lf 2039929) (lf 1144034160575987723) (lf 936845484885409804)) (node (lf 119860593524939) (lf 3162383) (lf 119857237147676) (lf 130854232637462)))) (node (node (node (node (lf 9887652997286160605194) (lf 122058139484196) (lf 9887652997286160605194) (lf 9887652997286160605194)) (lf 7449862223) (lf 3457325) (lf 11543412780)) (node (lf 14966579355) (lf 193520556818512) (lf 3211631) (lf 139650460008506)) (node (lf 16040452263) (lf 1144045712428351662) (lf 11543085067) (lf 16443179044)) (node (lf 1144019321196232862) (lf 2105565) (lf 126450682740760) (lf 1071984262045827084))) (node (node (node (lf 1946361877) (lf 1044953871946678310) (lf 1946361877) (lf 1946361877)) (lf 15101206733) (lf 3473723) (lf 981890277923356726)) (node (lf 303139) (lf 1892455) (lf 3506553) (lf 13690912844)) (node (lf 483379) (lf 1007667) (lf 12482723847) (lf 14495678476)) (node (lf 9445602264933595545760) (lf 140204310388959) (lf 704536) (lf 118759067353108))) (node (node (node (lf 85231410240267290920763402) (lf 114361557975108) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12765696389844702937114) (lf 3227975) (lf 123151745466422)) (node (lf 1400875) (lf 860263) (lf 3539327) (lf 17046683732)) (node (lf 11585104751532957843482) (lf 8121147495) (lf 119852807913483) (lf 14495809548)) (node (lf 1712327) (lf 3162371) (lf 102265050841116) (lf 130856380121108))) (node (node (node (lf 103914654638235) (lf 118761215098948) (lf 103914654638235) (lf 103914654638235)) (lf 69825498701911) (lf 3490135) (lf 105565599039546)) (node (lf 129754184655018) (lf 1941613) (lf 918820090991050763) (lf 136354072559706)) (node (lf 69823350956091) (lf 25233924200) (lf 15435874315) (lf 1071953475719790604)) (node (lf 42336231399437) (lf 3293455) (lf 136349911810076) (lf 7453277323980437848090)))) (node (node (node (node (lf 1433759) (lf 122060286967844) (lf 1433759) (lf 1433759)) (lf 16040730831) (lf 3391797) (lf 119858310889516)) (node (lf 53328528777241) (lf 123710025179297) (lf 3457393) (lf 12885590080)) (node (lf 4362477613) (lf 7449944113) (lf 105557411676171) (lf 134702523875376)) (node (lf 175926222913568) (lf 2007229) (lf 12885426200) (lf 108856348950548))) (node (node (node (lf 10182981046451145187346) (lf 7674755355251759988778) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 6107619411) (lf 3375425) (lf 112155823800374)) (node (lf 6912598055) (lf 61029808365639) (lf 3375485) (lf 126457528238156)) (node (lf 20669939732) (lf 2007267) (lf 105558753935371) (lf 765696601867108364)) (node (lf 4765294659) (lf 1153061708850118878) (lf 14630469656) (lf 122058139484180))) (node (node (node (lf 120409073901723) (lf 1071965575314260038) (lf 120409073901723) (lf 120409073901723)) (lf 999920078253867162) (lf 3440973) (lf 1008926169741606966)) (node (lf 102266259734699) (lf 16644907238) (lf 105557411430411) (lf 1035947767908483158)) (node (lf 855787295844221098) (lf 8523800663) (lf 119852807929867) (lf 855777391849848844)) (node (lf 1908945) (lf 3449251) (lf 85767679016988) (lf 101166210138134))) (node (node (node (lf 990895282853224602) (lf 1071975472529522768) (lf 990895282853224602) (lf 990895282853224602)) (lf 140202833862875) (lf 3473755) (lf 112162668904506)) (node (lf 7449485359) (lf 1941709) (lf 1008892084880637963) (lf 136354475212896)) (node (lf 69823216672799) (lf 9445854497302812360920) (lf 837755296490422296) (lf 127555697704972)) (node (lf 120960239378634) (lf 3408153) (lf 11543167020) (lf 972868789714862112))))) (node (node (node (node (node (lf 319495) (lf 101166210138148) (lf 319495) (lf 319495)) (lf 1695823) (lf 3473693) (lf 8486367059599694495788)) (node (lf 2214846487) (lf 140202699612319) (lf 3375457) (lf 1144016568389910586)) (node (lf 11879702695) (lf 13503584176538181550126) (lf 864785690750451723) (lf 139654620758136)) (node (lf 140200686117023) (lf 1040507) (lf 1144000075715018776) (lf 999910174259494924))) (node (node (node (lf 5435957261) (lf 936849888703545382) (lf 5435957261) (lf 5435957261)) (lf 16040714439) (lf 3359031) (lf 102260353220662)) (node (lf 123708011454623) (lf 9445746397715736690848) (lf 3424627) (lf 139650862661696)) (node (lf 105564995961004) (lf 1657385143260479536) (lf 123151745204235) (lf 2416082956)) (node (lf 141300197744801) (lf 2089087) (lf 5772050456) (lf 12348325908))) (node (node (node (lf 84022336846697872777953286) (lf 972891880533131312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12618104422856248672326) (lf 3522881) (lf 1144026463994478646)) (node (lf 15436464295) (lf 9076870068535266394310) (lf 3506557) (lf 126450683002964)) (node (lf 11437512780695877238806) (lf 2023603) (lf 1144019866924613643) (lf 936833390257324044)) (node (lf 56630687883331) (lf 17249067257) (lf 16643981336) (lf 114354578554900))) (node (node (node (lf 18143888236565) (lf 1071971072872398928) (lf 18143888236565) (lf 18143888236565)) (lf 14832853149) (lf 3375445) (lf 1035951066443415606)) (node (lf 26941055082509) (lf 16040681643) (lf 123151744958475) (lf 15435874390)) (node (lf 12685107373) (lf 17114800375) (lf 1008926169741606923) (lf 999892582073188364)) (node (lf 120410416455883) (lf 3178765) (lf 981870486714236956) (lf 114361557975062)))) (node (node (node (node (lf 352267) (lf 118759067353124) (lf 352267) (lf 352267)) (lf 5302214727) (lf 3457321) (lf 112161729380396)) (node (lf 12819112095) (lf 1144037465621381278) (lf 3490145) (lf 123157785346106)) (node (lf 12819226795) (lf 17114718415) (lf 981879282806915083) (lf 16443179028)) (node (lf 1144019871287689374) (lf 25502367852) (lf 5771804696) (lf 130856380121100))) (node (node (node (lf 1543675923) (lf 1071957877524906022) (lf 1543675923) (lf 1543675923)) (lf 12396644407632502292496) (lf 3359035) (lf 1116994970222805046)) (node (lf 123158188531870) (lf 6913024035) (lf 3424633) (lf 1035940071327039564)) (node (lf 12886352044) (lf 974931) (lf 918836583665713163) (lf 4563566604)) (node (lf 141300197630113) (lf 14093884496544902398014) (lf 139646433132568) (lf 891803990382395412))) (node (node (node (lf 153933775577108) (lf 118760007991358) (lf 153933775577108) (lf 153933775577108)) (lf 1794139) (lf 3227973) (lf 126450682986550)) (node (lf 7046832167) (lf 9076870067985174806694) (lf 3408255) (lf 15033172052)) (node (lf 1531963) (lf 2040053) (lf 13690830859) (lf 1071941381091704844)) (node (lf 15436726471) (lf 17249018049) (lf 94568469331996) (lf 936859778536783892))) (node (node (node (lf 1279039888305635340) (lf 1044957171689521246) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 1826911) (lf 3539285) (lf 17046683702)) (node (lf 11068532859376786243596) (lf 130857723052202) (lf 85765531074571) (lf 123159932829786)) (node (lf 12684992669) (lf 206716307161192) (lf 15033171979) (lf 118759067353100)) (node (lf 1679437) (lf 3211535) (lf 9150566931048665137180) (lf 118761215098902)))) (node (node (node (node (lf 9887797112474236461066) (lf 127555697704996) (lf 9887797112474236461066) (lf 9887797112474236461066)) (lf 14027448523) (lf 3506477) (lf 981879282807259180)) (node (lf 14966841503) (lf 193520556818464) (lf 3285391) (lf 9371981919621785370682)) (node (lf 16040583343) (lf 7449976937) (lf 1116987273641295883) (lf 16443441188)) (node (lf 1581121) (lf 2105533) (lf 139646432886808) (lf 91262015422484))) (node (node (node (lf 46731190542357) (lf 972874287944171562) (lf 46731190542357) (lf 46731190542357)) (lf 123159329751244) (lf 3506491) (lf 12885426230)) (node (lf 368677) (lf 61029942616135) (lf 3539321) (lf 1035940071327055948)) (node (lf 3959873587) (lf 679987) (lf 12482723851) (lf 127550328307724)) (node (lf 9445602264933595480224) (lf 140204310388927) (lf 126450683002904) (lf 12348588052))) (node (node (node (lf 102815008792731) (lf 127555697705028) (lf 102815008792731) (lf 102815008792731)) (lf 12765696388194831515674) (lf 3342663) (lf 704566)) (node (lf 102816082665643) (lf 8121032807) (lf 85763786211339) (lf 1144040757645852756)) (node (lf 11585104749883086422042) (lf 8121147479) (lf 688139) (lf 101166210138124)) (node (lf 1777863) (lf 3195139) (lf 8043645193033766928412) (lf 1044957166320730132))) (node (node (node (lf 121506840682651) (lf 8781560015069509140550) (lf 121506840682651) (lf 121506840682651)) (lf 69825364451415) (lf 3359067) (lf 8486367067296275890234)) (node (lf 1062952877965025450) (lf 893005) (lf 85767544340491) (lf 139652607492186)) (node (lf 69823350956087) (lf 136905775325369) (lf 16643981323) (lf 12348588044)) (node (lf 44535388872717) (lf 3227925) (lf 139648446742556) (lf 8781559990880253329434)))) (node (node (node (node (lf 1695903) (lf 828759099599880230) (lf 1695903) (lf 1695903)) (lf 13893198023) (lf 3424565) (lf 123156845821996)) (node (lf 53330676293661) (lf 9445746397716005191888) (lf 3482023) (lf 12885606464)) (node (lf 401453) (lf 7449747505) (lf 112155286749195) (lf 101166881923120)) (node (lf 106115691421857) (lf 1941725) (lf 1008918473160097816) (lf 14495694868))) (node (node (node (lf 47830433718291) (lf 936849889374634032) (lf 47830433718291) (lf 47830433718291)) (lf 186922681647172) (lf 3408193) (lf 112155958018102)) (node (lf 6912663591) (lf 56631493189671) (lf 3391869) (lf 136353133035596)) (node (lf 20669825044) (lf 2007251) (lf 105558888153099) (lf 792718200033984524)) (node (lf 5033730115) (lf 1153061708850118846) (lf 15033171992) (lf 127555697704980))) (node (node (node (lf 102265185861787) (lf 936859785516154954) (lf 102265185861787) (lf 102265185861787)) (lf 999920078253801626) (lf 3457357) (lf 14630469686)) (node (lf 1417261) (lf 16040960203) (lf 112155286503435) (lf 1117012562409111638)) (node (lf 855787295844221082) (lf 8523800631) (lf 123151745466379) (lf 891806189405683724)) (node (lf 1908953) (lf 3482023) (lf 981870486714220572) (lf 118758396182550))) (node (node (node (lf 990895282853224602) (lf 1071984269159415912) (lf 990895282853224602) (lf 990895282853224602)) (lf 123710025195679) (lf 3490139) (lf 102260353433658)) (node (lf 4228243495) (lf 1941677) (lf 10469212171) (lf 139653010145376)) (node (lf 106115691405487) (lf 9445854497302812360888) (lf 85767678558232) (lf 891817184522125324)) (node (lf 129756332400842) (lf 3244315) (lf 102266124582956) (lf 972874287273082912))))) (node (node (node (node (node (lf 581639) (lf 118758396182564) (lf 581639) (lf 581639)) (lf 5436465227) (lf 3490077) (lf 9150449846254446313516)) (node (lf 6375612447) (lf 1144037465621479630) (lf 3408225) (lf 119859250413626)) (node (lf 12819243183) (lf 17114718439) (lf 918828887084204043) (lf 111058929401868)) (node (lf 140200551866543) (lf 1007707) (lf 94563637493784) (lf 118761215098892))) (node (node (node (lf 3288604689) (lf 118759605190694) (lf 3288604689) (lf 3288604689)) (lf 16040845519) (lf 3408183) (lf 981886979388424246)) (node (lf 123708011454621) (lf 9445746396616225063072) (lf 3252619) (lf 9371981922920320254016)) (node (lf 11879694508) (lf 1657385143260282928) (lf 442379) (lf 91262015406092)) (node (lf 106115557171377) (lf 69826438225983) (lf 119852807913496) (lf 14495809556))) (node (node (node (lf 84023517438318590189256710) (lf 999917876343980080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12618104422856248672278) (lf 3547567) (lf 5772050486)) (node (lf 15436464295) (lf 9076870068535266394278) (lf 3539325) (lf 139646433149012)) (node (lf 1573049) (lf 1859795) (lf 112155823800331) (lf 118757590777868)) (node (lf 12027664488512300269574) (lf 17249067233) (lf 17046683672) (lf 14496071700))) (node (node (node (lf 15944730714125) (lf 122060287705182) (lf 15944730714125) (lf 15944730714125)) (lf 15101305037) (lf 3391829) (lf 1144037459110920246)) (node (lf 11068262641749675245580) (lf 15235375275) (lf 196619) (lf 16643981398)) (node (lf 12685107357) (lf 16712130791) (lf 14630469643) (lf 1071950177184858124)) (node (lf 14698520779) (lf 3195149) (lf 10469687324) (lf 122058139484182)))) (node (node (node (node (lf 614411) (lf 114361557975076) (lf 614411) (lf 614411)) (lf 6375989319) (lf 3375405) (lf 94563772039212)) (node (lf 14966595743) (lf 1843297) (lf 3514795) (lf 126456320278586)) (node (lf 16040452267) (lf 17114718383) (lf 1008900880973791243) (lf 765696607303057434)) (node (lf 9371810785588751483038) (lf 2105589) (lf 123151745204248) (lf 1044957166320730124))) (node (node (node (lf 1812111379) (lf 972891879862042662) (lf 1812111379) (lf 1812111379)) (lf 14027448525) (lf 3391803) (lf 1144016568389681206)) (node (lf 123158188531868) (lf 1594330349826490402) (lf 3449251) (lf 1144026463994544204)) (node (lf 1466419) (lf 974899) (lf 102260219002891) (lf 111055640625164)) (node (lf 7121298999747529801888) (lf 141304358887647) (lf 119852807929880) (lf 936839987327189012))) (node (node (node (lf 1269787) (lf 1044939579503476798) (lf 1269787) (lf 1269787)) (lf 12765696389844703002698) (lf 3162439) (lf 139646433132598)) (node (lf 7046832165) (lf 1908841) (lf 3441023) (lf 15435874388)) (node (lf 11585104751532957909034) (lf 2023543) (lf 1144026463994478603) (lf 792721498568917004)) (node (lf 14564335815) (lf 17248821441) (lf 10469425180) (lf 118761215098900))) (node (node (node (lf 1279038238836817932) (lf 1071978769453793374) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 53332690034775) (lf 3359063) (lf 1144040757645852726)) (node (lf 103365905588394) (lf 129757540335786) (lf 837755296490422283) (lf 8486511200076538052698)) (node (lf 1564735) (lf 206716307161192) (lf 1117015860944044043) (lf 999895880608120844)) (node (lf 44535388921925) (lf 3244303) (lf 123155772080156) (lf 122060286967830)))) (node (node (node (node (lf 9887797121270329483274) (lf 118760006991908) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 14027448519) (lf 3522861) (lf 11543429164)) (node (lf 1318945) (lf 193520556703776) (lf 3309935) (lf 9372062984415078187066)) (node (lf 1450033) (lf 7449976913) (lf 1144008871808172043) (lf 134705744511012)) (node (lf 175926223028272) (lf 2007277) (lf 102260219002904) (lf 96760244650004))) (node (node (node (lf 5704458261) (lf 7453340383171314171946) (lf 5704458261) (lf 5704458261)) (lf 5839167571) (lf 3522875) (lf 1035933474257109046)) (node (lf 1368103) (lf 61029942616103) (lf 3187075) (lf 119860458373196)) (node (lf 3422855189) (lf 13651140118577370775602) (lf 1144016568389681163) (lf 93461307113484)) (node (lf 9445602264933327044768) (lf 140204310257855) (lf 139646433148952) (lf 108863999754260))) (node (node (node (lf 120407194837147) (lf 118760544862278) (lf 120407194837147) (lf 120407194837147)) (lf 122610245001371) (lf 3244363) (lf 136347495612470)) (node (lf 11745468587) (lf 991337) (lf 94560952975371) (lf 1008926169741606998)) (node (lf 94905178124557991190806554) (lf 8121147447) (lf 136347495596043) (lf 999890383049900044)) (node (lf 1908935) (lf 3227907) (lf 105563585773596) (lf 12348325910))) (node (node (node (lf 103364831715482) (lf 972891882009526342) (lf 103364831715482) (lf 103364831715482)) (lf 105784551419033653416149022) (lf 3391835) (lf 9150449853951027707962)) (node (lf 129754989961386) (lf 892973) (lf 85767678558219) (lf 9371981937213971415130)) (node (lf 69823350956063) (lf 141303956185305) (lf 17046683659) (lf 111063023042572)) (node (lf 12249124497688531386380) (lf 3211543) (lf 837764092583657516) (lf 101165807468576)))) (node (node (node (node (lf 1695919) (lf 101166210383910) (lf 1695919) (lf 1695919)) (lf 14966972619) (lf 3473717) (lf 126455380754476)) (node (lf 53330676293657) (lf 8302034753247350751392) (lf 3506545) (lf 119859653066816)) (node (lf 4362477613) (lf 7315726417) (lf 5637586955) (lf 16443441336)) (node (lf 106115691389105) (lf 1941693) (lf 13690830872) (lf 127550328324116))) (node (node (node (lf 47830836387863) (lf 118759605272624) (lf 47830836387863) (lf 47830836387863)) (lf 186922681647124) (lf 3440961) (lf 1008918473160097846)) (node (lf 1425575) (lf 61029808136231) (lf 3416479) (lf 139651667968076)) (node (lf 34638307581975) (lf 2007219) (lf 981890277923356683) (lf 101165404733452)) (node (lf 6644342851) (lf 1153061708849987774) (lf 1035951066443415576) (lf 130854232637460))) (node (node (node (lf 119857371906203) (lf 118761215950928) (lf 119857371906203) (lf 119857371906203)) (lf 990912328639266970) (lf 3490125) (lf 1117012562409111606)) (node (lf 26941055131685) (lf 16040960171) (lf 5637341195) (lf 15033172054)) (node (lf 855787295844155546) (lf 7986798679) (lf 704523) (lf 909820588183601164)) (node (lf 127557846040774) (lf 3514795) (lf 10469670940) (lf 1044926379994693654))) (node (node (lf 120958896808090) (lf 140202833862863) (lf 3539291) (lf 12482936890)) (node (lf 7449468967) (lf 15906480301) (lf 1144000075715018763) (lf 9371981940512506298464)) (node (lf 106115691405471) (lf 9445854497302812229816) (lf 981870486713761816) (lf 936853181466918924)) (node (lf 1062970472298815690) (lf 3375389) (lf 9371783753541599313964) (lf 936849888300892192))))))
set_option maxRecDepth 524288 in
private def p15584 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf341d1498d82e60e3421b815293170024006898985ee047c44780e8930f089c189498585ea08ac24e81f693070bf41d1498187b20f74194497f8262108c09c497d88d612824bdc271052908f611b8467047925e60b9815292ef0024006895292eb0bd449f497380b201fa4b8c4311186239245ac0d9116925be05381b2929f098c4a7496d84ca016412d496b86320ea24b4c27104a5259e259837092cb002c00789370472238423c496386a20dc24b0c10d031d257e04f829692bb08ac17a81f692b708a4149495985ea1282075c009001a03aa4abc16507452556486819892a7047c0744951807201ba4a7c1e704b1253626483fe929703641754949880610242568947871a0cac1b840eb816a03aa0aac389031a04cc2648154928b03640ad49438266055249fc00f001224fa4a0c90b06e124fe11581f6927b0edc0ae493b8016002404e806c9273025c0d94157826a05e40ab49378472095247cc10d02b223e249ac26304bd11461f3845092670ac4174493184d20202152c2ff04010a7e1528393053d005e01281f5002d237e04788de91fb086414648df82120082246c48d08f2093a455c2fb05dd22a646d819691470424093489f82fe0082265c107012a249225ec0950979131e18982b105dd13160dd81c68773089c1dc44c38446073225ec11511510ee61dc84bc802b07d400a44c18272106c25fc43d032d12f608a83128393025414440f383760722077c0f3073e03ba25cc2fb074503d617e80f4896f0e342228198876304541d88190895f0f1444f44a7894212962418292893b117c25043e580120f921f1c38507c502161a688aa808b02140224497871223f2248c38511bd123e1a688a284a70e1c129424f870e093a00bc009002d072600381c88027002400941e3801e078a0e3c007038d011e0018046802b002400a43a9870a0ea20a7c389029d09561c3825484a30e1c12841578712055a0aac38902a9054e1c4815282a30e240a843ab870a0eaa246c4af094911c62578470885312bc2144459897e1242223c4bf08b1104625f8410880312fc20043f5894e0fd21f5c4b707d5020e25b8082888b111c2224437888e10da211c4470845105e22384168813111c2044483891e123223ec48f08f911ce247847288d7123c235445f891e117a203c48f080d117624e845c866f132c19b42af89060aba24ac483092d120624a8480889712e4225438d898e0e32250c4c50719124625e838c87b3130c1c643d389820e3219bc4a1066d0abe24882ae80030f64000408387a60002029c08300a524661c38918875b0e141d648bb869a22ea1c1c34d07050e061a6838086f70d341bd437d869a0df21bfc34d06fd24be1e383a280a7002c017806500a5104e20f8079893a104a03bc079074201da496c2ff01e124ae14d8929811e0a320dbc8af051906be0db8395035d011601680490089249e049892487e3088c166401987e20062492c21900410f5e00083d707d10f961f280169247042409549218206008248fc1050041247600f8126923709bc34243d7894e0f5a251c01b024d0fae1f5801888ab12fc251833687db041c47c43d5800200641f683d4889b129c2264439887211521f2c3e50031246611d826f04a1245e00d812a922b046c0cd491382e6065a488c4cd085f12fc217490f820a04aa486c4ad087d0dbe1b7890b871a12ac25f84bc881b107c24e840c921308e447943df87be11aa483c35106dd24162668477897e11da481c121032d12b625784ac87e70fcc00c490188e6123c2684467897e119a472c133027510b60cb88e508590eb61ad8273075923fe099813891fb04d40bc815091f7086c01048f98122064a47bc01d003e064a264c4cb08590f9e25c83e687c70f8c1d6449b814e06e21f2c3eb096e0f921f7c01903920fbc229c4a708a5113e10a8020881712dc22743ed89720fb2050c0270142006420584b707d50f761ee849a8977222c1b6442b87560f8e26483e3031b12ec1c6418b831a006c0c543e187c210aa468c8d1085923d602080bd0fb923ce11f88f188d60dc41efc3df096523be04d829491db12ac20dc4bf083523ae11b823e91d3007c14648e7891a0f7c221819891cb0f8c21d48e3852a08dc24488e188d208fa46fc35d0759237604f819891b710ec212c4cb0849236605e882e91af0a4c46ac467097e121a469c385075923462658418915b04ec20ec38d115a1072467c0410285233609880bd02811296252833688d312bc23448cb86ca0ef223ac4cb08e9232605382a687b70f6c2148142918f1194237c4cb08dd231620188c3895e1072460c3630082091a45fc10d01b507e617d826303ce07e245ec293095a12bc24448bb878a0df245cc35d02ea050245bc23704790e0e1e58382916b05940b048b3879222c60b483a2915f007405548ad895e1302455c37b06ce0732454c2270041229e047828887030d9c1c048a584ce080a451c249070522861a68382913f0d341b2837e913b0424189428b843a07aa143c28b003a0a1a44dc38d032e12f425f843c913309ac0b683a2912f0cf40b5889584d60e8a449c24f11230e3423a84cb0975223e1c68413093a130a446c2310041222e254888989961322443c35506e122161ab837091070bdc08f832891030e2409a8171029d031e08580c690ff0e1c137823b049d) (ReplayFast.packedGroup 6 0x5d41d54a2d80aa01f2515c3c9077528a61c489b69123224449b4a2586d20b324f4c2d113d1288e1b88a218956106c23387f2943b0cd411f483b830220ea50cc45907a612ac4618a1906d9232e465823e941b0d645064585807200dc2c246e184ea1b82486c19b121a0db2479c23711e5286e19c83a290770f2441d498f869a263a50bc01b015928464a188d111fd270e0b9869091e700e447949bd85b20b1a479c35511e526c650b8884934f11b44d1c423092925564aa8884933f0c0c4d84977918612524a4c38508b212ac483493f870a0d444a0490b8136166a465c9bd027920ee17283c08feb0d941df47a38f461f3c14887d08fe708fc19a813a8ec3242c1b9472984e6114a38cc35512811c460a4871e8e1f086411a43e585fa0f92383c105017d08061318200802b009400a4515846e270a20bc265082d017e049805e89d709ac50842c382260b0a273c175092101160018044891f0f2c247449d878a286a230c3c51195116e08580da882f016412e416180b2096c1a58160881f002c006894285bb089c129c10f004107de462813a825308ac149406d83ee0e1c2b3806d03ee04a4007800904ae1c1a0fbc2f3093a01b412989a7073a0e44179800f001224fc0fb856d04521ca40538a23054d094e179854304a60e3420b82dc84a70bcc4d3854304a60bf42078385070e267c2bb440f927e11842048417127625dc27542538a860bcc12982dd92ee2882129c26d134e0bcc005800f081e105420b807908ea117c1c68a2d04a624fc1c2856d0252159c13d80590a6d04a6005800f001a1c44170870e81d30e141ec406d944a01b4094854305ba0bf407442dd88ba28aa074c9a7073a0e44179800f001224fc0fb856d04520a74273852f0a1228b403c897680db269c1ce839105e6002c007800901d20b740fb822905460a7404b84e7049213d42ab894900d90b7617e839105e6003c006845b08c2117425684170a860f6451789770a2a0eec16e82df0e3103a617e89a703da0e441798009001a15b4115893f08b6118422e84ad082e28bc41d80e9077504a61cf839d0252016412d825d030f0d2c17081608253269c179800f001228a4094875907b2061c50e4759870a0e1c2b541878ada0e741c8822914460a72094c00f0012003451883910ec20bf4004800d0782061c09487f30ece0c743ac47f38016003c0ac82e10fea0c743f947618722002c007800914660eec1e083410ec2056417087428ec3002400682f10ec208544d14a33801e00240068a3185ba0b7c3af4a29934e07b41c882f3051e08ac49f845b08c211742568417146228a41dd883b85be003c00682dd061a08d441d4a2985e6002400682fd01d31454074811f0a8528964d382f3144a15b449f845d145128c61798a2f87b20e142bb4a2d87120f62515c2f307b20e2429a4a29873e0e4417983d9070a0e2429a857703020f041df82df144f0d140ad4a25873a0e4451182a1014e1ca62aa8729006e00e426a4729801e0024006872905c21cba511c4e70aa90f7e1ef888689cf09242ba84e70abe23c61aa88f113e9288617e85128a2b0d3c1b483650ae61454168836c943f12b41b649e7814e279a4cfc99f0ad9287622e81f6934f0bec2a6499f84f6159a4b3c10501891a3e19489a706e512ee1e383be88e70b44347445386a212ec1d443fd816a17321f2c0d901e1071e0dd820903ea005c1f283e9007e114c0e343f58752222c1b84089933e0a5a02fc25700bd011e0448243008d0f9e1aa824508e6259a009c3e7002500ee01d83f507f923b61b688ed027506a61e783a303520a8250dc36506f52866197813a942f12ac20d84948597106c09e42c985960d041644a1586a20ea2509c1e705d1284617f8202941f12ac20d813891770d9445d4a0182ce2802260c13109811296252849e941b0c0c1d44a0b894a1342504c1750922281e0cb8a05888a134a501c16d13292806132805900f527fe20d813a93ef27dc4604489918612224fec163036927ee13283a293f326f447249f788de1212463c23713ea231c46049f5806e23aa4f9c2650101115e2268456912b059c44a49f182da24c24f7c9ef0b0200dc2ef49ef806600e42d449ed82c60e8a4f5c369077527a61a9836c91630f3c458432d865a0cbc4e049e784d20a8a4f2c39f073a01f2100c1e70401278e138824e93c305b449649df8362045c19249dd86ce276e1e6837c93b3267c14a41ff84d607fa4ebc459095622124e8c9d102752756098803302751256098813a87e712541f9441d883a23fa4e9c4ab083623fa4e8c423096a0dc24e7c037027627364de89c8939700dc4e4c239047d233e1b188ce938f1084235823e938b108423588ea93870d8c0208035048e231c11f49c1847e26fe09d89bd884611b24ddc3d907ba0c8a4dcc3d907ba0c9a157c38908b10006157800087b70f6c26749b3884626ca4dbc133115926d61ee83d891c323841e949b3896a0db24d8c359075526be0468020935b023c01049ab811a041c0d181888e5b07c40f7872c9353047c44d49a787ba12c24d2c90504a1268e17882fb03d526860a3837e85870b0c060499f890612824cec10d0041266e1e383ba933302440ac810d0311265e461843e932b09ac04044cb899606e244ec227113924e60b789388997132c1534993852a264624184d0931f)) (q (ReplayFast.packedGroup 6 0x1c9c39987350e4a033c383872a8e4f1c9c4cb873383ba1cca4cbc73501961c9234aca73132e29aa31bc6370d2a05c433749c38cda1a940b886928ce7270c31a81790ce5270e0ba81730c511f3631b817502e618aa338c6390ce11f16442866c8b970e2445645878b0a16b22bcc579006600dc2e545798b0e00e42bc473184ca270a396c72d0f891cbe39787cd03e61cc2397c1f503de1cba388c34d0e21198611281cc8bc309bc33045838b0600dc2f0489b82e6226a204c01108112bf6115829695f700e44564af984d224ba4bec97d11d5226617f889893530bdc4d444c7898e0bb2128c23b04a12bde0b1815e95d30da41588ae8914f095c453491f923e0b1a4d9c3571366291230ec0b50c392bd605a861295e7029c1504af188161122577c2f50d652bb617e884f85620baa206c82b0fd204fc42740d1881a0342575c2b1060e0baa552c1711102065c0698a3e91370e2444d4873954a21ca574c30705892b9e1c383d291bf089c46f4ae583ce105a22bc227043e24ca071c09301c5078e1b48307058d06f60de81e308ae070202fc2fd01b2057c0ad834900be0bba33ac10f11f518de353867502f218da40ec361017a0502216c88102e210b2402c805102a2104064882a900b201406780cb1039201640580cd10092b8e1e48ab9077d2b7e16b8ade95c302d42fd4adf85a61c023eac16b00f91f2e048815900b90fae3ea82430f9503f607e83ea82a304d40a84add801a002c39d4adb82da0bf4555410b821602fa10ec21d03992b66109820b05252b5e001800502892b56130827b04b52b4e08980c493ff00dc4ff4ad1843e07aa567c2fb131d277e0b7849913bd25ae24384cd12d60a4a566c2bf056e2162565c2f305d1225617d8894889f022c2274abf957e10f24e2c9c511c929ee0b78a7a95930ac44a543db86b60f6c1d6496d80b20d2c0ae493d868a0d0c02c896d02ce24f2563c8570572209a55fc42f157d24d60f38934958b014448c4ac3829606ca560c039092920ee41d825893a304c44e84abf8266054254dc3890e31050609a817102811f7e02087de928b05944a24a5f9296036452f494b85fa252a4f3c26515351fd61e789e687cb05941f2420185f608020fec3c50fe9071e00181c683f707f41ce81fa957b048c0104ab7878e098455b49bf93ea04cc4df47f586ca0eec08a87f486230da418883bc957700e447249d18066274255cc1850306008255bc27b054524c61388490906b05ac053893090132584354c08d012201f2338c6710d511d8e0998ab68ea7037c0cb40e5872a0202071c09502b9038607088350eda038c40640e181c2037c072876281c31d4c0708808956f05cc0a84ab5820604241754ab38206036a558c09100c11a5e08880c08ce31a5c0b88670942305cc0cc49c380ae096a31cc9c30c71222e05a8a1081a302d4068467786a2222a1fac35107e918e633b81790c712abe0b988d31222054a0a7c173029d2ab613785b6955709a45184aa9828e0df2471c03711c50a9613582a4954f099412c4a0982422822552c37910a52a8e0b9899e95430bd41c642cb8596126244fc17d113d2a7e02a815e953b0bf413488b09537016412f43a9907e217c18e886a8323041c0c8424786b6091c1d4465786b60d7432b4a5186ce294213bc23b04ed29461e58249134b0b641bd490186b609d411d89a50751120605a8792848f2404123427786c60104528825080330064240827695330d6c11d8275134a234a549c3c50fea2a4c1444a33826228ca4c9c99311a502261158088952f00dc50ec3d3115a11a450e44418882065a54ac41b07f52a4e1e28461044e1fd2528ca51048d2a4610f828894fb00dc53e4a8f84562602546c8c314cd2a2e1378294937f00dc4df4a898262273a445c37111160eaa220c3dd08812a1e113828893ef27dc1494a8586d20ef243fca5110fd2a0e08e83248d1f08ac16b811d0d1d26e608f89b8950309cc506449f8906127a460c23b04de2302525c037149529fe08d8a0894fb04c44564083810611240e04a7b84da0efa53cc13107a6230c53548bd917a0dc253bc35d075529d605b813106ae0502539c11b032d20c642380c9106129c613988c694df087c1108a46928f12d44a34a6d87220ef250ac3c903020efa505c27314162852503ca07075529ae05a813894d3013c12a4a67816a2912204c40900e1299613988ee94a311c423c4a47878a291a41dc16310760f24528440988061024461838d066604ea531c23b049d28e61388a3894c305d41d6490d813a243252fc34902b507de098803303ee01ba52ec1751135296e45e8906898305d42604a49822e292252cc037047d1b7e13a86de94af00dc5114a5584de1ba2529c33906760b12528c181141d293e13983a8866f04c41b08336938f08dc4e38494949b293425047938f262212526c46b13e9292e4df89f49493025c0cd4a4786ca0eea522c13102710586132816702c1290e19e83a292ff25fc1c64a418072288a51fc11701e1288e1968a22934700e44d148e384e6238a513c27313b1283e51383be8f2704c450747738f161dcc19087928133027404c85bc947b0c5c149490b9216175a51dc01d032128e613986d8946f05a44c74a35878a1fd2086c10d0122063a4a1c04f128528ce01b813a94630d341e583a2921300dc4844a2f86ba) (ReplayFast.packedGroup 6 0x212418e8878894b090c42d4329894a0ca256cc85b105a0ae44384a1186aa0dba3b1c76314222392502ca410c95239e0bc899e81f7098447340a184560bd45028afd02520ca456c80fb010e028258fc17112050cde11d83369217167c4b585ba8d4316fc11585a08c03047430045818d5608ac36640998b02026448586a093a30d6c58f48c9879e23224b9c26512e5112e005844a838f00940e3484586ae274220ec389083916062eb8581013e17ba190c32110892cb616885f08f9b0d541ab865481c70d5c1a9866880b7016c3e6825d0696038a3e6c05b04bd18de3e686368dc300dc2ca46db8db609c43704af383960a2252aca550de92a5620c8425117126a61c389a894eb007c11a468187121a022f1c0910bc529a637288eb0d9d282e52086128dbf1b7c37649f382d627ca11ec23d0999004617c801092d70bd4573427984f207a412c431584e625ac18a8458863f0e142154315863e0c5450543f584e60fd252fc2f7127d21760b28a5e90a7067c1f242a584d60a9203ec16d04d601f2428c065092d06d61e780a70369132e05384cb15e51de61358a6886130c2418580208eef026c54a477584561f920f9c16f14e9015602a8abc83470f240d18b2c83e307cc3bb81f103de1dd23bbc85103ea1dda0f9c77910ba07cc42947d580c21f52499c1e7126529265018a4910e92cfe0b68b3e950f06041e48a15150e0ef2470c23711c12c9e16e83bc827306040a58138907709ec41d408985ea02223cfc9151106025c59343eb87d61e7a5a3c22b05ea129a02ec05d04b9113e17f88b2854b280c27582a5089e01fa5a2c2ff146d29a60b682a500fe07845344b4382d609ac56744bf8836047c25f493385f624ca5a0c16f13512cfe17f80f695d32ba40f1828b162d2cf6158830705e129b61b4830714da24ca1d8c165076125b60b3896d13cd23ee55a812487730ee40ac893487730bec0f388fb05da0ac41dc47cb929e2b941a387ca851b089c1464b3b82ce27ea3e5c26303ce23ec3e5825c96730b7c1e0497382ce25ca59bc3071591266e13d899a864b048419244b984c612e241dca150686098441d4b35860e27aa24fc49f1409225e13181e705f6253c12e889700b9239e13d83c705410a5e473829691270e1c4494b3390ae209c15f886a89370f3c0b5849a964b04a4502826d060228aa583c35d02f2264a578c2fd05d52a6606c83ef06930d244cb4a85849a07aa45bc13114951d4e0b88753110122b60988b24914b04c41c388ac90eb05b417f80f890970f1c54243df87be22da3b4c36706fd0aae5098347129d020e155808287630bf406c88b502be0cfc1a4809507460ec44a5474382c62c1a177cab90b55043e17482ef021e036a190c3190642212a015c7430ef200ac3b447438046009441e4193831228ac0c940f383ea06ec0798af10381112e004800f0e850fde0288a9887df05940ad421187ee112c0e040078376001c10883ee84170bfc45242078412082c103887496630bd411583270602291c1368128965f0a9c047829c96432c8458a497f932e08844a54451963a114400b46df8dbe1bf243dc38512fd211643d831b108912f60f4825d04be12f41a382f0965b0ef446f83be965701dc040826515611d7600680090eb92ca635e82f90c412c9e1148ab691530bd40c646bf809e1afa40ec17111522072592c35711d92afe115832892670c1c4994a7b890e10f404f8a7b11b92046408883f0192209a53dca7b05291afe55f81988bc704540c7458785ea1afa2c2c5850b0e00cc2f14b2385ea19ea590c30b126526be4d780390b4d27e64fc89c88ba30e243b0459783b2080a2bdc5970ba200dc2bd4597807200cc2cb497792ee100a244c48911c928460328a1093871b4c52085f48ce719cc4e14b1f847609d412243ad82f20eb2248c17909212c5e1588b16949f0d6c527405f82ca017a579c3cf15e50b0613382c0963b082426241e38562078a56ec00915b926e617b89b88d1f0bdc347425385d20bbc11282528827095c2094a7383b613aa156c22903c207fa041c2ad010516ae1e485aa826b010409a43db85b227720dbc08f036d04d60bc813507b5281617a8a7292270d6c0b98913140a234a265c3cf04d205ac2658138919309a44644af384d22bca58dc2ff12ad25560b8815100ca255258cc88f00420a14571488f85060c3451540118022223c0764b17860e24cc17882fd08b52c5617782e91627043c1894b11824210f44894b0f817a2c360208144952b010454a4b0b86ee0e8a2d5c5ab077d2c261ab836e960f06042d58a1493a7274c4b14b0582e60eb22d5c3c9036606c446f83bc8b07160c01c80330b5527b61e789ec960708540f54b0185fa28da54ac03300962a5424a427d84fa1cc2509c2fb14250b0619c82c095ff0bf406c816501ed29ce115832288830bd44a4432588820c92470c03511c126be01b80330bb926b610f89ac8f37000c003879a92df0e441cf81b0914b08cc45246ef85ea1ada36dc6db04e61bba209c093152104e61e7816b12dd039e07384130271265e17e80d905dd23ee0f388aa914f0bfc0ff4735822a26ba0dac16b036903961c980e48e570bec499429b85361caa160c2ff1161044e08580f681e7082407940c182260b04060473385fa03e2395c21f114d0eee1dd834105d11c9e08488fa8e4b))) (q (q (ReplayFast.packedGroup 6 0x3942e8807e8d1f086c18943f1844e0fc2107c821041e20a2340c5850606160a31ac7050ce20fdc348461984e2235c4e445ff870a2844394831714b517be1318b448937126c4bd45d3813616ea2e8c08b0159126e46a89c889270d341e28898891b0e1c1378b46855b08e41c384a7055a224a240c2f7136a2a0a22bc273088f0a4c4c88a0c88830e141c386f480e32314038443f870a0e242ff442b91d6235453243e384e60d6c1c28a2712720f8a1fac385144d0fce1c8839f037108f61c28680845f08f452741f985f6079c0fc822f162a0d1c49a894f012623f21d7c3850855080e1358202867f0bec17482dd11550cf652a82e8865b0cb40b3832b068e0a32196c2fb04d6059c1968a4306550cb602c83ae80ab01541f2432b83ce279a146c26b03ce284c572805b05190286259848309620f74255844712ea0282155ca2f0556139a18ac30705622bca13fc2ff04ce22c419f833b04fd00a60f3899715320d1c014427f928a08164bf889e825309cc09441f383c2278a0f1c1e316ba17620f1c27f07e608140f188f3140a1b34442809d16b1078e17a820507e609fc38c85cf067a251c1f085ef110e12cc24184b107ba0c541678b2d02520da40f1830704da07cc1e143158712174c2f78abf023e045c1f285cc84ff179c52086c2840b0b5c1f9843f0882081417a88f30c962c241c386c907e60bd421f8441040a23cc325827f16120e2419587cd06da12c41ee84ab08360cb457f879f16a9081600886e9078e081416886e5062a2cd41fa861704f605bc4d486d8840b0bd410280390d85110617a893e887f0fcc2e785e70f9a004417a893f0bea0f1c54d85d3087e2cb418a8b3507ea173413d816f135217aa21fcb0906da0cac1c384b10bd60f7457f879f0b990fce00883bb8bae18d41dcc8450b350ede1c286ea867b24fc2fa427f929209fc369432b887a10fc50f8458862b2cdc59c4305819222e2152c38507a50a26511864a84ff00e4102ca1906560ccc47641b582da0a920c1c35b062904e61c3848c80530ee43e5401380c626ba008c33d036a00440c2830c80230cf409c81b505120f24008818513d60bf422b8abc80230cf41e482d7002204e40da818104fe0a244d5819f03060614031836b05b61a5c4158801157a081443880ff01ba0e9417e83b7124a088c4318acd00520c143bd801309250ede102887101fe00141d2886d0776021c1458215159a218c2b9830500520fca144c2d7002204e4140c16b0e6509fe19e81b5030604e416b801104ca0bf44598339163107261a18aa6836b04e41b5833d05ae00441e4816b036a0c340518ac2836b0bf41e48b53024609fc1de83c106820ba420989ad00ed04e619e82d7002204e41b58307061e06d40a58288836b0dac18783c9024e2d4a09cc1b5067a0b5c00883c906d604e40c181810502052c0e4836b05131a5c16d812710090a060c081850fa904e61e48b530782128c48e828902721f520dac33d0502060c0da83b7163106d6140833d07920dac0a582d7002206d41328b3514560b6c34b8343102a20ac43887e910da096430e821d10b22b3412186b50d1e1862140c36b067a0b5c00883c916a60ef41b482db12ce052c40a840d15c106d613d81b480230cf400884410f9a0db4255841b15760abc196427f82d20f241e0827f05022af45a8444182d20f240c0836f81b2017c507401186de0cac1ab86410b9e17ec570811d00210dbe306837106de12ac20d8b5487eb0c1c425432d8ba60cb433f433d85ae0cf4240858715fe1744349433d867a0d441c2849b08822524359835104e60fd418b88bc89371ae44a0433d96b6241c2568481153a0cf424d812304f2252448582f516bf295c355427984d209e413e449b86d6126a5aeca410d552d6e22085d9065a1aaa55dc2f50bb219ec55d86aa96b312cc2418afc80ab036454c8af710ba088402a449b8296126a240c2d709012d5e2cf85d914ca1aca240cb570cda120431140ed823a03b25abc60d12912d5630985cd158217ea5a9c16b16a3052c0d84a2182d627ea3eac0a704d21f52196c039065a28841b64a6b85ea2afa1b7c36d0956106c535833306dd182e17a82f70c152c961d080f8943f0cac50f41fb83b607ea2cbc3a1073e165a10cc21b04320f02303c1210c0d0c36187830d00411fd608587dc843f121c24c8b24836b0f243fa8231157206d41e0830f024d07261b48307166a0ef410f81c88d730bd435c4af386d227ac1de82c5012a2bca188c3c903060c42303c11d0c0d2d3e05e8688944b0bd434c421f860e0ac40e5821f162e28921d7c1e704c624d412e8347075e284a0a2c465084a05125a6c1df042a08d224fc49f15f92ce61e3830715da2cd442580d716712d2e167837c96931b9c47586d096730a040c44731850a1cc2531c24b10d129561138b14849f093c53182390d85056e59c815a852f027c14b42ab84da0c04155427d84fa008251dc2f70c4128e617b85888dff007c51d46db8db61bfa42dc61305f21aaa416c2f50d791f0e17a859e8e5f0e1c1c4868688570c0c21546f796060a2c0ef46eb87121a4a306c2f705ea183236fc6df1472295236dc6db0dee09bc37546ff8db61bfa396c72f0e5a1f0a3b4c3cd0ed10ade41682b70572216a416c821056a20b243cc01b0155212637386f304ea1c12190c32110fa) (ReplayFast.packedGroup 6 0x5a42404045898a0f342658655060611c445082cf06fe0b0409e841f07ba180c02285fa85830f3426284cb0caa0dfc5708045808a132c18183cd11420b3c1bf834f0af9011618182f50c820b0432580450cc5120624085fa8afb0e1418f845913bd131626284cb8ed219a42388769134e29a2238c4710ed2160c5a184710ed2132c35680370b41132e23887690b06132c2be84af0b3617242df86a10b25166e01b86d50d9a08ac2c9c27310be1c3c433457d88e21da4362876908e200dc2da45118382134634b8967036111c623884c58ed2129e05e80c3002911c6238844d889a192a238c64b0996131425380370b1a11c42c744c58ed2193401b8592894f12bc370864e88e309cc181844704560112226c0390b9d10e637386350de510c605a8616858b04842cd41f982121c620e1c7b100921f720c1c7fd0fc601243d9405184e60e145a38431087209cc0288183089a1334248866883070e9414781f880a310e4100818305b20d9c15884a700a22b144808479060211c416281c313a1129e139835b0cba05e42e98992889b10c423b8ac50de1060e21c818304e6080422684cd092219aa226c18308ee2b14379443186062a0426684d1085e119c2418a65086216a221cc06304e6190424884d109062d5a0c1c273070a060c2ff443184e608dc022823f10a20a52214c2f50662129a20bc16d073a03da1f8c36713490f4e0b68982873f05e453b4215870a0f4c21482150fd509ee4e68494843700d4422415b873e056a10cc2f712a50856098830510f505f60a481c0822b0bdc25040fb935a2c5c1f840a994960ccc526408d8f720de43e74065806e1b3202ec05d156e076407d405d84f60f1c02e84bb07820d0c56a808b06190176046805d04f6019439a81150442062420b80a880cb01744cd834306822b544cc8af104f60174523800080bb09ec1e3805d00ca029455c8021061e0f02032c05d04f60f1c0328ab90781019613d805d157228d4032814b035d019603288a280bb09ec41d83c704c2007c00e8431156e085410c821b02fa0172218c01d04f620ec13080a703d20172032c261078e05a44c1833900ca2c62204c09b0811102e0b4898287f321fc46041298b7a16cc2cf81290b8d0fa625781a114690c26090889a856f0f1c1b2824913410a6e1338b1a851300e42be417f82fe27f213cc0b50c4508e64258814841f0c24564420d95fa23544fa4193845619120bec1930faa0d0c13c415f82c603540be815e838302f400a41bf84721de20dec20d038206f457f81be838308340e08289037e083c4f7829b0b8e295c369429b92c612ac21781ee851308340e0828905361c9c2d4429b8382083406c8b3e8513295c51185c713de00a44b185bb0956089611c84770ef106f610781bd13dd083e4d88288837b07041068a03012e07bc43a8431085e045c256843d03360dc40de834f0345083617b8a3914ae184a0f7c26b02da22e459f41c185ea2d7c3e141bf8b32295c33f41bd8d36295c2cd41618b2200dc3254137811a02aa059c2f714f101a6132816080cf02d42c4400186920704096800105b605244204001856601a41a481c1037a04b40a4871d06e612ac57a876105ee1444289861700ce288c0598355046e04dc0188455037e0002034c349025a01a20e7c26704d2078a0e0c2d7037b04b4303884b00d3052440540678c420f7c30b406584f6266c08a84ba80a7089410d81de808f00545668ad88077042448f4015904e07640ea881f10420054411882503de08340de40158eaa00ec3fc87a900d2102c00a403b8eaa209c3d4803b0fe2019c0ec80148077207c41387a9056e1f6c016829b1052011c0298821041e00ea029c1cf104d011e41387db053620a43d4802d103e0adc41288c5041200ee023824307f210e4262402f805e019401d8052802b209440f8827118a00541f4844d03ea0702224c131152a125215bc2b7104a102e0ec8826856f0adc40f41c18376070215bc75511da20ac40288d703ea238c3fc81c3037603cc0e082b70892237c2058829163a090c3ed48ed83ba209a471c7db00921ea246bc827118b075441048bd869a0f1444a489383ce0bfc50982ed068e035c4498934917301fc069894282c3016406c8160916b0cec50948b382e21afa455c2fd02da03e2449c26b114e249c12c43b186620ccc4e041618762058235fc26b02da280c03f80970d7d071617b81c4910f05b407a48458136126a038c03313aa026c03840ed85ee299c05a841f00f203b23f5c38514b9129643784a50fd51c9e2ef88450c95095e12b8ad08547093414342278e4e089c15148718e2e212e05a8620906325344a84763812a2672301c2f7150504e611d82750271130604f88e28237046c05a84c0899f00dc53d836f8836119c1b740d185a6047405e80d114cd0dbe09d833514b10d26090811d0c050cfe2228423086e1d8a195c0b50c05091e1ca8391025a245c49080f6848b05941e4818100aa0dba117c349116908462698b0480b7059c13281e706562b9402d8347067d071605a841c808b08dc1ac8273149e08bc12384cd099e13442338471090623ac1228295008a0714108481b811a023c51a48019062206a300c1210c011f2e00f812a8f3f245c05647298216259c0774719820e1182375c69715a611822e8c0bd00821e52072c3950726)) (q (ReplayFast.packedGroup 6 0x4661d38517023e1512080c009001a086205dc50106ba2aba055c52b0a3229fc29b40718176059c05580710012003426d84d709b2038620780c9886602e603c82188157002c0068509111614ba038c037015614d2029c0530aea002c004807109be032427a81f70a3d01c603880b90192135205cc071017211b42118a3309da03260b580bb80da2aaa05cc03711d6157a038c06b0806230c23480390fe501ae005800912a1014e029806b00e213a4035805300e215a42ab803712c901c603880b909be02e4007855107f2147a05cc00f001624dc23f843708f6117423c846912ca0f341a68009139600e420784d909aa22544ae84dc80e301c42ad40ab92e2103a038c4e30aa627d423684231466148a035c0530ade15942ae823b0016003c12a847f086e103c34680710a4a0d9450a826d00d501c62b885250aba002c13a806b84ee1392029c0530aea01ac1e6834d00e201b451084d480e3137c005800900722544201846911d61382035c3cd069a02ac0368a21017201ac27f84f714e213b2035c00b0012026c01a806b080611a447580710a4102e600580090a4a07dc27d40ab8d9a0f341a680090a3e01b40388a2109e9021622f895880a715d4036805280df141c45e850280a70d341e48a2100a613b427a84d500de13bc51988d1081d01be1b28a1504da231c27b405380160024042806f00a6100a042c0330072137a029c4691186125409d8335047e147a022c06d13f5010e1c38940807f0dac000403d9402025c57e40258e1a0e8a003c3cd07e2014c021849d03ae076c3758007027e01140bf87250f3a1f3c3d887c70f921e6c004803f008200f401281f5041206ec32180b901760f52022c0450086029404280ab0342028c1868460815705ac1b289f300ee024c5498a87165502160b5804306ca285451a83e91655010e0228053014a001c02181ab0e0e02144f981c3050e069c36d8145017a09cc2f04085808a010c02980a5000e067c383813f079a021405581d303b6088c4f7825281570f340228053027e02940038043033e1c1c04281ab0231021613680850e1e22740fd817f0fa60374392879d0f9e1f1c3e487c10202071a021c053014a001c0618043019202ac0bf81608193014c0528043079a0514143826d069a05ac4f98a2112e6025c49482f3003e1ccc06d80e1087e2762021c0c300a60294003813f079a2004064824100860f34029813f014a001c0618801019209040d4814504e609e40c180410486064c43b424183a6076c1bd8b4d06862a9c36f40c98192074c0ed8a7503521a3c12983370899032606480438cc2010a064c801035205fc3e48243019104660bf87a30289010e0eb8320800f04fc052800700a60a640a2402385a6170a003c007093a029402981450b86115c2e3400780a6029409f81db03ae05142c8813105320d8c3e182cf0e461fb43c3887310ee010c004824104860a4c194848709160464011845507ba0c8c15d8006853308ac2cf423186c604c458741458d9a1be41af85bd0cc627d40988041017a05120efc61d00ce026c1fe41a990021f641218818814b04fc029804514a206a41ce83a104d20984052849d0dd6076c11189ef03be08c4033859f01f203dc396819f05ca1182118c5d10c821cb453781ea83bf170c36788b70cd105fe22688f50b0502960d4805304d2098409f80a504da0a64568817f0b3e27bc396417f93de1cb432085d90a2a1aaa052c1a9073a014c022826904c20e8405281db053e06ac07c82cb02fe08c2052c3cd03520e741308a51027e0dec1a081df0036029414f868f16060ba2129c3eb01961ec2118c5c704ea16ea0efc3cd06f60d040d4839d04c204fc0ef8231111a2c0c59041df879a0dec1a081a9073a098409f81df0dee094a0d4c3cd03520a841368053069a20d420581fb83f6088a0d4c1a9014e0f341a682230816019a0d4cb0103510cde02080c90b061a0405e87e081931e5c06487948353029c029817f93de05fa055c08f0155069e3e887ef0092200a09fc13f04ce2d1409f804504ce0d340d382fb03510b2e3e882cb108d069e09f80451686014c133826d03f61e9c2bc811d101a069c56741fb87fa019c570851515e904fe1e683f103f62d0c19b804512ce067c029841f0f4e205c40387d9027e113219bc3cd07e207ec5a18337016a15e43d980c901861ec220fc3fd00ce2b843bb861c866f1e9c40682cb823a15e2111c9ef0f4d07ee2f782ff02d22d0c02280f701f2067c0fd89ef050e088a0fdc49d08c20b940fd40f18216259c07842238dbe1f42042c22309860b6404242c1870e0cda140c777116e1b320e1c1c30ff5060e3f180c90fea03ba0bfc79d0f4e010457040fd90f20312029c053079a0fc2029c6e500a616cc07e80330bcd03f63d384310e52195405e87b0800b001407e416183061ec406487a6811b128c0bf405380a6023402983cd06f60d9c372408d85b21b92029c0530c2e034432a4053856605ac0228729011a127416082810356020420b82cb00a62c4a046c2b30e5203740ed81d714e62324046864b0b022362046c41f017a190433181610456023220fc41f006e167c2de822b105d107e3d787250f5a11443d542cb85a60c0c43e42c18cb20b4c05e8832808b12bc26280450cd904f61658602808b132c1818385098a0f3445082cf008a) (ReplayFast.packedGroup 6 0x101c46184431582066c08b852f02ca03e2022c04500ba01c4030800b00120144210840700dd014602e8ac10d990116038806100a2014c2a28073008a15c2039c93b0806230c560855880e3014403880530a8a018402285711276100c2ac8469007223ac2b0404580b6014429b8165008a15d2038c05d0a4a0184029851b0a3e24ec01c840308d223ac290406180a60074278805109fe017427d8575078a0d9427a84cf09a9016e02d801d09f9016e02d800b0012018402e80730d990186028800b001201cc2ac405b80b624ec1ff84c9081d016e00e80530016002403884f080a30074029806100b613c403a80290a56014429e407580b6014c0308385010a14e2039c831081d016e005800d00c2016c49d83ff099225e4444840508ba003c004895d0a9a00a4155851880b701841c2801d001e002402d8029130a13ca02dc01d00c213bc02d84f7086e0842030c2fd0aea0d3400e80530016002403084f10a820f2c13089570a5601c62078435080e254429d406185fa15d403081650ada0984518406180c214d2037c9510d990186005800d12f210bc588405b803a014c005800d09de25e4278404584c201b4518401d8aea014c0388075008a016c1b283c5003a15942a984cf09c50076030805b117a0074005800f070e01bc280851d00f2147a037c06100b6007445e838700de14242a382f914f101be1c3814d0016003c49b847908fa230c2508a6705ea01ba02dc075003a016c2b8850f0236149202dc01d00ea011402d875900e501e617c889080b71434291805b02621a52039c009001a01cc03c89890a2d01ce005800f0a5201cc280407982ea002c0078969120a24c202dc52302ea15aa022c06102ce0d340228061003a016c03a80790ae2143c292860b023e1faa03cc0790a2e141c1c2808480f3003c004800d00f20bdc10c841508be2574074854e80f3002400680b880eb0074030834d0a0a150403a853f00b614e417c806d16760f142a2817f12e901d628d801d0a0a002c007853b126e2a3423c4073822a11f44b4406180e6018400e800f001a062c03a80790a0614dc28c8175106e047c049884280f3007403080750016002400680790a2e14a40b880c902a101e600e806100ea002c0068979086e134c03c8525160a148203cc00b001a25e421b84d3086601e4080850f14c2142a03ac00b0a5615142a0851b092e10dc26983ad0a7901ce005807304da01d4045852b0a36125c488849081170074039826d00ea022c03080950155022e005800d0176140a03ac01d00c201d2039c061003a01d4006807301160184048852b031614640ba883881230074030808b001a0244005888a812b05cc05640918016003428285030176145a045c061003a0254048808b0a1e09cc285408b803a018404a809101161a3413985308117018400e808b003a018404a809104e2002c006815308661174056853f03ce25d429c40ad801600340a9843300f2002410c40918016002400685450a2e024429b409580c200740c9809504e6022a04ac5170a6e002c006888a812303240a94075801200342a2851701c214da039c01d05ca01cc03a80090f221e2418e812d0edd01d603982e705c20b940048791003a116c47d876f06361e3c004809503a204fc2b94073803a024403080ad00e60b9c172845b00ea02561b389bc80eb0b9c08682e500ea284c04a821d028901d653a80da80e702b4170801d012204b400e8061011604341a6800901ea040c148831d06321d3c3b8807500e62c2a081c00901ea0c743b640f580121dac08c877e815b0244004801d00c2022c17082e50e1202b411480f504e6142c4dc853c81eb15144dc8516815b0b941a680090f160a443c6875100ea01cc1d1837715661dca048cadd05ca2b7400e80910127040c09240918122002c004874d0e960c6c39e4091801600243a3800b00120de439f408b8016002400685410ae21a3428780c912f101860458061003a2b7417288bf08c1022e0308413146a07f4048818880c300740078009001a1d7c030846105be0b8c08740618012003c00688bf0ebd00760568aff012600742258061156228d2030c009001e007405680930dbe1e1200ecaff015a022c00f801d14de08840c780608117024c57f80ad0116055407a849303d503d60b68add01ea002400685e30eb6042409589e08213003400487370eca0a2c3ae8243032503d608480f482ab024c57f8a470316002400687670126291c3b28aff015a02543ad408b81262bfc05682e5148e022c4b0806180c2024c5238aff015a002c00487490e9a02543a0408b82da0554135807f02da022c4ca4155815a07aa0a2c0090f021df439c82430aba1584138855a812b0e9c0c9857104de15aa049c0ad00160024006814501260254225873b05ca11841434145815a2bfc5488061089502b603480ad028a015c17f800f001200340f3889303fe19d43af414583ce112a056c16d069a02b4022c3c5008902b6132816d001600240068155028a02b439d88090e820584225800b001208ac0f482350e890516005800d0289064e29e856102e614c2056c05704ca05b40568080830724dc2aa4085810a25d20bfc45d01d105862a781730a590556005800d0a7214ac17a8154828b15c435c868d070a2632038cadb00e104fe3ab8791057e1e0a038c05300e1)))) (q (q (q (ReplayFast.packedGroup 6 0x120c32586cf0d861254021806d0d9209bc4608a8b12320b0411d83e7005e0af40a0404380b60154018834f0d360da436783710956192c0f180630d5612cc24184ad0d9a0b442c082f512d6257c15780e90d9100c602d834f06e212ac25680e700620bd415780430d1a25ac0f1893d01b9010e02d80e700620bd41a7804300b629041a783710956039c01882f5055e028436c8683127a179a050c05b14820d3c1b884ab01ce00c417a82af074a23c403a80a101d218a449e85ce81d312a4212813115ae020a050c36908e624f459640838966120c57e8097045612c41ee80a114d6078c4418117140222ac2fe403180aa0d3c1b48371096a111425484ab0836190435d854b0d661a6424a83df03c600c404186b7127a2c7c33d408381060b02073c05b00da03861a78371095a06f457380dd874a01d2036c3410686284c1d9894e80c30d041a28945076a252a02dc3650da201841b283690e0219ac068862100da060402d406186ca0da4380866b0dce1bec03086910be6037435e838905a603444168a8f0c42045c45540dd86ca1a4433583690e020ce413580d10c42113c45986a281b70abc33d405380a60da41e48307077a06840ce8181166a0ac418880fb05dd014e06d80dd01c22b7c029869700aa1c040e0866a80a7039c1e481b100a6068a073c05502d208e2070c0db05b503760a580db81b6206c18640db800e11840d081dd1175014e0d58052819b029c4f8405580aa03261d280bb80ea0e1c056c7cd0171024e0de876080ab024c0f180ad00aa05a414282830792098c17f8a1b157a24b455c8b2680ab024c02a87cd06e212ac20d80bb15c20ff45608af4817723fc3c98628817306f44a04093815a024c00840b1882601ea049c16b050a0a0c1e48093061e0082056c0ad01620f2455c8ae307820d0c398830c816307a40e4888e815b0f2402a80ad077e061444b81e2815b0d0c4a781e280ab06040b1836b029601542d540ab82ea04c4222842307c2065c1828a44814b09bc4fb400985ee17da002c0090009020e00480828033002400c4095823a04843044093916a12e2022c2f504560112048c84f0e01023e0888105035d023613882750ca502161b28aa880eb1bd40428075011a1a7c57f872f0d0e1b2452085eb011e1adc17a89d70cb9023e459865c811b091434382d70cba0d5c1b684ab085e00440f7808b8d9229042f540758dea01d437940858dea01d4379861b05ae02d44d9865c80eb01d436485bb032a0f141b284cf056e1bb203cc6f114a21bb203ac5bb00ea0924052869e80eb1b6436483c506ca27d44df8465084a1a7c03a831500f22854543808f15fe023203cc62704621a2203ac00706ca0b641bc86eb0e8600545a7862680e722dc32d40138026113403885e5116e15fa038c5a70c92177414086c080df1bac0e0402d806e0dba00bc2fd02d2005c091800301ee00b40ec806f00e221a401b82d70da101c63de87a50196042c00a406f8006171400881b513de0b5c3de402d800601c401685c500de0042038c7bd0f4a1ed439287b915be032c159801501e61edc16183190f7d00b6016806f840627ba016c0030022008e01b86d0802f05a41f980f8800705a41e689dd0006005c0dc8967002a032c01187f70fae01243d240178006001c4ee83cd11760d340b484d1091e075400b812300de0bf4016406f802a22bc18980470b06032c3d2402d802a288414386df0196204a00bc169036203e40778137073a23e403f40038012001c42a8169079a1fa400189dd01ba13440ec8015102a1ef43bd81d510c602c40168859002e06ec1eb406d86d20d943808341029207040858ad315e101ae1b4801c80c300e44e288eb0c5a268c236405b868a251202ac3c9067212e4008405380a60f241b484d106ca0b6c56f840c80a7014c02e836906ca0b6c335866905aa298a029c3c906d213441b2834f15be0b6c206866b0b221974484864a80a31c1402e86fa808b107415789bb0932033c193401d81a21c02007c0d90562083c1028a9e801b0bd4184400b844a13ac243895a8013002400e800b09560b5c44289070a510026028801d001612ac4f48573001e00240068b37024222141b88501065e0112007c00b0956007400788850a31003e00584ab084e0074028800d001e0d5c0a0842d019a0db2007c00b09560074007805506d9003e16b801c8017155402d806108ee002c007893700d6159c014842f00a501ae007800b08ee24dc217840100a206540048549081e2544296806909e50186208805100120034030405b88220144004800d00b6018610c851280b7003c00584770aaa24dc0f6842f00a2065400e81e30ace01a40294051803a01441b8801d06ae01561aa852080a7103c29a4051895610bc2a1805300a2103c122853480a312ac029801d0952222421785270aee0d5c030853501b2014402d816f00a9016e1d5899f00b50186005800d02ad014627e84ab0802014202dc30115da15ca029c51305ee12ac20880ea803b016c029851b003a141400480ec80b7016c00e851280b702d408f8009001a039c199898a808b02d4073401d8016003c02d840307fe230c23a8183008a007427c855300721254291405b803a13f4028c06b0aa90116029800b0012018403880450a76254401c8976808b0184022806d00e2016c49d809d0806) (ReplayFast.packedGroup 6 0x1b9c0b3838700d60e4c1e382f70df60e34250826f088a11f41288915009e01ee04b807a813b2cdc12287010e5205f4335406b870e00743518b41003a1a8c37380870d7a0be41c381671152116423a843d122a01ac04b809d04d202c41368251009e01ea058c4bb068a056a035c6e7091a1bea00ec66b00d60f243358181077a0c1c00e407385fe099c03940ab810e27ba051c39d1649028601b8618804b0094510409f804a27ea04ec02515f1024601284b8811700942274087804a2252042c02513d901e6012892e80eb009444c4073804a22c2038c363161901b6346866309221bf202dc66b0df61b9c3bb85f280ab0cb4009404384c6004a013c6b50b420104321401992c61f12009c0750026015434f86d9000e09242dd86ed0d9229c432e40138026006432440138b76004c03a81750d9212fc519401980260bdc2dd803700ea0e1450e40138026009c03a80190cb5009e00980750b76006432484c10ca1004e009861500ea004c2fc8175026216ec467842713fe1842009c02500aa0f2c0218012803300642dd8175070a027c46e84b7087622245178317052d00660ba85630d9a16e445b8a33006e106420d8449111210f451784e7032e066407f80870426009c00c405580aa000432e86f3110a12d422280550d3e016c58f868680b7016c009405580da197430d86f300aa1bd41a883710956106c533406d80da2bfc343406d8de6015437a806d0c3602d44e9406d8de6015437a82d70de6004c48384ab085e07bc37782ae809b059c0518a2c805b0c041818090802719740098075005a0852009c075002618cc09885d5005a0e1457d869a805b00b417b861a805b022c038802d07961bca016c071005a0134377402d80261a7c045806d0d16022c2f6802d11ca108436e846b11d61b2a036c071051e1a1c03c865d02e201b2038c6ed00261a7c2f5865d013a01c420d8ac10d9101c621e819902ea01d2026c025053500be01787428027004c04585ed005a197c36589c70db900b601c86ca8027001c1248075002601c4016804d00e617a2026c237047e119c243846511120e141398a4f147a25f2016c007049201c400986d70bca16bc04d802d07f60132039c5b900c201ca037c06f0772175a037c2d7006222b42c282d706ae0db405584b4807710e42f940258142009401d8720804b009438d80cf0e2500ee0ee871e804b0094037803a8107243c00a406f83ba1c440d5871e804b0e641cd808107320e6c1c7834d072e27bc0a58024807700ec05080828077021448b803b0356028c037403b810a245c01d801701430d340a54085869a02844258085025602c40a5801681630d342e2839907360e3c1cb81ab0da200dc01240a1810a04ac05081ab0e250286042802107320e3c1a687170e2a2b7c12581cb044e294a041c2d70e4100ee19d8339069a128c48e8127010600ec56f406f87320e6c1c7839700dd021619d83971569020e1a6887080df27bc0124061806a10aa005c2710015017e1598510807f00fc01886d100be184c52886cf01a2192a02fc64b007e00c4368802f00c21a6c0908a510d9e01b440e816f0cfe2b6c02f84ba80c300fc01886d100af0924003403f8c9600fc36780bd00621b44375806f05a616a40a3800706f21f7c361403f8c961b3401886d1078a0d3401782d9010a1b0c01f85df00ae02cc30988990d560bd4030867f008a0abc041831b043d018601886d1078a0b64042802f142a09b4030408385ea25641ec848307ba2cc2037c0310da222ec16c864b00621b4403786ce80db0d8448188db1199018601886d10d9a16a4030867f07122d1c35581c50c26124c2ef89ef091223ba030c6c30b5200c436883c5069a1b3401f85df112a192c2c086ab085227da02bc057070e0d341e6833106ca285413681630d9a16a4364864b09721b0c2c089f680af0e2433f403f8b520a04325403180ae00fc018805500c21b3434d85df0d9e0b541a981211219018602a836b007e015c0a48a410b9e129c2f84057807e078c1d28933017500fe02b803f00b7059c17e80d901ed015e01f816d05fa016c0308055005e015c07b826505ca035c1e186a90311015e17e826504ba2a9c02b8347061a0ba2030c03100b61f341b884b3090609b403084ab01420a5404b8283050a0994017806d060e020c4ce83bd14da0e54058408395d62cf412b89e480db00c402d87cd06e2018425580a105060a14031806d061a020a036c06d0041028634686b9055d020e018805b0f9a0dc4259848304da099414a8097007e05b417e80b105d901b63e683710956106c06b860d01b60abc31484730d1a19fc2998a3301050186100805b807e1cbc02d82cf037a06344a0847506ae038c325865d037e2ba202dc03f0e5e015417e876106e612ac25a844500b601b4030865d05ea0894320406d8d3e08945124061885e05b45248aa51645016e34d82f514921aaa01fc055007d00c602e80c8805f00bc018805d01c100c61b2866b0062016c1b288b70b89016e1b286e680630d9401886d0808709a41e94031805e0f1c02e834f067200c41b884ad0d922b9c42d81cf07a6078a018c0550c961a6c1a783710f2626c425584b5085e1114018867f00c22bd2018c95502e21d4c2ef86bf0c2500be1b4834f00b6015401886cd0d360dc425584a90966106c23b842508de)) (q (ReplayFast.packedGroup 6 0x16340288624804704c401185b70d0a00dc2e54023870a116453e84cd11ce1662004c34f06821b1c323867d008e05e41d740038002277400e80c7016e276c1a0802f014e025c00186cd047a002402383f508b2193c213813100e1002601780a702d6011c0354003800200740018023001226fc000802f13b60d044ee80c7014e0bc410e8039094a0c0c2e3404785e60baa004c001005e029c0b583cd0b321a34025862f00120f8a011c00113ba00bc053816b00461664025862a804700041c489bf1686017200ec001000601bc0178007079a013c012802300ea007449540238002008401789db0686277403780a704da008c10e80470dca016402a84a500821f9418c87e8809f01bc01780a7054601d402780770d1a09c448d4077826601dc0328271139e1b1a032c06513f21b3203bc26f137e1b3203ac86d10c20c64437407396860002037c00103b2001a017c0770002001c017804d83ba000a017c001079a05ac0d9807302b200a4017806f0372041c03a891d009901ce000807300c7018c45d407582d60e74040407380020f340b581b307da06e2037c00102d60f340d981b9020e01a4093406d80020f34012406b80020f3436683e30b5901a600083cd00e9018e000806183ba001a02ec0590b7e2d1c2d0404b80020d8c0208131079a00dc4ff83fb084e012c49c814280b70bcc01240598b7e172413986e4809f013c55685c0809f09d402740558dca1994139866e809f09c42d84039935a006e00d88e8805b00b417d803900620d1c19e404d950a131a024c23b014900d60148021006900fe50e8331119500f641a89ee80771f9402487fe8073010c01680348027096c009403584ba004a018c25f002500b60f3801280530164009402184ca004a00cc2610025004601f86d2801709c45834001801600c400083b70159000657f8001025a00640b38011010e09ac0d6808080030004061836b05b6052c4024019806200041b589c3070a2b7c049400d823a0484302400180020034016400180621f3400083b701710006006836b000200a417d802102c600c4158828d003100a6018844101590086133808480330034018802114be270a006caff006200340148073003212cc2418035095222240368293045212ac23b82d70402004c12781e10e56229c18084530d261ba456285f4806b00c4006802900e6080436f4029802200360188039001a00ec33980350f9a004c17e82b115e20ba406981e105160b24167836d095610bc23b824f007a09d40148654807b12d422286930d4a2c7c336403b8562042c05f830b15e100e6006803106d600e403a820b07a100e6009867300de18a433685cf07ee1952006c201006219cc0068035860219dc35282d70b0e0c92014c69d11021a0a006c031006a0d0c014806f077618a4336800d0c8100a615882fd05d207a4578802901ae00c41b5809f04fa0f4201ac2b115e2042c16381d7059900b61b58011000100a60b681e2804b0094009402384b2004a010ca0b0b99007648e88f712dd002e011866b003a188451d800b0e0a0e1453c401d8dce0074351800b0e0a0e143358131004200a403980cd006900a600982fd01b2002c382835b0df600a418082ed03c2252c1548138805308ec5278901099a013c23b81f3045d00860058028803b00740ca8000803b002c382806b00161c14373835b0042212446984d3088a065c08b83e5001600840ca87050d2219c409986e710920d6c48988d3022e1334269841b085e0cfc47f814f0be6034c06f88870c41002e2e2800b0be600cc335805b00ba00b44528012801700742e281330016004c4e786d0803b007434840358be620b457d86d08053171400585f30da200a4382838511c21b9a010c03d0e09002e005804d0045002e005803d0d45002e010816b079e0244010800b00aa00ea010c03500170084011826501161c1406686fb00161712010c5c5105a1b4401b802100c500d637d80350b8900b62e286d1005a0184014ca3b005220b2016c5f305e6171400980390d2228ec416816504fe099c03c86a3005a1c1201cc6d10be600cc4fc40238d22008c472803908410156066882d0c4219ac53388c3054a013600e870480771a440e28620807311ac5a440358da20a3c026803b0be6026c01a8a3b00aa1c1401c80af0e162a5a02ac0550da100e601c806280c31a444df86e680ab0184373403b8da228ec01d869100a30e2401b89b680770134147803b00a901363688b29009a1c1401b8051003a018e514869080a31b44310803716521af420485f2809b01341c28b470d79013613986e68077007438282710da228ec01d86bd05f60ab201dc22b0141008602c826501b201a457b84bd113d002e043826b0016004c026805902be01f401081a503ca25b2005c6d10436002c2f940398cd60f240b18a3b010e17cc04886d1002600e4452402d832a0934031803b0d22059417f80d9005a01ac51f8657140d00f601e819500020144035c1750cd501461c28903088a2a8401486bc807b06543488639007a065431c8902807b0e2421d844511122a8c38082b1007a079c416838c807b1b9c1ad83ab06022b2c1c6403b874a053401d40238046171200ec3a5013a188400e86a300d6004c02e832d00a21af403d8443090600f203dc26500b2059c03d891480d70274310801d0d46) (ReplayFast.packedGroup 5 0xec401b80070b3205ac010802900fd001e00183b1006e0e242bd8007070a09142c2400780060e2c03389ef007d000e00189ef0015000e0008013001600dc00187c3007a001c1ba85bd0b3e00242cc8045055e2d1c180848704da28ac0944009801600f401b85bd0026167c1158017001205a412285c7001e09c422385c2802f002c01b859101661622009c00b006e005c0098001079a019c20e80ab0b31004e009800a802f00dc51c801380d227ba005ca1d05ee002c2fd800105e6001c13d860d0086165c4c7400b80020bd41798a37001609ec021859f00020bcc51b82f5001609ec02188b715dd002e0018641008627e44e4846d084604ec097862910a62512004c001079a0bf401240038026000c0048583007a113400581c080131e640008003004e1edc0038057003a002412187bb036e1e840ee801703be1e92005c013000603f4005402780020754003402380ae000200ec023004e05a400e40278046002436380130dca009c30780b506060b4c09e40278046000c2d280330bb5008e0018023006e0a22011c001000e013421887a4803b000400983cd0dca017c323401387b60002005c08f018900260318000800700bc029800100060f340178087012e0024005801d002619142ca820d0c9d007600486e8802700242e380010016002400183cd010e01bc0b5804b00821dd4357400b801200bc053816b0d9a1b8c333804b0b810026001802f014e0e1400486cd00160bd400e8013005e029c001800900160074366816b009616f200ec2f50d9a194c054858e802729f42d8400b800200bc05386cd079a021c0b5863f0b3a012c358400980020f6c0098003079a00bc053808700de05ac005826d0011004e1ac835b0dc9002e000801d000600bc1ed83cd014e021c037816b0026002443087e706b2002a009c00107b6000c1e6802f014e021c04b805504e60234181863d004200a4009849f06862d2a00ec00107b6000c1e6802f014e021c037816b06ba00241368271004a00840148013030e00d2004c097052a264c242816f1112283400488610fce002e1158026801300e41518021005205741a58030800700bc053809700060c0400483850016022417a86cd0d1a1164266839f00a2163a005c00900060c04039802f014e025c00083cd00161b34346859d00ca016c028400b80020f34011801d0b32002c2c5402380020f3433c863b00170d740bc800b00b60c7a00ec001070a0f3401b849b00b62872004c009000200bc05380970b3217041c480891686168a004c001079a0edc33680111512016c53e40038002018400089db0682277400e80c700061b9400480470046))) (q (q (ReplayFast.packedGroup 4 0x1c37280010df209cc3814007803e21a400380c1007a2042003c86b00ae2ccc1818001000e0bf400080c700b200741a082ea80b30e54078800680af073402682170751007e00f805710d60ad40e6885680af2b4c3308ac6803f007c02680c5107e005418d82b910d6198442b400d8036261a001c00300190156001860080a7000c0c840518006091a027c0030f3d013600187ca8097000c48b404980060392023c0030dfd011600186728083000c31b403f80060caa01ec00312450006257800080770e0c00040398702000201bc249000100d6450800080670f2c000403186ce0002017c0030c6100a6001812a804f000c057402585b20002011c003025900861be8000803b0dfc000401980061a9a00bc003028d004e0018098802305b4040400f80060d22005c0190539002600080030012004416c82c50016003a008c8630006203c06780cb010620f2007c0030012171c16285c3107a0c0c4918864801720f40fc812a8013002401d87b880130004001880f10be09240ee8a1710c602fc0658014800f000c13c8095025a2032001c0030b520004003800300461b341e680110d86192c09a82810cfe021c2ef400780061aac00380030d85001e00180230d9a08ac2d480110c960e1414080490166177c03682fd0c25000e00183870712) (ReplayFast.packedGroup 3 0x14025804d007a014c490801500120fbc1a2805100390056002804d03ae014401a4009800221345998040800b001c105800700660a3c00f81db03ae000401580a301de0a9c597829d05ba00a442680090036005400c802d135a081c0f8822d000a118a016c00101aa0112014c0470ec50016002817702f600ba00fc80500371ca4018801d07220e54089401980020064006803d0046012c029884d00362174020401b803200344b3803d009a07345994019801a000400d8019024220fa00dc0c30002005405e866c800f001c006c0250071001e000800710ce006c00680290752000400d82a30e1e249c021802c800f)) (q (ReplayFast.packedGroup 2 0x7740618804800b000c4f7802700261e82001c0370003001c01d8005000208cc30682cf045200641c289bb001a0014114800100320e14181800313020bdc30f40058032001c00580090009002e0008023086201544054009806609b413a800a800b00040118019001e202c5708a09007d0006006801b0002) (ReplayFast.packedGroup 1 0x2e000c0028001006200940248020800300140018001009e013402580231242105c00840018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15584 : (runProg 6 (evenMask 217) (s15584,get4 s15584 0) p15584).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 54] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h44 h46 h50 h56 h64 h68 h72 h76 h84 h90 h91 h106 h107 h114 h117 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z188 u67 67) 68) u72 72) u76 76) u84 84)
  have u100 := (R (R (R (R u68 (R Z192 u67 67) 68) u72 72) u76 76) u84 84)
  have u36 := (R u100 Z1818 100)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u75 := (R (R (R (R (R Z543 u67 67) u73 73) u76 76) u91 91) u107 107)
  have good : Claims4 f s15584 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z7451 u28 28),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1975 u70 70) u98 98),Z3452,(R Z5238 u107 107)⟩,⟨(R (R Z704 u70 70) u74 74),Z2437,Z3754,(R Z5550 u106 106)⟩,⟨(R u7 Z1149 7),Z2825,(R Z4195 u91 91),(R (R Z5855 u50 50) u114 114)⟩,⟨Z1583,Z3121,(R (R (R Z4745 u50 50) u76 76) u114 114),(R Z7006 u70 70)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R Z7590 u28 28),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72)⟩,(R u71 Z2019 71),Z3569,(R (R Z5301 u50 50) u114 114)⟩,⟨Z779,Z2503,Z3833,(R (R Z5632 u50 50) u114 114)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R u56 Z2897 56),(R (R Z4335 u91 91) u107 107),(R Z6562 u28 28)⟩,⟨Z1638,(R u126 Z3209 126),(R Z4854 u76 76),(R (R Z7072 u28 28) u74 74)⟩⟩,⟨⟨⟨Z503,(R Z7695 u28 28),Z503,Z503⟩,Z2204,Z3617,(R (R (R Z5458 u50 50) u91 91) u114 114)⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),Z2646,Z3876,(R (R Z5753 u106 106) u107 107)⟩,⟨(R Z1363 u28 28),(R u121 Z2955 121),Z4443,(R Z6923 u70 70)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u50 50),(R Z3261 u125 125),(R Z4888 u76 76),(R (R Z7141 u44 44) u74 74)⟩⟩,⟨⟨⟨(R (R Z651 u69 69) u73 73),(R Z7760 u28 28),(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u126 Z2377 126),Z3679,(R Z5487 u91 91)⟩,⟨Z1079,(R u117 Z2755 117),(R (R Z4015 u76 76) u107 107),(R Z5797 u107 107)⟩,⟨(R Z1498 u125 125),(R u57 Z3033 57),(R Z4619 u107 107),(R Z6977 u70 70)⟩,⟨Z1871,Z3339,(R Z5016 u106 106),(R Z7226 u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z7508 u44 44) u82 82),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u7 Z1984 7),Z3458,Z5246⟩,⟨(R u7 Z723 7),(R Z2449 u107 107),Z3760,Z5561⟩,⟨(R u71 Z1165 71),(R u117 Z2863 117),(R Z4215 u106 106),(R Z6099 u70 70)⟩,⟨(R Z1600 u91 91),(R u62 (R u57 Z3131 57) 62),(R (R (R Z4778 u50 50) u76 76) u114 114),(R Z7028 u70 70)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z7594 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z2030,Z3575,(R (R (R Z5425 u50 50) u91 91) u114 114)⟩,⟨(R (R Z805 u72 72) u76 76),Z2507,Z3858,Z5652⟩,⟨(R (R Z1232 u72 72) u120 120),(R (R u56 Z2904 56) u64 64),(R Z4367 u91 91),(R (R Z6889 u70 70) u74 74)⟩,⟨Z1644,(R Z3232 u64 64),(R (R (R (R Z4862 u50 50) u76 76) u106 106) u114 114),(R (R Z7097 u28 28) u74 74)⟩⟩,⟨⟨⟨Z547,(R Z7728 u44 44),Z547,Z547⟩,(R u100 Z2285 100),Z3632,(R (R Z5465 u91 91) u106 106)⟩,⟨(R u20 Z971 20),Z2662,Z3880,(R (R (R Z5762 u50 50) u106 106) u114 114)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R u121 Z2962 121),Z4523,(R Z6929 u70 70)⟩,⟨(R Z1788 u36 36),(R u126 Z3294 126),(R Z4897 u76 76),(R (R Z7154 u44 44) u74 74)⟩⟩,⟨⟨⟨Z663,(R (R Z7764 u28 28) u44 44),Z663,Z663⟩,(R u126 Z2390 126),Z3710,(R (R (R Z5494 u50 50) u91 91) u114 114)⟩,⟨(R Z1100 u30 30),(R (R u117 Z2766 117) u125 125),(R Z4043 u76 76),(R (R (R Z5806 u50 50) u107 107) u114 114)⟩,⟨(R u126 Z1541 126),(R u121 Z3055 121),Z4643,(R (R Z6982 u28 28) u70 70)⟩,⟨(R u117 Z1911 117),Z3375,Z5029,(R (R Z7255 u28 28) u75 75)⟩⟩⟩,⟨⟨⟨⟨Z267,(R (R (R Z7527 u28 28) u44 44) u82 82),Z267,Z267⟩,(R u7 Z1996 7),Z3528,(R Z5269 u106 106)⟩,⟨(R u71 Z745 71),Z2463,Z3773,(R (R Z5575 u50 50) u114 114)⟩,⟨(R u71 Z1172 71),Z2869,(R (R Z4229 u50 50) u114 114),Z6271⟩,⟨(R Z1604 u91 91),(R u126 Z3201 126),(R (R (R (R Z4807 u50 50) u76 76) u91 91) u114 114),(R Z7035 u70 70)⟩⟩,⟨⟨⟨(R u26 Z450 26),(R Z7627 u44 44),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u100 Z2061 100),Z3593,(R Z5432 u91 91)⟩,⟨(R u1 Z814 1),(R u121 (R u117 Z2544 117) 121),Z3862,(R Z5718 u107 107)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R u57 Z2943 57),(R Z4387 u107 107),(R (R Z6896 u70 70) u74 74)⟩,⟨Z1654,Z3246,(R (R Z4869 u76 76) u107 107),(R (R Z7103 u44 44) u74 74)⟩⟩,⟨⟨⟨Z609,(R (R Z7742 u28 28) u98 98),Z609,Z609⟩,(R Z2318 u46 46),Z3644,(R (R Z5473 u91 91) u107 107)⟩,⟨(R (R u20 Z992 20) u28 28),(R u56 Z2671 56),Z3885,(R (R (R Z5777 u50 50) u106 106) u114 114)⟩,⟨(R Z1470 u30 30),(R u57 Z3019 57),(R (R Z4555 u106 106) u107 107),(R Z6945 u70 70)⟩,⟨(R u100 Z1850 100),(R Z3315 u120 120),(R Z4969 u106 106),(R (R Z7167 u44 44) u74 74)⟩⟩,⟨⟨⟨(R (R Z678 u30 30) u46 46),(R Z7768 u28 28),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,Z2404,Z3719,(R Z5508 u91 91)⟩,⟨(R Z1124 u82 82),(R (R u117 Z2771 117) u125 125),Z4071,(R (R Z5823 u50 50) u114 114)⟩,⟨Z1554,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4671,(R Z6990 u70 70)⟩,⟨Z1928,Z3386,(R (R Z5042 u50 50) u114 114),(R Z7322 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u7 Z317 7),(R (R Z7548 u44 44) u82 82),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u71 Z2012 71),Z3563,(R Z5280 u107 107)⟩,⟨Z770,Z2482,Z3827,(R (R Z5602 u50 50) u114 114)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R u56 Z2884 56),(R Z4315 u91 91),Z6471⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R u126 Z3205 126),(R (R (R Z4820 u50 50) u76 76) u114 114),(R (R (R Z7043 u28 28) u74 74) u75 75)⟩⟩,⟨⟨⟨(R u26 Z459 26),Z7657,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u57 Z2089 57),Z3613,(R Z5441 u91 91)⟩,⟨(R u20 Z921 20),Z2623,Z3868,(R (R Z5732 u50 50) u114 114)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u121 Z2949 121),Z4427,(R (R Z6908 u70 70) u75 75)⟩,⟨Z1658,Z3257,(R Z4876 u76 76),(R (R Z7132 u28 28) u74 74)⟩⟩,⟨⟨⟨Z635,(R Z7752 u28 28),Z635,Z635⟩,(R Z2342 u125 125),Z3672,(R (R Z5480 u91 91) u107 107)⟩,⟨(R u117 Z1058 117),(R u100 Z2700 100),(R Z3995 u76 76),(R (R (R Z5790 u50 50) u107 107) u114 114)⟩,⟨Z1487,(R u57 Z3029 57),(R Z4587 u106 106),(R Z6971 u70 70)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z3325,(R (R Z5006 u50 50) u114 114),(R (R (R Z7211 u44 44) u75 75) u82 82)⟩⟩,⟨⟨⟨(R (R Z700 u70 70) u74 74),(R Z7844 u44 44),(R (R Z700 u70 70) u74 74),(R (R Z700 u70 70) u74 74)⟩,Z2429,Z3737,(R Z5532 u106 106)⟩,⟨(R (R Z1128 u70 70) u82 82),(R u62 Z2792 62),Z4091,(R (R Z5838 u50 50) u114 114)⟩,⟨Z1566,Z3117,(R Z4734 u76 76),(R (R Z6996 u28 28) u70 70)⟩,⟨(R Z1971 u98 98),Z3430,(R Z5214 u91 91),(R Z7413 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7483 u44 44),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1976 u70 70) u98 98),Z3454,(R (R Z5241 u50 50) u114 114)⟩,⟨(R u7 Z707 7),Z2441,Z3756,(R (R (R Z5553 u50 50) u107 107) u114 114)⟩,⟨(R u71 Z1158 71),(R u56 Z2830 56),Z4199,(R (R Z5856 u50 50) u114 114)⟩,⟨Z1588,Z3123,(R Z4746 u76 76),(R Z7019 u70 70)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7591 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u71 Z2021 71),Z3570,(R (R Z5302 u50 50) u114 114)⟩,⟨Z787,Z2504,Z3835,(R (R Z5641 u50 50) u114 114)⟩,⟨Z1210,(R (R u56 Z2899 56) u64 64),(R Z4339 u91 91),(R Z6675 u44 44)⟩,⟨Z1640,(R u126 (R Z3210 u125 125) 126),(R Z4858 u76 76),(R (R Z7078 u44 44) u74 74)⟩⟩,⟨⟨⟨Z512,Z7699,Z512,Z512⟩,Z2207,Z3618,(R Z5459 u91 91)⟩,⟨(R (R (R (R Z967 u67 67) u81 81) u84 84) u91 91),Z2658,Z3877,(R (R (R (R Z5755 u50 50) u106 106) u107 107) u114 114)⟩,⟨(R Z1364 u28 28),(R u121 Z2956 121),(R (R Z4447 u50 50) u114 114),(R Z6926 u70 70)⟩,⟨Z1765,(R Z3263 u125 125),(R (R (R Z4889 u50 50) u76 76) u114 114),(R (R Z7146 u74 74) u98 98)⟩⟩,⟨⟨⟨Z652,(R Z7761 u28 28),Z652,Z652⟩,(R u126 Z2382 126),Z3689,(R (R (R Z5488 u50 50) u91 91) u114 114)⟩,⟨Z1082,(R u117 Z2758 117),(R Z4019 u76 76),(R Z5801 u107 107)⟩,⟨(R u126 Z1530 126),(R u57 Z3034 57),Z4621,(R (R Z6978 u44 44) u70 70)⟩,⟨(R Z1894 u53 53),Z3341,(R Z5020 u106 106),(R (R Z7244 u44 44) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7512 u28 28) u82 82),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u7 Z1987 7),Z3469,Z5261⟩,⟨(R u71 Z733 71),(R Z2450 u107 107),Z3761,Z5564⟩,⟨(R u71 Z1167 71),(R u117 Z2864 117),(R Z4219 u107 107),(R Z6111 u74 74)⟩,⟨(R Z1601 u91 91),(R u62 Z3181 62),(R (R Z4802 u76 76) u91 91),(R Z7030 u70 70)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7595 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u56 Z2044 56),Z3579,(R Z5426 u91 91)⟩,⟨(R (R Z806 u72 72) u76 76),(R u57 Z2521 57),Z3859,(R (R (R Z5711 u50 50) u106 106) u114 114)⟩,⟨(R (R (R Z1233 u72 72) u84 84) u120 120),(R u57 Z2938 57),Z4371,(R (R Z6890 u70 70) u74 74)⟩,⟨Z1649,(R Z3233 u64 64),(R (R Z4863 u76 76) u106 106),(R (R Z7099 u74 74) u98 98)⟩⟩,⟨⟨⟨(R (R Z569 u28 28) u44 44),(R Z7729 u44 44),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R (R Z2291 u76 76) u106 106) u107 107),Z3633,(R (R (R (R Z5467 u50 50) u91 91) u106 106) u114 114)⟩,⟨(R u20 Z974 20),Z2664,Z3881,(R Z5766 u106 106)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R u121 Z2963 121),(R (R Z4529 u50 50) u114 114),(R Z6930 u70 70)⟩,⟨(R u100 Z1797 100),(R u126 Z3302 126),(R Z4927 u106 106),(R Z7156 u74 74)⟩⟩,⟨⟨⟨(R Z674 u46 46),(R (R Z7765 u28 28) u44 44),(R Z674 u46 46),(R Z674 u46 46)⟩,(R u126 Z2394 126),Z3713,(R (R (R Z5497 u50 50) u91 91) u114 114)⟩,⟨(R Z1101 u30 30),(R (R u117 Z2767 117) u125 125),Z4055,(R Z5810 u107 107)⟩,⟨(R u126 Z1542 126),Z3071,Z4647,(R Z6987 u70 70)⟩,⟨(R (R Z1919 u69 69) u97 97),Z3382,(R (R Z5030 u50 50) u114 114),(R (R Z7256 u28 28) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R Z268 u2 2),(R (R Z7528 u28 28) u82 82),(R Z268 u2 2),(R Z268 u2 2)⟩,(R u7 Z1997 7),Z3531,(R (R (R Z5271 u50 50) u106 106) u114 114)⟩,⟨(R u71 Z746 71),(R (R (R Z2475 u44 44) u46 46) u64 64),Z3820,(R (R Z5576 u50 50) u114 114)⟩,⟨(R u71 Z1174 71),(R Z2876 u120 120),(R (R Z4231 u50 50) u114 114),(R (R Z6362 u28 28) u82 82)⟩,⟨(R Z1605 u91 91),(R u126 Z3202 126),(R (R Z4808 u76 76) u91 91),(R Z7036 u70 70)⟩⟩,⟨⟨⟨(R u26 Z452 26),(R Z7628 u44 44),(R u26 Z452 26),(R u26 Z452 26)⟩,(R u100 Z2067 100),Z3594,(R Z5435 u91 91)⟩,⟨(R u26 (R u20 Z866 20) 26),Z2613,Z3863,(R (R (R Z5719 u50 50) u107 107) u114 114)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R u57 Z2944 57),(R (R Z4397 u50 50) u114 114),(R (R (R Z6897 u44 44) u70 70) u74 74)⟩,⟨Z1655,Z3254,(R (R (R (R Z4870 u50 50) u76 76) u107 107) u114 114),(R (R Z7124 u44 44) u74 74)⟩⟩,⟨⟨⟨Z620,(R (R Z7743 u28 28) u98 98),Z620,Z620⟩,(R Z2319 u46 46),Z3645,(R (R Z5474 u91 91) u107 107)⟩,⟨Z1023,(R u56 (R u20 Z2673 20) 56),Z3886,(R (R (R Z5778 u50 50) u106 106) u114 114)⟩,⟨(R Z1471 u30 30),(R u57 Z3020 57),(R Z4559 u106 106),(R (R (R Z6955 u44 44) u70 70) u82 82)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z3317,(R (R Z4973 u50 50) u114 114),(R (R Z7169 u44 44) u74 74)⟩⟩,⟨⟨⟨Z681,(R (R Z7808 u44 44) u98 98),Z681,Z681⟩,Z2407,Z3722,(R (R Z5515 u50 50) u114 114)⟩,⟨(R (R Z1125 u70 70) u82 82),Z2772,Z4079,(R (R Z5826 u50 50) u114 114)⟩,⟨Z1557,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z4675 u50 50) u114 114),(R Z6991 u70 70)⟩,⟨Z1931,Z3388,(R (R Z5045 u50 50) u114 114),Z7347⟩⟩⟩,⟨⟨⟨⟨(R u71 Z330 71),(R (R Z7561 u44 44) u82 82),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z2013 71),Z3564,(R (R Z5286 u50 50) u114 114)⟩,⟨Z771,Z2487,Z3829,(R (R (R Z5611 u50 50) u106 106) u114 114)⟩,⟨(R u20 Z1193 20),(R u56 Z2885 56),(R Z4319 u91 91),(R Z6494 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R u126 Z3206 126),(R (R (R Z4832 u50 50) u76 76) u114 114),(R (R Z7046 u74 74) u75 75)⟩⟩,⟨⟨⟨(R Z462 u2 2),Z7673,(R Z462 u2 2),(R Z462 u2 2)⟩,(R u57 Z2095 57),Z3614,(R (R Z5454 u91 91) u106 106)⟩,⟨(R u20 Z924 20),Z2625,Z3873,(R (R Z5738 u50 50) u114 114)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u121 Z2951 121),(R Z4431 u106 106),(R Z6920 u70 70)⟩,⟨(R u1 Z1663 1),(R Z3258 u125 125),(R (R (R Z4877 u50 50) u76 76) u114 114),(R (R Z7134 u28 28) u74 74)⟩⟩,⟨⟨⟨Z641,(R Z7753 u28 28),Z641,Z641⟩,(R Z2344 u125 125),Z3674,(R Z5481 u91 91)⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z3999 u76 76),(R Z5791 u107 107)⟩,⟨(R Z1495 u125 125),(R u57 Z3030 57),(R Z4591 u107 107),(R Z6973 u70 70)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z3333,(R (R Z5012 u106 106) u107 107),(R (R Z7217 u28 28) u75 75)⟩⟩,⟨⟨⟨(R Z701 u74 74),(R Z7845 u44 44),(R Z701 u74 74),(R Z701 u74 74)⟩,Z2430,Z3738,(R (R Z5536 u50 50) u114 114)⟩,⟨(R u7 Z1139 7),(R u126 (R u117 Z2806 117) 126),Z4095,(R (R Z5841 u50 50) u114 114)⟩,⟨Z1572,Z3118,(R Z4737 u76 76),(R (R Z6999 u28 28) u70 70)⟩,⟨(R (R Z1972 u70 70) u98 98),Z3433,(R (R (R Z5216 u50 50) u91 91) u114 114),(R Z7419 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z7491 u28 28) u82 82),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1977,Z3455,Z5242⟩,⟨(R u7 Z710 7),Z2443,Z3758,(R Z5558 u107 107)⟩,⟨(R u71 Z1161 71),(R Z2851 u53 53),Z4203,(R (R Z5862 u50 50) u114 114)⟩,⟨Z1589,(R u62 (R u57 Z3125 57) 62),(R Z4750 u76 76),(R Z7024 u70 70)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7592 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z2022 71),Z3572,(R (R Z5422 u91 91) u107 107)⟩,⟨Z794,Z2505,Z3837,(R (R Z5642 u50 50) u114 114)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R u56 Z2900 56) u64 64),(R Z4343 u91 91),(R (R (R Z6887 u70 70) u74 74) u82 82)⟩,⟨Z1642,Z3211,(R (R (R Z4859 u76 76) u106 106) u107 107),(R (R (R Z7085 u28 28) u74 74) u82 82)⟩⟩,⟨⟨⟨Z514,(R Z7723 u44 44),Z514,Z514⟩,(R Z2210 u44 44),Z3619,(R Z5463 u91 91)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z2660,Z3878,(R (R Z5756 u106 106) u107 107)⟩,⟨(R Z1365 u28 28),(R u121 Z2957 121),Z4467,(R Z6927 u70 70)⟩,⟨Z1779,(R u126 Z3291 126),(R (R (R Z4892 u50 50) u76 76) u114 114),(R (R Z7147 u74 74) u98 98)⟩⟩,⟨⟨⟨Z653,(R Z7762 u28 28),Z653,Z653⟩,(R u126 Z2384 126),Z3707,(R Z5489 u91 91)⟩,⟨Z1088,(R u117 Z2761 117),(R Z4023 u76 76),(R (R (R Z5802 u50 50) u107 107) u114 114)⟩,⟨(R u126 Z1535 126),(R u121 Z3045 121),Z4623,(R Z6979 u70 70)⟩,⟨Z1899,Z3372,(R Z5021 u107 107),(R (R Z7252 u28 28) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7518 u44 44) u82 82),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u7 Z1990 7),Z3512,(R (R Z5262 u50 50) u114 114)⟩,⟨(R u71 Z739 71),(R Z2452 u107 107),Z3762,(R (R Z5566 u50 50) u114 114)⟩,⟨(R u71 Z1169 71),(R u117 Z2865 117),Z4223,(R (R Z6130 u28 28) u74 74)⟩,⟨(R Z1602 u91 91),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R (R Z4804 u76 76) u91 91) u107 107),(R (R Z7033 u44 44) u70 70)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z7596 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z2052 u36 36),Z3589,(R Z5429 u91 91)⟩,⟨(R (R Z809 u72 72) u76 76),(R u57 Z2522 57),Z3860,(R Z5712 u106 106)⟩,⟨(R (R (R Z1234 u72 72) u84 84) u120 120),(R u57 Z2940 57),Z4379,(R (R (R Z6893 u70 70) u74 74) u98 98)⟩,⟨Z1652,(R Z3234 u64 64),(R (R Z4867 u76 76) u106 106),(R Z7100 u74 74)⟩⟩,⟨⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R (R Z7737 u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,Z2295,Z3635,(R (R Z5468 u91 91) u106 106)⟩,⟨(R u20 Z977 20),Z2665,Z3882,(R (R (R Z5768 u50 50) u106 106) u114 114)⟩,⟨Z1447,(R u126 (R u121 Z2992 121) 126),(R (R Z4531 u50 50) u114 114),(R Z6931 u70 70)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u107 107),(R u126 Z3303 126),(R (R Z4931 u50 50) u114 114),(R Z7158 u74 74)⟩⟩,⟨⟨⟨(R (R Z676 u30 30) u46 46),(R Z7766 u28 28),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z2401,Z3715,(R (R (R Z5498 u50 50) u91 91) u114 114)⟩,⟨(R Z1102 u30 30),(R (R u117 Z2769 117) u125 125),(R Z4063 u91 91),(R (R Z5817 u50 50) u114 114)⟩,⟨(R u126 Z1546 126),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z4651 u50 50) u114 114),(R (R Z6988 u44 44) u70 70)⟩,⟨Z1924,Z3384,Z5034,(R (R Z7283 u44 44) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R Z269 u2 2),(R (R Z7529 u28 28) u82 82),(R Z269 u2 2),(R Z269 u2 2)⟩,(R u71 Z2007 71),Z3533,(R Z5277 u107 107)⟩,⟨(R u71 Z751 71),(R (R (R Z2477 u44 44) u46 46) u64 64),Z3823,Z5580⟩,⟨(R u71 Z1175 71),(R u56 Z2879 56),Z4247,(R (R Z6386 u44 44) u82 82)⟩,⟨Z1606,(R u126 Z3203 126),(R (R Z4812 u76 76) u91 91),(R (R Z7040 u74 74) u75 75)⟩⟩,⟨⟨⟨Z453,(R Z7639 u44 44),Z453,Z453⟩,(R (R Z2080 u72 72) u120 120),Z3595,(R (R (R Z5437 u50 50) u91 91) u114 114)⟩,⟨(R u26 (R u20 Z875 20) 26),Z2619,Z3864,(R Z5720 u107 107)⟩,⟨(R u57 Z1248 57),(R u57 Z2947 57),(R (R Z4399 u50 50) u114 114),(R (R Z6899 u70 70) u74 74)⟩,⟨Z1656,Z3255,(R (R Z4871 u76 76) u107 107),(R (R (R Z7129 u28 28) u74 74) u98 98)⟩⟩,⟨⟨⟨Z628,(R (R Z7746 u28 28) u98 98),Z628,Z628⟩,(R Z2320 u46 46),Z3651,(R (R (R (R Z5475 u50 50) u91 91) u107 107) u114 114)⟩,⟨Z1051,(R u20 Z2675 20),(R Z3975 u76 76),(R Z5782 u106 106)⟩,⟨(R Z1472 u30 30),(R u57 Z3021 57),(R (R (R Z4567 u50 50) u106 106) u114 114),(R (R Z6961 u28 28) u70 70)⟩,⟨(R u100 (R u68 Z1853 68) 100),Z3319,Z4983,(R Z7170 u74 74)⟩⟩,⟨⟨⟨Z682,Z7822,Z682,Z682⟩,Z2413,Z3733,Z5516⟩,⟨(R Z1126 u70 70),(R u62 (R u56 Z2786 56) 62),(R Z4083 u106 106),(R (R Z5827 u50 50) u114 114)⟩,⟨Z1560,Z3107,(R (R Z4687 u50 50) u114 114),(R (R (R Z6993 u28 28) u70 70) u98 98)⟩,⟨Z1937,Z3415,(R (R Z5046 u50 50) u114 114),Z7387⟩⟩⟩,⟨⟨⟨⟨(R u71 Z331 71),(R Z7578 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z2016 71),Z3566,(R (R Z5292 u50 50) u114 114)⟩,⟨Z774,Z2501,Z3830,(R (R (R Z5619 u50 50) u107 107) u114 114)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R u56 Z2888 56),(R Z4327 u91 91),(R Z6495 u28 28)⟩,⟨Z1635,(R u126 Z3207 126),(R Z4852 u76 76),(R (R (R Z7049 u44 44) u74 74) u75 75)⟩⟩,⟨⟨⟨Z497,(R Z7692 u28 28),Z497,Z497⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),Z3615,(R (R Z5455 u91 91) u107 107)⟩,⟨(R u20 Z926 20),Z2629,Z3874,(R (R Z5741 u50 50) u114 114)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u121 Z2952 121),(R Z4435 u107 107),(R Z6921 u70 70)⟩,⟨(R u1 Z1666 1),(R Z3259 u125 125),(R (R (R Z4883 u50 50) u76 76) u114 114),(R (R Z7135 u28 28) u74 74)⟩⟩,⟨⟨⟨(R (R Z646 u69 69) u73 73),(R Z7754 u28 28),(R (R Z646 u69 69) u73 73),(R (R Z646 u69 69) u73 73)⟩,(R Z2345 u125 125),Z3675,(R (R (R Z5482 u50 50) u91 91) u114 114)⟩,⟨Z1076,(R u117 Z2748 117),(R Z4007 u76 76),(R Z5794 u107 107)⟩,⟨(R Z1496 u125 125),(R u57 Z3031 57),(R Z4595 u107 107),(R Z6975 u70 70)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z3335,(R Z5013 u106 106),(R (R Z7223 u44 44) u75 75)⟩⟩,⟨⟨⟨(R Z702 u70 70),(R Z7851 u44 44),(R Z702 u70 70),(R Z702 u70 70)⟩,Z2431,Z3739,(R (R Z5542 u106 106) u107 107)⟩,⟨(R u7 Z1146 7),(R u126 (R u117 Z2807 117) 126),(R (R Z4099 u50 50) u114 114),(R (R Z5842 u50 50) u114 114)⟩,⟨Z1581,Z3119,(R (R Z4742 u76 76) u107 107),(R Z7002 u70 70)⟩,⟨(R (R Z1973 u70 70) u98 98),Z3445,(R (R Z5229 u50 50) u114 114),(R Z7440 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z7497 u44 44) u82 82),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1981 7),Z3456,Z5245⟩,⟨(R u7 Z714 7),(R Z2448 u107 107),Z3759,(R (R Z5560 u50 50) u114 114)⟩,⟨(R u71 Z1163 71),(R u117 Z2862 117),Z4211,(R Z6079 u70 70)⟩,⟨Z1594,(R u62 (R u57 Z3130 57) 62),(R (R Z4774 u76 76) u106 106),(R (R Z7027 u44 44) u70 70)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z7593 u28 28) u44 44),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z2023 71),Z3574,(R Z5423 u91 91)⟩,⟨Z800,Z2506,Z3854,Z5646⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R u56 Z2902 56) u64 64),(R (R (R Z4347 u50 50) u91 91) u114 114),(R (R Z6888 u70 70) u74 74)⟩,⟨Z1643,Z3231,(R (R Z4860 u76 76) u106 106),(R (R (R Z7091 u44 44) u74 74) u82 82)⟩⟩,⟨⟨⟨Z515,(R Z7727 u44 44),Z515,Z515⟩,(R Z2212 u44 44),Z3620,(R (R (R Z5464 u91 91) u106 106) u107 107)⟩,⟨(R (R (R Z969 u67 67) u81 81) u91 91),Z2661,Z3879,(R (R Z5760 u106 106) u107 107)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R u121 Z2961 121),(R Z4515 u106 106),(R (R Z6928 u44 44) u70 70)⟩,⟨(R Z1787 u36 36),(R u126 Z3293 126),(R (R (R Z4893 u50 50) u76 76) u114 114),(R (R (R Z7148 u44 44) u74 74) u98 98)⟩⟩,⟨⟨⟨Z657,(R (R Z7763 u28 28) u44 44),Z657,Z657⟩,(R u126 Z2388 126),Z3708,(R Z5493 u91 91)⟩,⟨(R Z1097 u30 30),(R u117 Z2764 117),(R (R (R Z4027 u50 50) u76 76) u114 114),(R (R (R Z5805 u50 50) u107 107) u114 114)⟩,⟨(R u126 Z1536 126),(R u121 Z3046 121),(R (R Z4627 u50 50) u114 114),(R Z6981 u70 70)⟩,⟨(R u117 Z1905 117),Z3373,(R (R (R Z5023 u50 50) u107 107) u114 114),(R (R Z7254 u28 28) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7526 u28 28) u82 82),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u7 Z1995 7),Z3527,(R (R Z5268 u106 106) u107 107)⟩,⟨(R u71 Z740 71),Z2454,Z3763,(R (R Z5572 u50 50) u114 114)⟩,⟨(R u71 Z1171 71),(R u117 Z2866 117),Z4227,Z6247⟩,⟨Z1603,(R u126 Z3200 126),(R (R Z4806 u76 76) u91 91),(R Z7034 u70 70)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z7623 u44 44),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u100 Z2057 100),Z3591,(R Z5430 u91 91)⟩,⟨(R (R Z810 u72 72) u76 76),(R (R Z2530 u50 50) u53 53),Z3861,(R Z5716 u106 106)⟩,⟨Z1235,(R u57 Z2941 57),(R Z4383 u106 106),(R (R Z6895 u70 70) u74 74)⟩,⟨Z1653,Z3245,(R (R Z4868 u76 76) u107 107),(R Z7102 u74 74)⟩⟩,⟨⟨⟨Z599,(R Z7739 u28 28),Z599,Z599⟩,(R Z2316 u46 46),Z3642,(R (R Z5472 u91 91) u106 106)⟩,⟨(R u20 Z983 20),Z2666,Z3883,(R (R (R Z5774 u50 50) u106 106) u114 114)⟩,⟨(R Z1469 u30 30),Z3018,Z4551,(R Z6935 u70 70)⟩,⟨(R u100 Z1849 100),(R u126 Z3306 126),(R (R (R Z4960 u50 50) u91 91) u114 114),(R (R Z7163 u44 44) u74 74)⟩⟩,⟨⟨⟨(R (R Z677 u30 30) u46 46),(R Z7767 u28 28),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z2402,Z3716,(R Z5502 u91 91)⟩,⟨(R (R Z1123 u70 70) u82 82),(R (R u117 Z2770 117) u125 125),Z4067,Z5818⟩,⟨Z1553,(R (R (R Z3093 u28 28) u58 58) u64 64),Z4667,(R Z6989 u70 70)⟩,⟨Z1925,Z3385,(R (R Z5036 u50 50) u114 114),(R (R Z7287 u44 44) u75 75)⟩⟩⟩,⟨⟨⟨⟨(R Z270 u2 2),(R (R Z7535 u44 44) u82 82),(R Z270 u2 2),(R Z270 u2 2)⟩,(R u71 Z2010 71),Z3534,(R (R (R Z5279 u50 50) u107 107) u114 114)⟩,⟨Z758,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3824,Z5586⟩,⟨Z1182,(R u56 Z2881 56),Z4251,(R Z6394 u82 82)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z3204 126),(R (R Z4816 u76 76) u106 106),(R (R Z7042 u74 74) u75 75)⟩⟩,⟨⟨⟨(R u26 Z456 26),Z7654,(R u26 Z456 26),(R u26 Z456 26)⟩,(R u57 Z2086 57),Z3596,(R Z5438 u91 91)⟩,⟨Z917,Z2620,Z3866,(R (R Z5726 u50 50) u114 114)⟩,⟨(R u26 Z1296 26),(R (R u57 Z2948 57) u58 58),Z4419,(R (R Z6905 u70 70) u75 75)⟩,⟨Z1657,Z3256,(R (R Z4875 u76 76) u107 107),(R (R Z7130 u28 28) u74 74)⟩⟩,⟨⟨⟨Z629,(R (R Z7750 u28 28) u44 44),Z629,Z629⟩,Z2336,Z3665,(R (R Z5479 u91 91) u107 107)⟩,⟨(R u117 Z1053 117),(R u56 (R u20 Z2684 20) 56),(R Z3983 u76 76),(R Z5789 u107 107)⟩,⟨Z1473,(R u57 Z3022 57),(R Z4583 u106 106),(R Z6968 u70 70)⟩,⟨(R u100 (R u68 Z1854 68) 100),Z3321,(R (R Z4985 u50 50) u114 114),(R (R (R Z7205 u28 28) u75 75) u82 82)⟩⟩,⟨⟨⟨(R (R Z699 u70 70) u74 74),(R Z7823 u44 44),(R (R Z699 u70 70) u74 74),(R (R Z699 u70 70) u74 74)⟩,Z2423,Z3735,Z5519⟩,⟨(R (R Z1127 u70 70) u82 82),(R u62 (R u56 Z2787 56) 62),(R Z4087 u107 107),Z5831⟩,⟨Z1563,Z3114,(R (R Z4691 u50 50) u114 114),(R (R Z6995 u28 28) u70 70)⟩,⟨(R Z1948 u46 46),Z3424,(R Z5208 u91 91),(R (R Z7401 u28 28) u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u71 Z332 71),(R (R Z7589 u28 28) u98 98),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z2018 71),Z3568,(R (R Z5298 u50 50) u114 114)⟩,⟨Z777,Z2502,Z3831,(R (R Z5626 u50 50) u114 114)⟩,⟨(R u56 Z1197 56),(R u56 Z2890 56),(R (R Z4331 u91 91) u106 106),(R (R Z6554 u28 28) u44 44)⟩,⟨Z1637,(R u126 Z3208 126),(R (R (R Z4853 u50 50) u76 76) u114 114),(R (R Z7051 u74 74) u75 75)⟩⟩,⟨⟨⟨Z500,(R (R Z7693 u28 28) u44 44),Z500,Z500⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),Z3616,(R Z5457 u91 91)⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u91 91),Z2632,Z3875,(R (R Z5742 u50 50) u114 114)⟩,⟨Z1358,(R u121 Z2953 121),Z4439,(R (R Z6922 u28 28) u70 70)⟩,⟨(R u1 Z1669 1),(R Z3260 u125 125),(R Z4884 u76 76),(R (R Z7136 u28 28) u74 74)⟩⟩,⟨⟨⟨(R (R Z647 u69 69) u73 73),(R (R Z7759 u28 28) u44 44),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R Z2346 u125 125),Z3677,(R Z5486 u91 91)⟩,⟨Z1077,(R u117 Z2749 117),(R (R Z4011 u76 76) u106 106),(R (R (R Z5796 u50 50) u107 107) u114 114)⟩,⟨(R Z1497 u125 125),(R u57 Z3032 57),(R (R (R Z4599 u50 50) u107 107) u114 114),(R Z6976 u70 70)⟩,⟨(R u100 (R Z1865 u98 98) 100),Z3337,(R (R (R Z5015 u50 50) u106 106) u114 114),(R Z7225 u75 75)⟩⟩,⟨⟨(R (R Z703 u70 70) u74 74),Z2435,Z3741,(R (R (R Z5545 u50 50) u106 106) u114 114)⟩,⟨(R u7 Z1148 7),(R u126 Z2818 126),Z4119,Z5846⟩,⟨Z1582,Z3120,(R Z4743 u76 76),(R Z7004 u70 70)⟩,⟨(R Z1974 u70 70),Z3451,Z5234,(R Z7448 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15584 ok15584)
