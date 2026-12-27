import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36895 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 909828290939273254) (lf 57349)) (node (lf 1335331) (lf 10469408796) (lf 1335331) (lf 1335331)) (node (lf 127007486189767) (lf 8265123229802647207990) (lf 127007486189767) (lf 127007486189767)) (node (lf 843877) (lf 1130534361105285182) (lf 843877) (lf 843877))) (node (node (lf 9740205138888510980100) (lf 85770966892568) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 109962706092076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 42336231399437) (lf 8265060189303468556360) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 936849886690279432) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 100059450884107) (lf 9731940489) (lf 9731940489)) (node (lf 1499191) (lf 13690912844) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 1130484879457419272) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 8781559983183671934988) (lf 17248821441) (lf 17248821441))) (node (node (lf 50029725442067) (lf 11543085080) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691389089) (lf 8486484153190006341676) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843297) (lf 138001058578458) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 891813891356016662) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335429) (lf 3440987) (lf 7969885249331675054128) (lf 1335429)) (node (lf 15235113123) (lf 8412490002516081475612) (lf 15235113123) (lf 15235113123)) (node (lf 4899528713) (lf 981890277923356730) (lf 4899528713) (lf 4899528713)) (node (lf 1941613) (lf 1130534362850115672) (lf 1941613) (lf 1941613))) (node (node (lf 1663115) (lf 136348502523928) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486564) (lf 14630469684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 8412724216084984234060) (lf 114912724033677) (lf 114912724033677)) (node (lf 958517) (lf 5903624713299868942348) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 8456192011) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 125358956118106) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14497120404) (lf 1130534357481406472) (lf 14497120404) (lf 14497120404)) (node (lf 3482023) (lf 6272631656766815633428) (lf 3482023) (lf 3482023))) (node (node (lf 18143888236557) (lf 1026915279751708696) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 918844280247222324) (lf 1597507) (lf 1597507)) (node (lf 141302345441441) (lf 972865488697360416) (lf 141302345441441) (lf 141302345441441)) (node (lf 3178801) (lf 828750302701420570) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3539307) (lf 7674737351848366751806) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 8043645193033766928412) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119310502125705) (lf 1008926169741606970) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960551) (lf 7010438362724686807048) (lf 7449960551) (lf 7449960551))) (node (node (lf 7527046286980775231620) (lf 1138746) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11879702699) (lf 12214681654) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 136347898544214) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 7969669056758351577100) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10182728842672787832836) (lf 1026932871938015243) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11585104751532957909018) (lf 15436071014) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 66526963769369) (lf 936825696159399948) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162383) (lf 7969885233938512265236) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 1008911876090232856) (lf 103914386137229) (lf 103914386137229)) (node (lf 55530505183301) (lf 1026943867054456884) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681093) (lf 138001058676774) (lf 130307497681093) (lf 130307497681093)) (node (lf 3391803) (lf 7231862355198526914592) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 8412697168098940895260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979607107) (lf 900825487046672448) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407076245678) (lf 828752500516749320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 981879282806915083) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 119859653066816) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510223433) (lf 1117015861346893920) (lf 6510223433) (lf 6510223433)) (node (lf 1711434936395595868) (lf 828753600296828940) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 100065692762246) (lf 119855223881739) (lf 100065692762246) (lf 100065692762246)) (node (lf 96114251527134608588390430) (lf 9150449846254446313516) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14698569931) (lf 1130491477466808342) (lf 14698569931) (lf 14698569931)) (node (lf 3522841) (lf 7969714098252183502870) (lf 3522841) (lf 3522841))) (node (node (lf 53328528777233) (lf 125351037157400) (lf 53328528777233) (lf 53328528777233)) (node (lf 15369609413) (lf 8043645207327418089526) (lf 15369609413) (lf 15369609413)) (node (lf 65428391780391) (lf 138001058758704) (lf 65428391780391) (lf 65428391780391)) (node (lf 3547567) (lf 7674737335355692335136) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548869) (lf 3211601) (lf 7674737338654227218470) (lf 548869)) (node (lf 2886000675) (lf 112160655638556) (lf 2886000675) (lf 2886000675)) (node (lf 1035941177416278150) (lf 8412724203990356328502) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 843849) (lf 1130514570432561222) (lf 843849) (lf 843849))) (node (node (lf 900799099506311300) (lf 94560952975371) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577771) (lf 123156845821996) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162573) (lf 918844283602698312) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023651) (lf 7674701293364533772296) (lf 2023651) (lf 2023651))) (node (node (lf 10805715081) (lf 109955995090955) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 126457528238156) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728707) (lf 1130491476527284232) (lf 1728707) (lf 1728707)) (node (lf 3195139) (lf 7305586274501646270484) (lf 3195139) (lf 3195139))) (node (node (lf 85231410240267290920763402) (lf 12885426200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115557171377) (lf 1026915280154820652) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401323098144) (lf 1130514567479771162) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3227943) (lf 7305766419586253045782) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1335431) (lf 3318163) (lf 972881985465417790) (lf 1335431)) (node (lf 55528894341157) (lf 1008892084880834588) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286981) (lf 105561572507706) (lf 5973286981) (lf 5973286981)) (node (lf 7315742765) (lf 6493884492663606050824) (lf 7315742765) (lf 7315742765))) (node (node (lf 81000833945388945089052676) (lf 10469212171) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 868404) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 1026932872340865100) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8121147479) (lf 6493920523659648335884) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 1116998268757737479) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 14630764634) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12618104419557713788998) (lf 1130485979237498892) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3178761) (lf 6494019607249497178132) (lf 3178761) (lf 3178761))) (node (node (lf 10478164982626875818004) (lf 123151745187864) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 5570617411) (lf 1008918473160097844) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 1130500274499485732) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 7305658335394219212826) (lf 3309873) (lf 3309873)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 7969885260326791331908) (lf 4630618117)) (node (lf 127005875298467) (lf 7527172387765978988572) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311039013001) (lf 119855223881786) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927727) (lf 7969669054559328321544) (lf 7449927727) (lf 7449927727))) (node (node (lf 647185) (lf 13690830859) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 13422362682) (lf 11745452199) (lf 11745452199)) (node (lf 1695947) (lf 9150593986731289870426) (lf 1695947) (lf 1695947)) (node (lf 140754200477880) (lf 828747003226963980) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1237015) (lf 123151745466379) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 900814488306352172) (lf 12953559197) (lf 12953559197)) (node (lf 16711950553) (lf 1130488178797658132) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 6125012669280108625942) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 918844280247222296) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11953940561512800755716) (lf 1117018059967332404) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 125909249589412) (lf 1130514568285077542) (lf 125909249589412) (lf 125909249589412)) (node (lf 3522875) (lf 7453250305681208459296) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 783720904639398026) (lf 8412724189696705167388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99740291233317385788735498) (lf 1008911876090413120) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 909361) (lf 828753600028393480) (lf 909361) (lf 909361))) (node (node (lf 927837190414745734) (lf 100064618266676) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 105564995960976) (lf 12885770304) (lf 105564995960976) (lf 105564995960976)) (node (lf 123709085573321) (lf 1117019159479009382) (lf 123709085573321) (lf 123709085573321)) (node (lf 2105581) (lf 828759097855049740) (lf 2105581) (lf 2105581))) (node (node (lf 13745439023113) (lf 123153758814219) (lf 13745439023113) (lf 13745439023113)) (node (lf 12886466742) (lf 8412616112101741101100) (lf 12886466742) (lf 12886466742)) (node (lf 6510321755) (lf 1130507970141470742) (lf 6510321755) (lf 6510321755)) (node (lf 3277083) (lf 7231862349700968775702) (lf 3277083) (lf 3277083))) (node (node (lf 87046200935750735069642768) (lf 1026940568519524376) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412634141899923931268) (lf 900819988146356278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526567) (lf 1130517867491098672) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260741) (lf 828753601907441700) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548875) (lf 3408215) (lf 7969885246033140170794) (lf 548875)) (node (lf 11208532131) (lf 125354795368476) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 9150611981338590085174) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030211084363) (lf 1130534361642156102) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 109960827576452) (lf 109960223064088) (lf 109960827576452) (lf 109960827576452)) (node (lf 130303739125901) (lf 136350985551916) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114947084) (lf 9150593976835685220424) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056403) (lf 7969876220142187741192) (lf 2056403) (lf 2056403))) (node (node (lf 14027071633) (lf 119852807700491) (lf 14027071633) (lf 14027071633)) (node (lf 105015777091735) (lf 14630469718) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564352197) (lf 1130500272620437512) (lf 14564352197) (lf 14564352197)) (node (lf 3260675) (lf 828747003763834900) (lf 3260675) (lf 3260675))) (node (node (lf 120407060603027) (lf 14630469656) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197695665) (lf 1116987273641803820) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101272273) (lf 1130496975696117792) (lf 15101272273) (lf 15101272273)) (node (lf 3162411) (lf 7674737329858134196246) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597579) (lf 3490145) (lf 936856486981271620) (lf 1597579)) (node (lf 125905692565667) (lf 8264961085922410414108) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852041) (lf 109959619084346) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315693645) (lf 828743704423596040) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552868493) (lf 85770362912779) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (node (lf 1695823) (lf 1117004866230616140) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 7305577262904345001996) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 1026930675263766600) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 136354475212896) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348809) (lf 1130494775330652172) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293449) (lf 7969786154746709934100) (lf 3293449) (lf 3293449))) (node (node (lf 88521223397517) (lf 864791188308672536) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 119852807929908) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 1130514568150859812) (lf 15504023779) (lf 15504023779)) (node (lf 3473717) (lf 7674611231267590848538) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 8781623065464292442182) (lf 9463472261)) (node (lf 1035927981061849222) (lf 900805695837372444) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 972888033719779464) (lf 136347495776314) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826438324303) (lf 828750301493461000) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 647199) (lf 15435874315) (lf 647199) (lf 647199)) (node (lf 16040452263) (lf 15301640250) (lf 16040452263) (lf 16040452263)) (node (lf 1958095) (lf 1035947768177016922) (lf 1958095) (lf 1958095)) (node (lf 2056315) (lf 7969687071156861091852) (lf 2056315) (lf 2056315))) (node (node (lf 47832447000599) (lf 8456421387) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 9150404810258172526636) (lf 35738356244535) (lf 35738356244535)) (node (lf 1794139) (lf 138001058529300) (lf 1794139) (lf 1794139)) (node (lf 3277077) (lf 7969687076654419230742) (lf 3277077) (lf 3277077))) (node (node (lf 4228128799) (lf 112155958018072) (lf 4228128799) (lf 4228128799)) (node (lf 13758931139) (lf 900819985864540214) (lf 13758931139) (lf 13758931139)) (node (lf 6913024039) (lf 1130500274902138922) (lf 6913024039) (lf 6913024039)) (node (lf 3277119) (lf 882806692772347936) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 95668988559498) (lf 1035913683316555804) (lf 95668988559498) (lf 95668988559498)) (node (lf 8043708269824413548682) (lf 981890280339488832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 663601) (lf 7453250292487068925960) (lf 663601) (lf 663601))) (node (node (lf 3288473613) (lf 5771788299) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 13422477384) (lf 3959873587) (lf 3959873587)) (node (lf 123709085524113) (lf 137999716098084) (lf 123709085524113) (lf 123709085524113)) (node (lf 69826975227967) (lf 909828289194442764) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 48929945346057) (lf 126452293746699) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581121) (lf 8486421102795223040044) (lf 1581121) (lf 1581121)) (node (lf 6510321693) (lf 972859991139221526) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 7969741119849947774998) (lf 3490077) (lf 3490077))) (node (node (lf 123705863938193) (lf 1026943867054456856) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630151028807) (lf 8412634131997808754742) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407143297191) (lf 138002266783818) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227975) (lf 7305703376888051138596) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178841) (lf 936849889374634032) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 10470015004) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 1035927978309894198) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133265261609034) (lf 1130534361910591562) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 614411) (lf 119852807421963) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 12885426228) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 109959619362888) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 7969930263337716285448) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 7114014731) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 868438) (lf 105015642841239) (lf 105015642841239)) (node (lf 14497235140) (lf 1130512367248523272) (lf 14497235140) (lf 14497235140)) (node (lf 3326211) (lf 7231844334202947633172) (lf 3326211) (lf 3326211))) (node (node (lf 981870491076804746) (lf 868376) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9445602264933595545760) (lf 109955995090996) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101206689) (lf 1130512368859136032) (lf 15101206689) (lf 15101206689)) (node (lf 3375405) (lf 7969930271034297679894) (lf 3375405) (lf 3375405)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 936859785516154954) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 918820090991296540) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125765) (lf 112157300195386) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676909) (lf 7969660047360073564168) (lf 15906676909) (lf 15906676909))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 119858981978166) (lf 7449468971) (lf 7449468971)) (node (lf 5302214727) (lf 125351439925334) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 8781316788803793485836) (lf 16712130791) (lf 16712130791))) (node (node (lf 29138736029715) (lf 981896874993221643) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638576115739) (lf 136354743648356) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106505241) (lf 138001058463756) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244301) (lf 7305793440084505690132) (lf 3244301) (lf 3244301))) (node (node (lf 103914386186381) (lf 105557411708952) (lf 103914386186381) (lf 103914386186381)) (node (lf 15235342531) (lf 8456421428) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 1130496976098770982) (lf 15504007331) (lf 15504007331)) (node (lf 3408183) (lf 7453376403172240179226) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 9150503880653881835548) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 900825484362317888) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040902830) (lf 7674566185375712411656) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187975) (lf 1032203) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 1032250) (lf 4362477613) (lf 4362477613)) (node (lf 53331750395977) (lf 8486529217773582450784) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007675) (lf 7305631306099873546252) (lf 1007675) (lf 1007675))) (node (node (lf 84023517546408279848181766) (lf 119853881704459) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576148527) (lf 1026915279751823404) (lf 34638576148527) (lf 34638576148527)) (node (lf 12765696388745191374874) (lf 1130522263658627092) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3277079) (lf 7010483406417541988374) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 1035940071326973976) (lf 1318945) (lf 1318945)) (node (lf 125907840344261) (lf 100062672142390) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808365639) (lf 1130512369530224682) (lf 61029808365639) (lf 61029808365639)) (node (lf 3408193) (lf 7305766425083811184672) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133852209157) (lf 3506559) (lf 40133852209157) (lf 40133852209157)) (node (lf 24741897609229) (lf 11543150636) (lf 24741897609229) (lf 24741897609229)) (node (lf 981897982089117834) (lf 1035933475868033088) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 7969786148149640167432) (lf 974947) (lf 974947))) (node (node (lf 5435957257) (lf 136347495333899) (lf 5435957257) (lf 5435957257)) (node (lf 1387172460461703204) (lf 126457259802696) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008921229322190992) (lf 138001997799494) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1720444884832075838) (lf 7453376395475658784780) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 48930482233353) (lf 136348502573176) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926222913568) (lf 1026915279752052780) (lf 175926222913568) (lf 175926222913568)) (node (lf 1835226) (lf 1130493676758532122) (lf 1835226) (lf 1835226)) (node (lf 3244321) (lf 7305703369191469744150) (lf 3244321) (lf 3244321))) (node (node (lf 123156108116112) (lf 1117018059967332376) (lf 123156108116112) (lf 123156108116112)) (node (lf 98531217821732469624815622) (lf 1026920777310191670) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071983720075411622) (lf 1130511271360757822) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3162443) (lf 828759099599880230) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 936849888703545382) (lf 90117)) (node (lf 2617548835) (lf 100066027552796) (lf 2617548835) (lf 2617548835)) (node (lf 927851487757353094) (lf 8412697182392592056374) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121016421) (lf 1130512371275055172) (lf 8121016421) (lf 8121016421))) (node (node (lf 9740205143286557491204) (lf 1105944) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 97318390292645) (lf 112161729380396) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132727140421) (lf 8486421118188385828936) (lf 51132727140421) (lf 51132727140421)) (node (lf 679987) (lf 972878683709308936) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 900819990092513334) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 119860458373196) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839151171) (lf 675614719150833672) (lf 5839151171) (lf 5839151171)) (node (lf 141303889002688) (lf 5903633724897170210836) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 50031738724379) (lf 426008) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197744825) (lf 8412724198492798189612) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332555735073) (lf 1130507970409906202) (lf 53332555735073) (lf 53332555735073)) (node (lf 3227941) (lf 936849887629803542) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597573) (lf 3473755) (lf 7969930285327948841008) (lf 1597573)) (node (lf 8338730055520019054755) (lf 9150359765465805717532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852101) (lf 1035933474257109050) (lf 48933703852101) (lf 48933703852101)) (node (lf 893035) (lf 5460866824533992112136) (lf 893035) (lf 893035))) (node (node (lf 1155085) (lf 9060728856) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 15033172020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 9150593979034708475980) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 6051198665889813790732) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 900825483422728203) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 126458467762266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106488855) (lf 666609718516678668) (lf 48934106488855) (lf 48934106488855)) (node (lf 3514795) (lf 6493992585651732906004) (lf 3514795) (lf 3514795))) (node (node (lf 15944730714125) (lf 1116987273641295896) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 109956934729780) (lf 4765294659) (lf 4765294659)) (node (lf 141302345375905) (lf 1130534359092019232) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211569) (lf 7305631313796454940698) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 7969885257028256448574) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 864776897476165660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119311039013061) (lf 1035947767908483130) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523735147) (lf 7231799291609604079624) (lf 8523735147) (lf 8523735147))) (node (node (lf 139275) (lf 12886007872) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 136351656640566) (lf 11879702695) (lf 11879702695)) (node (lf 1712335) (lf 8412724223781565628506) (lf 1712335) (lf 1712335)) (node (lf 136905775325369) (lf 6051225687487578062860) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10537312403) (lf 112157300195339) (lf 10537312403) (lf 10537312403)) (node (lf 11585104751532957843482) (lf 16643981418) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526426767385) (lf 1130517865075179532) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211535) (lf 7674755343157132083220) (lf 3211535) (lf 3211535))) (node (node (lf 720662262378037388) (lf 105560230330392) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953832472922519257092) (lf 1117015860944044084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 130307497435301) (lf 1130507971215212582) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440955) (lf 7969732118148251156512) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 8486484144393913319452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 8412634137495366893632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 909421) (lf 7231862342004387381256) (lf 909421) (lf 909421))) (node (node (lf 1433735) (lf 1035922481624170540) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 123158187999296) (lf 105564995961004) (lf 105564995961004)) (node (lf 101553310987325458780586000) (lf 1035953267077333092) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2105595) (lf 7453232280287582666764) (lf 2105595) (lf 2105595))) (node (node (lf 12215050374) (lf 1026943867054456839) (lf 12215050374) (lf 12215050374)) (node (lf 96114251522628260181950494) (lf 900814489246040108) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14698569883) (lf 1130496975025029142) (lf 14698569883) (lf 14698569883)) (node (lf 3162395) (lf 6272631657866327261206) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293661) (lf 7114244120) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931077) (lf 8486367065097252634678) (lf 13758931077) (lf 13758931077)) (node (lf 61029808136231) (lf 1130507971886301232) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178821) (lf 7969885240535582031904) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155655) (lf 3244369) (lf 7969885243834116915238) (lf 155655)) (node (lf 6644097059) (lf 10469687324) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177349128326) (lf 8486511180285328752694) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 991333) (lf 936857581996605510) (lf 991333) (lf 991333))) (node (node (lf 900799099506311300) (lf 100064618266648) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 125355869110316) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 1008916274136924232) (lf 51132458639373) (lf 51132458639373)) (node (lf 2023635) (lf 7969849198544423469064) (lf 2023635) (lf 2023635))) (node (node (lf 11879456905) (lf 112159514787898) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957927) (lf 13691076684) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728659) (lf 1130493675550572552) (lf 1728659) (lf 1728659)) (node (lf 3219847) (lf 7674521155976508391444) (lf 3219847) (lf 3219847))) (node (node (lf 85232590831888008332066826) (lf 13422362648) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557171361) (lf 9150611975841031946284) (lf 106115557171361) (lf 106115557171361)) (node (lf 1585320401323032608) (lf 1130517866014703642) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3260711) (lf 7969849206241004863510) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1597575) (lf 3375457) (lf 1071961177267748926) (lf 1597575)) (node (lf 55528894275589) (lf 1026906483658752028) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166948361) (lf 918844280247222330) (lf 48933166948361) (lf 48933166948361)) (node (lf 893029) (lf 7969624018563054534664) (lf 893029) (lf 893029))) (node (node (lf 81000834017446539126980612) (lf 85765799510027) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 16643981364) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697804) (lf 9150611993433217990732) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8121147447) (lf 828743704692031500) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 1116998270033264704) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 125359358771296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12618104419557713788950) (lf 1130488178260787212) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211529) (lf 7453250299084138692628) (lf 3211529) (lf 3211529))) (node (node (lf 10478164982626875817996) (lf 125351036878872) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 6644392003) (lf 1026932871938015284) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 138001058660388) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 7231889373497756303386) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483200005) (lf 3391859) (lf 7969930296323065118788) (lf 2483200005)) (node (lf 127005875364007) (lf 8043681221830785957916) (lf 127005875364007) (lf 127005875364007)) (node (lf 972891882211819716) (lf 126450951569466) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8523735119) (lf 6272586614173472079880) (lf 8523735119) (lf 8523735119))) (node (node (lf 253963) (lf 15033171979) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 704570) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 1008926171754922074) (lf 16040714443) (lf 16040714443)) (node (lf 1153058410315055288) (lf 7231817308207136849932) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 47830433718291) (lf 7114244107) (lf 47830433718291) (lf 47830433718291)) (node (lf 12684992669) (lf 1116987273641361452) (lf 12684992669) (lf 12684992669)) (node (lf 16711885001) (lf 1130491477332590612) (lf 16711885001) (lf 16711885001)) (node (lf 3326223) (lf 6272586621870053474326) (lf 3326223) (lf 3326223))) (node (node (lf 846764701413179532) (lf 109956934729752) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 112713432342723) (lf 125352782102580) (lf 112713432342723) (lf 112713432342723)) (node (lf 1062975421309026468) (lf 1130517866820010022) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3162431) (lf 7674638256163890004000) (lf 3162431) (lf 3162431)))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 783720904639398026) (lf 9150593952646429409308) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410416455883) (lf 1116998268757917760) (lf 120410416455883) (lf 120410416455883)) (node (lf 7449747505) (lf 7305658325498614562824) (lf 7449747505) (lf 7449747505))) (node (node (lf 1187857) (lf 3892740107) (lf 1187857) (lf 1187857)) (node (lf 105564995944592) (lf 136352327729216) (lf 105564995944592) (lf 105564995944592)) (node (lf 123709085556937) (lf 1117019159881777254) (lf 123709085556937) (lf 123709085556937)) (node (lf 2105533) (lf 7305703363693911605260) (lf 2105533) (lf 2105533))) (node (node (lf 48929945346069) (lf 125351439925259) (lf 48929945346069) (lf 48929945346069)) (node (lf 12886466734) (lf 8486403088396713525292) (lf 12886466734) (lf 12886466734)) (node (lf 6241869901) (lf 1130512368188047382) (lf 6241869901) (lf 6241869901)) (node (lf 3293467) (lf 7969732112650693017622) (lf 3293467) (lf 3293467))) (node (node (lf 87046201075363972919820304) (lf 1035947767908483096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 900819989488533558) (lf 1630279) (lf 1630279)) (node (lf 127008828350631) (lf 1130534360165761072) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342661) (lf 7305676355290286866468) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 286739) (lf 3424599) (lf 7969903260431649685546) (lf 286739)) (node (lf 11476967587) (lf 126454307012636) (lf 11476967587) (lf 11476967587)) (node (lf 4899528773) (lf 1026920779055136822) (lf 4899528773) (lf 4899528773)) (node (lf 61030211084331) (lf 936859781019861066) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 106507) (lf 109955994812427) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 11543756844) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 1035937872572366920) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056371) (lf 7674737322161552801800) (lf 2056371) (lf 2056371))) (node (node (lf 14027202705) (lf 119856096297018) (lf 14027202705) (lf 14027202705)) (node (lf 101717107859607) (lf 15033172054) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564352149) (lf 138001058430984) (lf 14564352149) (lf 14564352149)) (node (lf 3285391) (lf 7305604288900155785236) (lf 3285391) (lf 3285391))) (node (node (lf 85772310036618) (lf 15033171992) (lf 85772310036618) (lf 85772310036618)) (node (lf 141300197630113) (lf 1116987274044571692) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248821465) (lf 1130500274231050272) (lf 17248821465) (lf 17248821465)) (node (lf 3195179) (lf 7969885235038023893014) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3514795) (lf 936857586492899398) (lf 1335443)) (node (lf 125905692565637) (lf 8412535038512355262492) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436416009) (lf 981896874993221690) (lf 5436416009) (lf 5436416009)) (node (lf 7315693613) (lf 7010429355525432049672) (lf 7315693613) (lf 7315693613))) (node (node (lf 112710479093893) (lf 11543085063) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449485359) (lf 109963377180726) (lf 7449485359) (lf 7449485359)) (node (lf 5436465227) (lf 1026940568519524438) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 7453151215494289850380) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 1035937874518523976) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 15033417824) (lf 16644513974) (lf 16644513974)) (node (lf 66526963769431) (lf 1130496974353940492) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326217) (lf 936849887495585812) (lf 3326217) (lf 3326217))) (node (node (lf 103914654638235) (lf 918834384642424856) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235326147) (lf 123151745466420) (lf 15235326147) (lf 15235326147)) (node (lf 15369789635) (lf 1130517866685792292) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 7969759136447480545306) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 8781623070961850581072) (lf 10000343173)) (node (lf 1035927981531652230) (lf 8265060165114212745244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 972891882211819656) (lf 8456585274) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 69826438324271) (lf 7010483398720960593928) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 647215) (lf 1106026) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 15435874362) (lf 16040583343) (lf 16040583343)) (node (lf 1712209) (lf 1035947769519194202) (lf 1712209) (lf 1712209)) (node (lf 1040507) (lf 8781343810401557757964) (lf 1040507) (lf 1040507))) (node (node (lf 84022336846697872777953286) (lf 1008926169741606923) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244527) (lf 864785690750566444) (lf 35738356244527) (lf 35738356244527)) (node (lf 51133398212635) (lf 1130507970007253012) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162391) (lf 6125039690877872898070) (lf 3162391) (lf 3162391))) (node (node (lf 2080595991) (lf 981896874993221656) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311491) (lf 918834384642457654) (lf 125907840311491) (lf 125907840311491)) (node (lf 7449927751) (lf 138001058709546) (lf 7449927751) (lf 7449927751)) (node (lf 3309887) (lf 936849888300892192) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 1116978477548781596) (lf 1417261) (lf 1417261)) (node (lf 927853687049044106) (lf 9150593972437638709312) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657385143260282928) (lf 7969759126551875895304) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 5435957261) (lf 119852807651339) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 119860189937736) (lf 12282388643) (lf 12282388643)) (node (lf 1008921229322191048) (lf 137999850315814) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1720444884832141422) (lf 936849886958714892) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 18143619751945) (lf 136347495776267) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 918828889097732140) (lf 35738356162593) (lf 35738356162593)) (node (lf 6241755165) (lf 1130522263792844822) (lf 6241755165) (lf 6241755165)) (node (lf 3522845) (lf 6494019608349008805910) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454621) (lf 1117015860944044056) (lf 123708011454621) (lf 123708011454621)) (node (lf 56630687899719) (lf 8486421108292781178934) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805189808295) (lf 138002669437008) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260743) (lf 7969786163542802956324) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 972878686393663536) (lf 1106053)) (node (lf 12013854883) (lf 774704901707366428) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 100064014712886) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261609002) (lf 1130522267685158992) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1155211) (lf 123154362794008) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 13422362676) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 1026932871938097228) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126035161941164210) (lf 8781587002582412951560) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1812111379) (lf 9329000506) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 16643981398) (lf 105015642742935) (lf 105015642742935)) (node (lf 14497235092) (lf 1130514566271811592) (lf 14497235092) (lf 14497235092)) (node (lf 3350935) (lf 7305631310497920057364) (lf 3350935) (lf 3350935))) (node (node (lf 119857170497674) (lf 16643981336) (lf 119857170497674) (lf 119857170497674)) (node (lf 9445602264933595480224) (lf 119852807700532) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 17248821409) (lf 1130514567882424352) (lf 17248821409) (lf 17248821409)) (node (lf 3440941) (lf 8781623039076013375510) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1089541) (lf 3391851) (lf 972891881070067792) (lf 1089541)) (node (lf 125355399856260) (lf 981870486714007580) (lf 125355399856260) (lf 125355399856260)) (node (lf 110514274869385) (lf 1117004865827602490) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906480301) (lf 5903633718300100444168) (lf 15906480301) (lf 15906480301))) (node (node (lf 7526974222789667537028) (lf 425995) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 123157516910646) (lf 4228243495) (lf 4228243495)) (node (lf 7449731147) (lf 1117018059967332438) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 6051207673089068548108) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004497941) (lf 981896878281670732) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638576050203) (lf 15301853284) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426882073) (lf 1130507969470382092) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260685) (lf 7674728321559367811092) (lf 3260685) (lf 3260685))) (node (node (lf 88521223348365) (lf 136347495383064) (lf 88521223348365) (lf 88521223348365)) (node (lf 14161633475) (lf 1026940568519524404) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1130500274633703462) (lf 1876069) (lf 1876069)) (node (lf 3424567) (lf 7674737332057157451802) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3506553) (lf 11074117765) (lf 11074117765)) (node (lf 32438747488291) (lf 1026906483659030556) (lf 32438747488291) (lf 32438747488291)) (node (lf 50032947060803) (lf 8265042170506912530496) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 7969714090555602108424) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433745) (lf 94561490010123) (lf 1433745) (lf 1433745)) (node (lf 11215908654132681342992) (lf 109964048269376) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5436448841) (lf 1026943867457142880) (lf 5436448841) (lf 5436448841)) (node (lf 2056411) (lf 7453205258689818394636) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546408279781031942) (lf 119856096428122) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 1116987273641410604) (lf 69823216705591) (lf 69823216705591)) (node (lf 12765696388745191309338) (lf 1130534358286712852) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3293463) (lf 7231844335302459260950) (lf 3293463) (lf 3293463))) (node (node (lf 53328528793629) (lf 1117004865827602456) (lf 53328528793629) (lf 53328528793629)) (node (lf 15369576645) (lf 1116992771199549494) (lf 15369576645) (lf 15369576645)) (node (lf 61029808365607) (lf 1130514568553513002) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440961) (lf 7969849211738563002400) (lf 3440961) (lf 3440961)))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055082509) (lf 100067101294636) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 105561572851776) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 855785093397463048) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 136348770959412) (lf 3288604689) (lf 3288604689)) (node (lf 1387172460461703188) (lf 13422641224) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008921229322158224) (lf 138002266234954) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 14093884496544902529086) (lf 7674737324360576057356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10330573015638421454868) (lf 136347898544139) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 106115691421881) (lf 1116987273641639980) (lf 106115691421881) (lf 106115691421881)) (node (lf 15034171598) (lf 1130494776270176282) (lf 15034171598) (lf 15034171598)) (node (lf 3277089) (lf 7969786155846221561878) (lf 3277089) (lf 3277089))) (node (node (lf 123158188531868) (lf 136347495776280) (lf 123158188531868) (lf 123158188531868)) (node (lf 98531217821735768226848774) (lf 1035927976699150390) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108012517094375590) (lf 1130512370872401982) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3195211) (lf 855785095410728998) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 972878685722574886) (lf 155653)) (node (lf 2885984291) (lf 105563585773596) (lf 2885984291) (lf 2885984291)) (node (lf 8486430125394151096454) (lf 8486484158687564480566) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6913040457) (lf 1130522266879852612) (lf 6913040457) (lf 6913040457))) (node (node (lf 9740205143287027277830) (lf 196619) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 103915728511147) (lf 11543429164) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928820162629) (lf 918844282260521032) (lf 59928820162629) (lf 59928820162629)) (node (lf 111830139851395718072385586) (lf 1071957875511640072) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 100064618856502) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 123158993305676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5839151123) (lf 1130485978969063432) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 828744804740546580) (lf 3162371) (lf 3162371))) (node (node (lf 50031738740763) (lf 12214255640) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691323553) (lf 9150593961442522431532) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332287299617) (lf 1130511268944838682) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 972878684648833046) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1138823) (lf 3490139) (lf 8781623053369664536624) (lf 1138823)) (node (lf 1351717) (lf 918820090991247388) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 105560230330426) (lf 5436416069) (lf 5436416069)) (node (lf 7315742821) (lf 6051162634893771505672) (lf 7315742821) (lf 7315742821))) (node (node (lf 42334217805837) (lf 8455913483) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 15301640244) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1008918475173527628) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523817079) (lf 6124985642184786214924) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 918839882200645639) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 14630600794) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 47834326425623) (lf 666609718919331852) (lf 47834326425623) (lf 47834326425623)) (node (lf 3547567) (lf 7969732111551181389844) (lf 3547567) (lf 3547567))) (node (node (lf 18143888187405) (lf 109955995041816) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1008916274136809524) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214162190496) (lf 1130494776941264932) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244337) (lf 7305649328194964455450) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 8781541996272953114686) (lf 1409392645)) (node (lf 10847144912193109417990) (lf 9150449837458353291292) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912455598217) (lf 119853881704506) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960527) (lf 7305586267904576503816) (lf 7449960527) (lf 7449960527))) (node (node (lf 253969) (lf 12885426187) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 12214845494) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 8486511200076538052698) (lf 16040730831) (lf 16040730831)) (node (lf 141303956054201) (lf 6125012663782550487052) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10537312389) (lf 1117004867103031372) (lf 10537312389) (lf 10537312389)) (node (lf 11585104749883086422042) (lf 1032298) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12691792317210438467608) (lf 1130534357749841932) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3244303) (lf 7969930269934786052116) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228692) (lf 1116998268757737496) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 97926681079912863791333380) (lf 1035953265466703924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 129757741859012) (lf 1130511269750145062) (lf 129757741859012) (lf 129757741859012)) (node (lf 3473723) (lf 828753601639006240) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 981870487788011548) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291179273090748661770) (lf 9150503900445091135552) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976913) (lf 7305649318299359805448) (lf 7449976913) (lf 7449976913))) (node (node (lf 1695879) (lf 94567328989228) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 125357211287616) (lf 97318457409680) (lf 97318457409680)) (node (lf 114912858317001) (lf 1117018059967381604) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056429) (lf 7305676342096147333132) (lf 2056429) (lf 2056429))) (node (node (lf 100065692762246) (lf 1026943867054456843) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691372719) (lf 8043681230626878980140) (lf 106115691372719) (lf 106115691372719)) (node (lf 14698504347) (lf 1130500273559961622) (lf 14698504347) (lf 14698504347)) (node (lf 3195163) (lf 6493992586751244533782) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293657) (lf 136347495612440) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311429) (lf 864791191127326774) (lf 125907840311429) (lf 125907840311429)) (node (lf 65427854647335) (lf 1130512369932877872) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195205) (lf 7969930276531855818784) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 7305703380186586021930) (lf 155659)) (node (lf 3422904355) (lf 119857237147676) (lf 3422904355) (lf 3422904355)) (node (lf 1646665) (lf 9150593966940080570422) (lf 1646665) (lf 1646665)) (node (lf 827465) (lf 1130517868967493702) (lf 827465) (lf 827465))) (node (node (lf 109960357789828) (lf 3892510731) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125925) (lf 126455380754476) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947140) (lf 1117002666804428872) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023603) (lf 7305793433487435923464) (lf 2023603) (lf 2023603))) (node (node (lf 14026940553) (lf 5771837451) (lf 14026940553) (lf 14026940553)) (node (lf 101717107957911) (lf 136353133035596) (lf 101717107957911) (lf 101717107957911)) (node (lf 14698569923) (lf 1130494775062216712) (lf 14698569923) (lf 14698569923)) (node (lf 3227907) (lf 7969669061156398088212) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897477251082) (lf 13690830872) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115557105825) (lf 1026915281496997932) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401054597152) (lf 1130534358689366042) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3309863) (lf 7674728322658879438870) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1204363) (lf 3408225) (lf 891820490707484740) (lf 1204363)) (node (lf 10773132750418740527108) (lf 1116978477548339228) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4899512329) (lf 1008916274136809530) (lf 4899512329) (lf 4899512329)) (node (lf 893005) (lf 5534689829625983565832) (lf 893005) (lf 893005))) (node (node (lf 95118293082253) (lf 981870486713761803) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 1032244) (lf 3288719403) (lf 3288719403)) (node (lf 1062962225558880396) (lf 1035940071595622476) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523800679) (lf 7010429357724455305228) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 105561572507659) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184567) (lf 126458870415456) (lf 136902151184567) (lf 136902151184567)) (node (lf 103367511405016791359471638) (lf 1130491476795719692) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227913) (lf 7969759133148945661972) (lf 3227913) (lf 3227913))) (node (node (lf 10478164980977407000588) (lf 136347495333912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13356277955) (lf 1117004865827602484) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 1130507971080994852) (lf 6913024035) (lf 6913024035)) (node (lf 3391797) (lf 7305676349792728727578) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630683653) (lf 3424627) (lf 7674755370644922777670) (lf 4630683653)) (node (lf 819750800901554310) (lf 8265042150715703230492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7969930299079227113608) (lf 1117019159478976570) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 8523735087) (lf 7674539163777948139528) (lf 8523735087) (lf 8523735087))) (node (node (lf 253959) (lf 15301927012) (lf 253959) (lf 253959)) (node (lf 16040452267) (lf 14630469690) (lf 16040452267) (lf 16040452267)) (node (lf 1695943) (lf 1026940568922259546) (lf 1695943) (lf 1695943)) (node (lf 136905708208312) (lf 7305604284502109274124) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 30238650343447) (lf 136348770959446) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565801250972) (lf 8043600165833586163756) (lf 105565801250972) (lf 105565801250972)) (node (lf 136904298930377) (lf 1130494775867523092) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195157) (lf 7305604289999667413014) (lf 3195157) (lf 3195157))) (node (node (lf 2214846491) (lf 1008916274136809496) (lf 2214846491) (lf 2214846491)) (node (lf 13490495683) (lf 136347495776308) (lf 13490495683) (lf 13490495683)) (node (lf 129757741613220) (lf 1130522264866586662) (lf 129757741613220) (lf 129757741613220)) (node (lf 3211583) (lf 7969786161343779700768) (lf 3211583) (lf 3211583)))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 95669055742090) (lf 1026906484061798428) (lf 95669055742090) (lf 95669055742090)) (node (lf 120410282221763) (lf 8265123235300205346880) (lf 120410282221763) (lf 120410282221763)) (node (lf 893009) (lf 7674593206973476683784) (lf 893009) (lf 893009))) (node (node (lf 1140957193) (lf 105557411659787) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 12885934144) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 136347898544234) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941693) (lf 7453277316283856453644) (lf 1941693) (lf 1941693))) (node (node (lf 18143619768329) (lf 125352782102539) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565935550638) (lf 900814490588217388) (lf 105565935550638) (lf 105565935550638)) (node (lf 6241869853) (lf 1130514567211335702) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 828753600967917590) (lf 3375389) (lf 3375389))) (node (node (lf 87046201075363972919787536) (lf 119853881704472) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 47833655337027) (lf 8043699250522946633782) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941383) (lf 138001461477438) (lf 135805726941383) (lf 135805726941383)) (node (lf 3162439) (lf 7969759141945038684196) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3490135) (lf 855785096081817648) (lf 548883)) (node (lf 12013838499) (lf 10469851164) (lf 12013838499) (lf 12013838499)) (node (lf 40136939708425) (lf 1035927976967716918) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076801099) (lf 1130517869235929162) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 221195) (lf 9060401176) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 12214255668) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 1035937873914544200) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859795) (lf 7969885227341442498568) (lf 1859795) (lf 1859795))) (node (node (lf 7674638256168252833928) (lf 126450682773515) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802102669479) (lf 15301640278) (lf 135802102669479) (lf 135802102669479)) (node (lf 14161584277) (lf 1130507969201946632) (lf 14161584277) (lf 14161584277)) (node (lf 3293443) (lf 6051252713483388846100) (lf 3293443) (lf 3293443))) (node (node (lf 981870491076804746) (lf 15301640216) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 7121298999747529801888) (lf 1026920777309929524) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101272225) (lf 138001058627616) (lf 15101272225) (lf 15101272225)) (node (lf 3260715) (lf 7674755344256643710998) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597587) (lf 3424613) (lf 972886383511928902) (lf 1597587)) (node (lf 94569074278532) (lf 9150404801462079504412) (lf 94569074278532) (lf 94569074278532)) (node (lf 5973286921) (lf 1008918473160097850) (lf 5973286921) (lf 5973286921)) (node (lf 7315497005) (lf 7305577260705321746440) (lf 7315497005) (lf 7315497005))) (node (node (lf 112711552835717) (lf 11543830572) (lf 112711552835717) (lf 112711552835717)) (node (lf 3154468903) (lf 112162400469046) (lf 3154468903) (lf 3154468903)) (node (lf 5436465223) (lf 1026943867054456918) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7674512144379207122956) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 109958276907019) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 126459138850916) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287348761) (lf 792710508083281932) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178765) (lf 972878684514615316) (lf 3178765) (lf 3178765))) (node (node (lf 86322065875085) (lf 1026920777309929496) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 125351037157428) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 972867687720615972) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 936849887898239002) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 8412634117704157593628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 972891882211803272) (lf 136347898544186) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 69826438291535) (lf 7231844327605877866504) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 81605370723245044590002182) (lf 1138794) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8781505959783715651750) (lf 868410) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465225) (lf 1117012562409242714) (lf 5436465225) (lf 5436465225)) (node (lf 1007723) (lf 6051252709085342334988) (lf 1007723) (lf 1007723))) (node (node (lf 84023517438318590189256710) (lf 1008926172627337306) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 69823350956091) (lf 900814488306401324) (lf 69823350956091) (lf 69823350956091)) (node (lf 50033349713947) (lf 1130514567077117972) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211543) (lf 6493974572352735019030) (lf 3211543) (lf 3211543))) (node (node (lf 4228112411) (lf 1008918473160097816) (lf 4228112411) (lf 4228112411)) (node (lf 15369543875) (lf 981884780365168694) (lf 15369543875) (lf 15369543875)) (node (lf 7449927719) (lf 1130507971483648042) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 972878685319921696) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 85770363551772) (lf 26941055131685) (lf 26941055131685)) (node (lf 981897982156300426) (lf 8486529200181396406336) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974965) (lf 828759097586614280) (lf 974965) (lf 974965))) (node (node (lf 2214731785) (lf 126450682724363) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 123158724870216) (lf 12282388627) (lf 12282388627)) (node (lf 8265082710607389065360) (lf 138000118751274) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 14093884496544902529086) (lf 7453340366678639755276) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 48930482233365) (lf 136348770959466) (lf 48930482233365) (lf 48930482233365)) (node (lf 175926223028272) (lf 9150503889449974857772) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101288655) (lf 1130534358420930582) (lf 15101288655) (lf 15101288655)) (node (lf 3178785) (lf 7969759134248457289750) (lf 3178785) (lf 3178785))) (node (node (lf 123708011454609) (lf 1035953265466703896) (lf 123708011454609) (lf 123708011454609)) (node (lf 98530627489893313900199942) (lf 9150503894947532996662) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846534) (lf 138003206307928) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3293511) (lf 7969885242734605287460) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 1071957878195994672) (lf 1138821)) (node (lf 15235080355) (lf 7084324429206577840156) (lf 15235080355) (lf 15235080355)) (node (lf 5973286983) (lf 1116992771602710582) (lf 5973286983) (lf 5973286983)) (node (lf 109412288176133265261412394) (lf 1071971068376105040) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 1269899) (lf 125353386082328) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 13690830900) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1117004865827684428) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 5534689831825006821388) (lf 991349) (lf 991349))) (node (node (lf 3422724115) (lf 136348502523962) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322647) (lf 1032278) (lf 135802505322647) (lf 135802505322647)) (node (lf 118761350267028) (lf 1130517864806744072) (lf 118761350267028) (lf 118761350267028)) (node (lf 3416479) (lf 7674566191972782178324) (lf 3416479) (lf 3416479))) (node (node (lf 1286173) (lf 1032216) (lf 1286173) (lf 1286173)) (node (lf 9445602264933327044768) (lf 136347495383092) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345441489) (lf 936836691275677728) (lf 141302345441489) (lf 141302345441489)) (node (lf 3457325) (lf 6051252716781923729434) (lf 3457325) (lf 3457325)))) (node (node (node (lf 872488965) (lf 3441003) (lf 1071971072872398928) (lf 872488965)) (node (lf 125355869642884) (lf 85769020981276) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013063) (lf 112158642372666) (lf 119311039013063) (lf 119311039013063)) (node (lf 130307430383788) (lf 6493929528659879837704) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 7527046280383705464964) (lf 12214255627) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449468967) (lf 125356540198966) (lf 7449468967) (lf 7449468967)) (node (lf 7449731143) (lf 1117019159478976598) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 6272568601973985820684) (lf 16577781943) (lf 16577781943))) (node (node (lf 29138736029701) (lf 1008918476045942860) (lf 29138736029701) (lf 29138736029701)) (node (lf 32439015923739) (lf 15435907174) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769417) (lf 1130512367516958732) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 7969876226739257507860) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638229) (lf 8456192024) (lf 103914654638229) (lf 103914654638229)) (node (lf 8338874188302428700867) (lf 1117012562409111604) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778560549) (lf 101166210785318) (lf 6778560549) (lf 6778560549)) (node (lf 3522871) (lf 7674755346455666966554) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1116978477548617756) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 900825485704495168) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040706222) (lf 6272631650169745866760) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695889) (lf 94561892663307) (lf 1695889) (lf 1695889)) (node (lf 106114751783085) (lf 112163071557696) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510223437) (lf 9150612004428334268512) (lf 6510223437) (lf 6510223437)) (node (lf 1007709) (lf 7969714092754625363980) (lf 1007709) (lf 1007709))) (node (node (lf 100065692762246) (lf 1117012562409111563) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823216705567) (lf 8043645201829859950636) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584816600607743361050) (lf 1130488178931875862) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326231) (lf 7305631311597431685142) (lf 3326231) (lf 3326231))) (node (node (lf 35736342732825) (lf 119852807929880) (lf 35736342732825) (lf 35736342732825)) (node (lf 13490495621) (lf 7379562420672666271798) (lf 13490495621) (lf 13490495621)) (node (lf 56631493189671) (lf 1130517867088445482) (lf 56631493189671) (lf 56631493189671)) (node (lf 3506497) (lf 7305793446681575456800) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9739988966106397196292) (lf 85771235328007) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532859376786292772) (lf 11543199788) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535388921925) (lf 1116998269160849472) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 882806691161735176) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 8456142859) (lf 5436088337) (lf 5436088337)) (node (lf 11363716796102272647188) (lf 136352864600136) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008921229187940496) (lf 138004682154094) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17249018081) (lf 7969885229540465754124) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269787) (lf 10469212184) (lf 1269787) (lf 1269787)) (node (lf 106115691421857) (lf 8265123224305089069100) (lf 106115691421857) (lf 106115691421857)) (node (lf 1835214) (lf 1130496975293464602) (lf 1835214) (lf 1835214)) (node (lf 3326241) (lf 855785094336987158) (lf 3326241) (lf 3326241))) (node (node (lf 1008911880453062800) (lf 136347898544152) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768159698950) (lf 1116992771199778870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720617126) (lf 1130514569895690302) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244363) (lf 882806693175001126) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 1071957877524906022) (lf 286725)) (node (lf 3422855203) (lf 109961632350236) (lf 3422855203) (lf 3422855203)) (node (lf 1035937878814244998) (lf 981884782781349942) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 991335) (lf 1130534361507938372) (lf 991335) (lf 991335))) (node (node (lf 79174032212100) (lf 1138712) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 119858310889516) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 9150503904843137646664) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056439) (lf 7305766411889671651336) (lf 2056439) (lf 2056439))) (node (node (lf 14026940557) (lf 105557411708939) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 125358016593996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794259) (lf 1130488177992351752) (lf 1794259) (lf 1794259)) (node (lf 3187075) (lf 7010438369321756573716) (lf 3187075) (lf 3187075))) (node (node (lf 50031738707987) (lf 475160) (lf 50031738707987) (lf 50031738707987)) (node (lf 141300197744801) (lf 8486529189186280128556) (lf 141300197744801) (lf 141300197744801)) (node (lf 1585320401323098192) (lf 1130512368456482842) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211559) (lf 1071957876451164182) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1204359) (lf 3539291) (lf 891817192172601406) (lf 1204359)) (node (lf 55528894275619) (lf 981870486713958428) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120437257) (lf 1116998268757737530) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 6272523563778688778248) (lf 7315742797) (lf 7315742797))) (node (node (lf 80999653353768227677749252) (lf 10469212167) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 15435874356) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 8486529206778466173004) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147495) (lf 6272559594774731063308) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 105560230330379) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 136354072559706) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 65426780905495) (lf 1130484879725854732) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 828753600833699860) (lf 3383707) (lf 3383707))) (node (node (lf 10477894764999764770828) (lf 5771788312) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5033746499) (lf 109959619084340) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 1130496975964553252) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 828753601236353050) (lf 3260721) (lf 3260721)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 7674737355146901635140) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 864776898818342940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119310502109321) (lf 1117012562409111610) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523735143) (lf 7674521149379438624776) (lf 8523735143) (lf 8523735143))) (node (node (lf 385041) (lf 13422878792) (lf 385041) (lf 385041)) (node (lf 16040468655) (lf 12885426234) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 1008926170412744794) (lf 13893198023) (lf 13893198023)) (node (lf 140754200477912) (lf 6272586616372495335436) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 85771907383428) (lf 112158642372619) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559213) (lf 16644030584) (lf 12953559213) (lf 12953559213)) (node (lf 15101272265) (lf 1130485979774369812) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 8781587009179482718228) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228684) (lf 105561572507672) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940559313576148996) (lf 125351439925300) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 129757741858980) (lf 1130512369261789222) (lf 129757741858980) (lf 129757741858980)) (node (lf 3506491) (lf 7674593220167616217120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 9150566931048665137180) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385855918090) (lf 981890277923536960) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 909393) (lf 7969732104954111623176) (lf 909393) (lf 909393))) (node (node (lf 1695919) (lf 94566456066059) (lf 1695919) (lf 1695919)) (node (lf 864788446912544912) (lf 126456722931776) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709085573325) (lf 125352782151780) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056381) (lf 7453250294686092181516) (lf 2056381) (lf 2056381))) (node (node (lf 18143619768341) (lf 123152416636939) (lf 18143619768341) (lf 18143619768341)) (node (lf 105565935550638) (lf 8265042159511796252716) (lf 105565935550638) (lf 105565935550638)) (node (lf 1126020317460381850) (lf 138001058545686) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244315) (lf 828752501456273430) (lf 3244315) (lf 3244315))) (node (node (lf 87045020344130017658339344) (lf 1008926169741606936) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369543813) (lf 9150449851752004452406) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526599) (lf 1130514568956166192) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227973) (lf 8781587015776552484896) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286731) (lf 3359063) (lf 7453367404769078444074) (lf 286731)) (node (lf 6644129827) (lf 123155772080156) (lf 6644129827) (lf 6644129827)) (node (lf 44535120453701) (lf 1026920777712959542) (lf 44535120453701) (lf 44535120453701)) (node (lf 991305) (lf 1130522267014070342) (lf 991305) (lf 991305))) (node (node (lf 109960827576454) (lf 105557411430411) (lf 109960827576454) (lf 109960827576454)) (node (lf 103915460059277) (lf 11543593004) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344237589254090412032012) (lf 1008916274808094792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056419) (lf 7674728314962298044424) (lf 2056419) (lf 2056419))) (node (node (lf 11879587985) (lf 119855827861562) (lf 11879587985) (lf 11879587985)) (node (lf 105015777091751) (lf 13691240524) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569875) (lf 1130496974085505032) (lf 14698569875) (lf 14698569875)) (node (lf 3252619) (lf 6051225691885624573972) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 704536) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288670369) (lf 1035922479409578028) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944727638820388896) (lf 1130494776672829472) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3326247) (lf 7969876227838769135638) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335435) (lf 3440993) (lf 909834889216999492) (lf 1335435)) (node (lf 10773348923200854310916) (lf 7527091322972686172188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973352521) (lf 1035937872303685690) (lf 5973352521) (lf 5973352521)) (node (lf 892973) (lf 5903624711100845686792) (lf 892973) (lf 892973))) (node (node (lf 112710479126669) (lf 1035913685531148316) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719399) (lf 12214288438) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027648652) (lf 1117004865827848268) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 8523800663) (lf 7231790286609372577804) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161207443) (lf 981894675969933323) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 15033253984) (lf 12886417590) (lf 12886417590)) (node (lf 1777753) (lf 1130493675819008012) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 7674638249566820237332) (lf 3260681) (lf 3260681))) (node (node (lf 88521223397525) (lf 100059450884120) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 112158642372660) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 1130512369127571492) (lf 7181459523) (lf 7181459523)) (node (lf 3424565) (lf 7453250302382673575962) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 7969930297422576746566) (lf 4630814725)) (node (lf 1035923583015338118) (lf 900805694495195164) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 126452293746746) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 69826438324327) (lf 6493974564656153624584) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 385055) (lf 15436144742) (lf 385055) (lf 385055)) (node (lf 12819226791) (lf 15033172026) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 9150612001129799385178) (lf 16040714439) (lf 16040714439)) (node (lf 140754200232120) (lf 7453178237092054122508) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 47830836387863) (lf 9060728918) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 8412535047308448284716) (lf 1564735) (lf 1564735)) (node (lf 136354476007624) (lf 1130496974890811412) (lf 136354476007624) (lf 136354476007624)) (node (lf 3227925) (lf 7453178242589612261398) (lf 3227925) (lf 3227925))) (node (node (lf 2214846487) (lf 1117002666804314136) (lf 2214846487) (lf 2214846487)) (node (lf 125907571876035) (lf 136347898544180) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1130534359494672422) (lf 1892455) (lf 1892455)) (node (lf 3244351) (lf 8781442900588476366880) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 94569476931722) (lf 9150611967044938924060) (lf 94569476931722) (lf 94569476931722)) (node (lf 120410416439491) (lf 9150566950839874437184) (lf 120410416439491) (lf 120410416439491)) (node (lf 892977) (lf 6494019600652427411464) (lf 892977) (lf 892977))) (node (node (lf 2214731789) (lf 109955995041803) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 112163608428616) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 137998105485324) (lf 123709085556881) (lf 123709085556881)) (node (lf 140754267504828) (lf 882806691430170636) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 48930482233367) (lf 126450951569419) (lf 48930482233367) (lf 48930482233367)) (node (lf 12819284142) (lf 8043699245025388494892) (lf 12819284142) (lf 12819284142)) (node (lf 6510321741) (lf 1130517865746268182) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 7305658333195195957270) (lf 3440925) (lf 3440925))) (node (node (lf 106113677893777) (lf 1117012562409111576) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834058006599) (lf 8265060179407863906358) (lf 47834058006599) (lf 47834058006599)) (node (lf 135805726941351) (lf 138001998348358) (lf 135805726941351) (lf 135805726941351)) (node (lf 3211591) (lf 828759099465662500) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3539287) (lf 882806693846089776) (lf 548899)) (node (lf 15235063971) (lf 136349911810076) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852103) (lf 9150620988537844842550) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076604459) (lf 1130522267282505802) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 352267) (lf 5771558923) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 475188) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724082885) (lf 1117002666804592712) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859763) (lf 7969903241739952013320) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 7114014727) (lf 1204243) (lf 1204243)) (node (lf 135802102669463) (lf 15435874390) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564237461) (lf 1130511267736879112) (lf 14564237461) (lf 14564237461)) (node (lf 3318163) (lf 828750302298767380) (lf 3318163) (lf 3318163))) (node (node (lf 119857237680266) (lf 15435874328) (lf 119857237680266) (lf 119857237680266)) (node (lf 9445602264933595545776) (lf 1116992771199516724) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 17248821457) (lf 1130507970812559392) (lf 17248821457) (lf 17248821457)) (node (lf 3309867) (lf 7969903249436533407766) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3457381) (lf 1071965575314260038) (lf 1597603)) (node (lf 125355869642914) (lf 864776894657544220) (lf 125355869642914) (lf 125355869642914)) (node (lf 114912455614661) (lf 1035940071326974010) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676941) (lf 7674512142180183867400) (lf 15906676941) (lf 15906676941))) (node (node (lf 112711552966797) (lf 11543085067) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243499) (lf 12214517814) (lf 4228243499) (lf 4228243499)) (node (lf 7449747535) (lf 1117015860944044118) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 7969660049559096819724) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 109960223506504) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 15301689444) (lf 16644571321) (lf 16644571321)) (node (lf 66526426882121) (lf 1130500272888872972) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 7969849205141493235732) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186389) (lf 100064014286872) (lf 103914386186389) (lf 103914386186389)) (node (lf 14161600707) (lf 136347495612468) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 1130534359360454692) (lf 15504007363) (lf 15504007363)) (node (lf 3359031) (lf 7305793443383040573466) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8486421093999130017820) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 7527172407557188288576) (lf 1663051) (lf 1663051)) (node (lf 16040902862) (lf 7305631303900850290696) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187979) (lf 16644104312) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 16643981370) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 119855224012890) (lf 6510223439) (lf 6510223439)) (node (lf 1007707) (lf 828750301761896460) (lf 1007707) (lf 1007707))) (node (node (lf 84023517546404981246148614) (lf 1026940568519524363) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823350956087) (lf 981879282807029804) (lf 69823350956087) (lf 69823350956087)) (node (lf 12765696388745191374922) (lf 1130517865612050452) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3227927) (lf 828750302432985110) (lf 3227927) (lf 3227927))) (node (node (lf 4228112407) (lf 1026932871938015256) (lf 4228112407) (lf 4228112407)) (node (lf 13758963909) (lf 1035927976698921014) (lf 13758963909) (lf 13758963909)) (node (lf 6912794663) (lf 1130511270018580522) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 1071957877122252832) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 1116978477951549468) (lf 26941055131661) (lf 26941055131661)) (node (lf 981896882577490058) (lf 1026926275271098432) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1007735) (lf 7674638242969750470664) (lf 1007735) (lf 1007735))) (node (node (lf 3288473609) (lf 136348502523956) (lf 3288473609) (lf 3288473609)) (node (lf 100067571941522) (lf 125357748158536) (lf 100067571941522) (lf 100067571941522)) (node (lf 941365585509941392) (lf 138001460928574) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1720444884832141374) (lf 7305793435686459179020) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 48929945329673) (lf 8456585227) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028256) (lf 981879282807259180) (lf 175926223028256) (lf 175926223028256)) (node (lf 15034171598) (lf 1130491477735243802) (lf 15034171598) (lf 15034171598)) (node (lf 3211553) (lf 828759098526138390) (lf 3211553) (lf 3211553))) (node (node (lf 105563922071696) (lf 125351439925272) (lf 105563922071696) (lf 105563922071696)) (node (lf 98531217785703672605851654) (lf 918834387998048310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846502) (lf 138004682702958) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3342663) (lf 828755801064947750) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 7674737344151785357360) (lf 1204357)) (node (lf 12013887651) (lf 7527046286976412385308) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 900825483422728250) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 1130534362313244752) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1400971) (lf 126452897726488) (lf 1400971) (lf 1400971)) (node (lf 6936768500368374268044) (lf 704564) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 981896877409255500) (lf 130306155323589) (lf 130306155323589)) (node (lf 958565) (lf 5682263784414951669772) (lf 958565) (lf 958565))) (node (node (lf 5570207763) (lf 136347495383051) (lf 5570207763) (lf 5570207763)) (node (lf 135801968320663) (lf 123159932829786) (lf 135801968320663) (lf 135801968320663)) (node (lf 14094467220) (lf 1130522262853320712) (lf 14094467220) (lf 14094467220)) (node (lf 3449251) (lf 7969714097152671875092) (lf 3449251) (lf 3449251))) (node (node (lf 18143888236565) (lf 981879282806915096) (lf 18143888236565) (lf 18143888236565)) (node (lf 9445602263833815416992) (lf 1116998268757737524) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123709622460577) (lf 1130517866417356832) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522861) (lf 6125039693076896153626) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1071975470918910040) (lf 1409359877)) (node (lf 1368103) (lf 1116978477548388380) (lf 1368103) (lf 1368103)) (node (lf 114912455614601) (lf 136347495612474) (lf 114912455614601) (lf 114912455614601)) (node (lf 1957999) (lf 828744803935240200) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 475147) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449600047) (lf 126456051843126) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 126452293746774) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 6493929530858903093260) (lf 2039929) (lf 2039929))) (node (node (lf 83417800140907063963435012) (lf 1026932871938015239) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11585104751532957909034) (lf 136354877866086) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332287234073) (lf 1130514566540247052) (lf 53332287234073) (lf 53332287234073)) (node (lf 3326221) (lf 7674737328758622568468) (lf 3326221) (lf 3326221))) (node (node (lf 103914654638221) (lf 918839882200645656) (lf 103914654638221) (lf 103914654638221)) (node (lf 1613893) (lf 119855223881780) (lf 1613893) (lf 1613893)) (node (lf 107598678076771388835266596) (lf 101166210834470) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359035) (lf 828752502127362080) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 8265123215508996046876) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829979639883) (lf 9150485886046581620800) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 6493992579054663139336) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433739) (lf 94563771711499) (lf 1433739) (lf 1433739)) (node (lf 106114751766673) (lf 12885606464) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395921) (lf 1117015860944126048) (lf 53331750395921) (lf 53331750395921)) (node (lf 893021) (lf 7305649320498383061004) (lf 893021) (lf 893021))) (node (node (lf 10134634630) (lf 1117012563684425818) (lf 10134634630) (lf 10134634630)) (node (lf 96111964126363120197550110) (lf 8412580083304722071596) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765696388194831515674) (lf 720658412006014998) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3408153) (lf 7674566193072293806102) (lf 3408153) (lf 3408153))) (node (node (lf 53328528777241) (lf 123151745466392) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571875973) (lf 7527136373262611120182) (lf 125907571875973) (lf 125907571875973)) (node (lf 65428391780423) (lf 1130534359763107882) (lf 65428391780423) (lf 65428391780423)) (node (lf 3522881) (lf 7674728328156437577760) (lf 3522881) (lf 3522881)))) (node (node (node (lf 79791760533807327459983364) (lf 1105931) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532859376786292748) (lf 105564659515436) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535388921869) (lf 8043699260418551283784) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007667) (lf 891813890416492552) (lf 1007667) (lf 1007667))) (node (node (lf 5436219409) (lf 100064618299446) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461588500) (lf 13422805064) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1728595) (lf 1130480481410842632) (lf 1728595) (lf 1728595)) (node (lf 17249018049) (lf 7674755338759085572108) (lf 17249018049) (lf 17249018049))) (node (node (lf 32437539397651) (lf 1116978477548142616) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691389105) (lf 8412697176895033917484) (lf 106115691389105) (lf 106115691389105)) (node (lf 1786062) (lf 1130500273828397082) (lf 1786062) (lf 1786062)) (node (lf 3178789) (lf 882806692101259286) (lf 3178789) (lf 3178789))) (node (node (lf 123158188531856) (lf 94568469331996) (lf 123158188531856) (lf 123158188531856)) (node (lf 127007083520195) (lf 100064014549046) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870067985174806694) (lf 1130517868430622782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293515) (lf 891813892429758502) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p36895 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d663ac88430f1544a66c6812103a601ac3738d5b038a427c6908169007e03dc893c15300fa44963a988b990be1ca245ac8610e9922ce23d8462908b368c38ec3811bed1c4e1bf8df68e17027c38546f9893211d212fc0a12151097638b878c847b2a3c53e88b90e16377c12e825f108a1c7431285a9116622d445b86db150e2a4c11e834f0e260da41b5830101b60b3c1628dcf1bd609043c4870f0e8a1be406a80f101ee3514690912380a2021a37cc6d108be1be430c912190ea447e433883a8e2737dc1b88a8f14fa22e43858ddf04ba22cc45b86db150e08f41c0837f1b4637ac87380fb1c3e441c258845f0e2638642bd84ef08e944763c680d50e2e1d22887c6db221d1c2e165826c847b44646d1870b1b1a074c6ba911b1bed08de11b80210479446e188911387020da2385d1191b46032c06286db013a065c0d7819d0362356c6a28045014e1cdc38587a32232368c06780c522260dac1b8838505b637aa88cc6db039a073c6c68d75222f027488740cd819e033488ac2090481444e36d911181ce15fa4d0c9a11ae9443e095819aa20f0b6c06a87a121db217c3a050e78db603fc16d87a10e0e1d0406a84b3096a2e2a389c6db01f60b6c3d387130ef615ec2c081eb033a433c0cb8d8ca19f06740cf81a11ab635145c7c05901712e2e70890c71c31238e071836e908b238c3478687108a0b3c54885f70c0e2a32422c84506dd2e0606d836e96d701cc1678b4f84220932046c06f0119238e42283690dca1b8c34786870b8e1714364806306fe08d46f582111b9e17dc54685d70ce238448448e1e908b1b943478b4f108a34840378b6b011a111c2e2484591c62d3c37286e30d1e1a1c2e286c9062235d44c081690a2e356a390c72110892dc61cf836a96d71b94347805500ae172a471cb4f1522183c372868f0b8a1a1c30388e30bea10e486748e38db62dac4718b8f17020f641e78b8b16e133f603a83ad080d2e360118037046921c602b90828deb1bd4393c8710e4e218e43186e0971711dc22e8e18969f26845a74b878d222de25bfc109010d2de61ed851896bf1b6c5acc09d03352d3e7108d750db62a14291884b9c221c8e266857e8e3b1c743918b8b10960c3c6fb49a1862237da425c68f0d0e17dc3038b868e471c8c2a48b8d069e1b4438e86f910e21c9c3eb86e30d0e43f43658e2116be0c441bb89a102de35d2391c6db0e46039c2bd471d8e3a0dba3dec68f0d0e17da38ec2cf0d1e1a1c38e85f7170d1c765c6834f0da22d3c35886f510ea1c744258b5905e21b6c5bf8b8919fa16ac342850116f11c8e391836e8e4b1c943de421da1da1efa10dc21b043a1a6a5c1c54b0d8d1c8e1a78b830e462e2c34e8b8d0d4a441c438872710a6439a886c57103be1622885c0af095d44260c181a8a20f1a943d7510590aa440e43387aca203141c5b4c3d70a31288616b83748e471c8c37f90ee8e4744042978b7916b21b641a78b830e462e342be86af01ba1bdc4388727105628842a58b6894430cb41b282e509c216342c381d90ae20e7c1a48a208e4744045c1872316bd14a635983f30a511c8e2a589a116d20794297834f09c21c8c2c65101a1fa43ba87fc5070a3543be878836a8b171b842c590ef10c943f635d86ff065a1b2a391c8310e461f741bb50fb842e00e287cc7270fad43de35886f6a1eb07941bb50f38fae1ede43987b6a1e3039c2be50ef90ce20b23d7c6d30ded1c7e3d783770e3e1f6a876c8730f5543ae17d90ad8dc242b43d750e98d3a1b02873cb790a661b02872c151060d21364268684903b2074439876ca1c721cc40e50e183e6169286fc71f0f760c1a86ec68510422164426480f90e6203a3b7c76f21b721643d750d98d6e14d486bc1510a554356347907684d30b2c13450d3859209aa868c63707c2129a417c5490dfa1b1a27ec85710b220ba279c4f301ba13f2867c60f150143362668576a19701bc864c10b010d42361da908ca18f028426383b508f143160918146a183430474c84191d29430e37e86cea18310bc20e8e92a17f1e1442f87a0a17b03742bb47cb90be1f2a85dc3470ddd42e606e81f8a16f01d420150b580de042404440018012001400084b5082e148c1fa815521671fcc858c8430eb142be07080e5007142b642c8868842f085410b869aa15701d42638402a153132423c50a780de04442248088a14b04240fb50a389a203a2850c6b90d99427e084909d80de021a84dc109213301bc2238088a12f153436750958b32424e26184faa1230e3c174508f858e197a846c0a1098e11c22d1c5a30ddd422e2cb86eea10302841d79080a113130403a8437075a101283ec4c120f9421e2cc84c30af5421603784c1087e1012841c06f021a11140445081892e12fc238507f898210fc201507d887e13ea83dc6e106ea219443387d8a0f30d2c377507786921bba83ac56b0dae117431390738aae1b8440e907190e6218a837c2cd04d941b610c8268a0d71b843ce884710d541a634890678c761bba832c5f118d5418e2b48558a0c313a427880e8a0bf214c82ec87310e1416e34e86a90a761b020cac1330329416634e86ab0d81415e284850b007131ae10c82c904a931a62b48c5b8dae14042ab448d8c5a15bc2464c5998b214cc29b8c5a98b3316429e8c6898bf31ac639853118bd415626d84e11945) (ReplayFast.packedGroup 6 0x462e62786431895462603880890fdb1b9c028805303911c1e01e87170102090c39480170e0e1fb41fb46f9897e1be28afc4bb097a382238dc7f701aa1c6c3a547178f0a1e3438387170e521fd48af51878e8a03528c2c66b1bb9460e06a87410e8a1c1c38787290fe2457e8af8080a30303541fb874522ff21443f8428b851609b28bec78d10521fd28bdc06b00da371a8bcc2b30cd61b6c6e58e0d22ee12f43c687170fea0fdc1d3913f1c2945de10482428df3026c36d86f8a2eb06ec0fb51738db615fa8a0c03304e1443e0358241222a08046e88de1859609c269cd1311b252dc636d84bb097a379c8638de491cb0274887417f82fe451c38591411ba6450416786e70dc62dc46f0802502fe45048a382cf11ca34e28b8c07d000a054a472c07304ee23948b880e90cd6130c6f95171822219ac6f948e58142239430b8df0a2df029c16d873722db21843d14de1a28237828a8c053010d4506167830f06dd05fe167807302fe08448a89140a2cb459406a516b90a21d5a8b4c75722cf21443a251658e8e454e8588152a2830b3c8a9817f013601cc8a080e8a2c719ac68e47a98e2e1ea28b0c66b1b15457e00483f6a283133410880730d1e1a1c2fa824ea15f025404b8d7c9b5703fc07b8d1c82ff0b3c04d914100e6009437386e50dc61a4c34882a102fe0dac1b78371061e0c6c8a9839f01d244c45c781351b56374c6b38de11b020ae40e980950962026c348868f00d2441c07f80f71be6344c02884bf098202f485784a1077936ae6f0915f1b552e3e04d81bb171d457e13a8dd28ea7217c3a9515d80e6021a8adc069008203d40b6915980fa455e06a90eda1da1ca28aac2cf00e64546187824c8ed3210c3b4417f8dce1b94167809b22820a84012817f061e092438991512292374a8a9c6e70dc6040c5b85151967a453e3238b44a293096456c864f15a51c4e5478a930c9e2a320bfc2cf06dd009637386e5004a452404d817f108a0b3c38982a122830864138512f86fe44661878368908b05fc6db8dcf040601ac01282730dce1b9442280c5019e44646d191391bd60a84165836f06d626861808371217d21160bf8db71b9e080c03591490136450401288451bd60b141438ddf012e0ad44d0836f06d60c041bf82410f12214411e874501d212c406a49a1a29221146f591391b46450407a8d2100a24272422c17f1b6e373c10191490136009413986e70dca0b5c15082cb04e200cc5af8d8d012a21141f880fb1b4644ac6fb48458596452404d82710052450425880e887e30abc03580d5220e1d141b8870f06d21e24180824082ff452401282951bd60a2c6ef82ad012e09cc37386e307e206748948d8d02fe0b3c1b7836b061e0c6c1b8839f1aea01a40e9912e82ff0fc40ce91411bee05fc6d1838103ed05fe8a48025052a37ac4228d2101ee0a2c6ef8dcf041201ac1f8819d2252363402d9141013602ec156809704e644644d0836906e20b6c87387a11c3e1c1c25084990e0a1e447038e1904c2010c1d2817f003122e645c8784a25f1b6c87390871c3d21168a4805b2282427238ec1d302a50fc638e83012292009414a8deb225e348407b806707e2368c1458ddf055a4504422836b03ee0b3c0dd8dcf1ab6445401f87850e0e1ca403e8df702d20c446ba484587e22112898c1b122511c761f88da30e3a0da2897c3f11b46452402d909e87e30fc4071912f229e3482897d149004a0a2c6ef83f1059e373c10480e3052a37ac156809713420da41b891309343452401282951bd60a2c6ef8209055a0c0489789a0a29f452402d9141010d42fe16d90bf0481453642f878487e307648a48025052a37ac1458ddf00b6450437386e306d60e7c1f8909d1a411c4e162871306d5452e4308764a29300948a382c506d6009438991478dce1b9415282a9013e0b2c8a15141804a1b9c37280d701b60dac16f9141054a45161549143842609c28a0c02501b60dac16f8deb06e22e0406e80d704e61b9c37186db0162041c081810108ea387c6d1839f1a42386488c830f00ce02646e782af21cd44fe264857ea27b217c3f6513b90c21d0a89cc2c5070a0daa012c0251bed44de3ba81e8a26b0dac07483710962079c06a90ed0ee944a636d809d032d433e86781a101363512471c36f058a0e7a11ec6930d0e01c4039832711c500963858ddf047a0094013806f01b2038c5af8d2106d644ac6c6837f1b46433c1f88dea847b44a4895823d1bd644ce1bf836aa2570e041b5423d8e16377c11e82751b6e09dc6a2805b01360ab489486db1b4644648998d2107e2067405c8b81032e0c04188830f1b1a35d46e78121041244aa1f8c2ad012e0dbc1b58311061e0dc46ba8dcf02da08241f8513380b644b60808086a25308f43858ddf012e036c06f82ab059e0b146e78deb041209d413b8db71a8a016c05c819d22520da41b883811b4644b4898c3f102e605b46ad8d7509ab048c0ae43f181f6446403581e70eea1de4383870f0e821e1439680d50486021403e85cf07e213540218e111c3e4224703512981b6037c3858ddf047a0b146f582751b6e09dc6a2805b01720b3c6e7820905560c0418891291ae944be03582410f0a1c1c39480f7223244ac0b6800500f944a602d823500662d7c6c681d3024244a40dd8da3225644b60438d20a25701ac0b681530482)) (q (ReplayFast.packedGroup 6 0x4916109924482c301c40b0526381ce13ea930c33b1bbd497e038812302bd1f9e42887e6a4bb084c152525b80e2057a3fbc7d50fed49661bf82e8a4af026c143826ca4ab0b1c32e525390a21f9c1e4525183764312927c8290ed5463e8c780d4a49b2184925c74301a947d601f806701ea067c03f91f5027d49266e8833b1bc5491e04f91f8a41b48341bc5245813e0a0c1375243a39a079a920c30f073545561089154a3c3017c8f0523f80ce03b491f4d5182d2354291fc0a700fe48f63968738a47704840a952398676098291bc5690a021562919c10f2465207e039881ea46b0b141b5523391ca1a4c3439139242a0caa918c09704c12ba657480d4a45f2d7c09281caa45b0d541ba522b8dce1b9415482a724530b04138522787b61712912c8750f83219c3e0522380ce03d40e781e702a6351e8b58778832f1b9c04e86db032e2d7c09281cb014623948fd8d4702e63582910c06f00a62dfa90fc06f00a6432290ec10f05d1486e40687d50e7d1e5e03a84c1075a100a39ec79710521cf290ac2c305d1467604d8105052a4672908d1391afd483642b87daa3f308641648270a23716042bc50ed858609326b2c6e110aa219c4324d4b87c2172a63dc0d521da01fa5a7c01f00a2072c0cc4ae990861d1a46ac8d51ac205e468248d582e205bc68444d580e21352469c2c723ed207e1618b4e8f7f027436d819b032e1b9c019801f024a08d414a81ca8f5b470c6dd46f790ea1b06433881e89fb352c56a84fd15d22d141aa81d906ee31ec3ec44fd9a9613f43608d8307023602360c4fd0f7e352c0ec86db164a2d1446988d50da2066c0cb801f024a07cc0f78999165e021c2b486c10b1205c40b58d008d8320b441888671066207c43c90630cf61bda27ec7bf0292352c0ec8ad50db62c945a288d50d261a1c1a7835b15820c94196838f13322d0c554869d0d4a1eb40cb81f3165e15a42a0858909fa1b0242bc85910ad1eb656a82ef168a1a9434e86e70da21b946bf8d650d82215443387ad0f820be41a2822504ea095c1508a8e9acb26643df8d4b11a61a44297854302e22bec683851907ba2dfa3a4c74901a91efe3df8aa89a53360c4728d688f7f352c56a86db168a1a8417787bf24320bec69488e5223626646c1813b06aa285457481f30af134a656a82ef0d421efc90c82fb026e0be41128d4b0dce1b943488d5d226234a428d91f9071e3594154827b151d47e62978ad50db62c945a286d115d20d5490a8b18a20b44e48a347bfa4322d1456a82ef0da21eac43987bf06820d5457491fd15821ed43f0885d0d42352c46a86db0d220cb45a189990d4a1b0429785410a862cbc57d851b0a3207cc1ee8197218a35726a5cad5168a1b9c37191f9069e0d541ad8ae915820e6c1cc832d16862aa44cc869d0d4a0bbc6a59105241a0bec3da87e110ba1b04297854315f62e1c3058b36a41b266446986e70d2204dc09d8173142a147c0e281cb00ba239408280871a0944161968b430d3a2664554920d220a48426a5caa91aee23946b0921b23c6352a90dc9990dce1a4409b813b02d22854684851f0396015c4698999225a05a468452199ace485e4728d80a42b1abc280852b0dee484e40a883310f147e656a8b450da22c6435786f710ea219c3e091f898f7219c3e08c7aa4231a840b382faa41f1a8417782faa41b0cb45a189990d4a05bc3604c7b95aa1b448fc4be586e22f949068c5298370dfc6c04be597ca0d441ad8c7a97cb306c1aa8be4a1f343e43df520d86ae2f62905d1772413173c32b52078d5e1bda902c2ef05f1480e04e826f240300cc5af51ff813a1b6c01e803f1a76354c09281b5033147f6178835b06812e3e0818b8ea3f705b40b48d4b2262349a8fcc34105de2aa28fbc4c50cb947d63a688610e5547ce6be86171b11477e02a91dea3e30b4c8f7c4d10cb947b615682af1b7147ae268857aa3d304048c651e7a38613448e191e585a619728f1c12516bd478610882349a9347846a48d27033e34aa6a4c1a5034235228f0cd4b1aee068c69651b18d4246c28efc06f010e037432e51bb9b36073c6b651b185de46ea8d7d1b11aba07346b051539b2207340e78d7d11ca358a32ad15300d61d1c3c580d50caa091a3c8c85f0f21369e6d391af1a65453e3358e148e1f1b6c6ed90c71bb10fc603582b301aa1d143878789041245dc1f885cf2292453a8eecb3d0c862d028edc09f059609b4138827304020fc28ecc2090bc6091a8ebc8510f1147566b18d4f1a1e474e0b48152a3a303dc0788cfe9b4f09ec13b8da6a39f19ac6cf51cd8ef21cb6428872ca39701c40b151c98db6346c8638d18a35b01ac8d651c78cd6372a8e2c6171b91470e3348024a38305b40f351bf80d203548b4815aa37b03fc06a51bb85f208741a051b990e61efa8dbc1110b3e07fa6d5c0f701e236ac37c8cfea36b1b6c05090c708ea34f424c8e0ca36703ec07b8d08a363073c0e98d76a35f09d469750b580a642d28d6c03f00f946ae349868722560c9c1b751a99b92178c70451a790c21cda8d2c3012229468e36d8d7b1b12178c8638d86a0e31a14370907110911c9e39386f6a3434654706519f820e467602d80b8a33721843c95167a2ce1e228ccc1f3073d465e0359176a32b13348b95193839a06848c8c0d50152463e3a0885f0e69463604d80510171) (q (ReplayFast.packedGroup 6 0x130c70a841b22e2098413992d5041f037407382e4841b0cec15b81d5012a1b442aa855308c2185c232826712360994629847b0c6a004c102820f041a09cc3788189033a02948388cef19e2016c060483b8bca18fc1f58163056e02540ea806701aa1d0c43087fb0f261d9419d868f0d0e17fc41d8cf3a352462a41dc63f0d0e0fac34785ff06760adc0ea80950da215542a984610c2e11941338c4b04ca18d4104820f041a177c67990708bcb179441d8e191b9b13446e2c2d10cb920ee36d91111b8917960b182b7012a075403380d50e8a21443c4874310c21e4c19d86d11b9a3724104826704c245dc31485ab0c32179441d886710ea1bcc56c4dc580e6058c15b809503aa019c06a874510a21fc43a188610f261d0442f880706761b6c6e292cf1096173c23d845d08fe4a5c48d82650afe09cc06e84d1017a3512710c4d124a937360b182b7012a075403380d50e8621843c9874110be201c19d8dc50db6212c22e82670afe08242688dce9b8b1b6c2bf8daf8986134470f484b8db6106c88d84e282c7058c36d913e82c74bbc710884b057e075404a80670db603543a2874710a2210c3f887d102c6491c6ed92f706c3491c8b984c306c2176e96d8ddc86c30b0c9238073057e03742618ddd259e173c12983010c8e0d820b1c84b0db64be40b185db19f31c8c70445db83aa02543bf85550aa6176a3bfc6db0e46371a2edc2bf00ce035436d9111013e1b6c136827104e6080410987230e8a21443c4874110be1dfc15f80670da233e46d78041045e08b412182410c560bb42ed4163813e0afc04a81d500ce03543a288510f120fac6a68dc92352090c122820106020c0c1388d6d01c6058a6a6c09500ce035436d83a71a5e444404f874310c21c243a0885f0e52025403382710402084c6d280410032020408d841f082a35346e685171b8934be04f80670db6178c2bf80e704e2116e100911c8303027c04a806701aa0b04922925704da09c4139820103024654704874310c21c243a0885f0e6a02540338daf1a7a010422d4181812a019c06a874310c21c243a0885f0e6a34bc0208db11b9234c41d381809b63019c2f1911c9a5f1d0c43087090e82217c39a809500ce36c469783a7007a06060c080a6a5f30afc04a81d500ce03543a288510fe21b6c6ed8db925ea4bde3918dd8a5eb1b6c2f192cf1bba47e6261857e90974bbc4258e21a32a457a425cddf013e47e41a7928503aa025403386db01aa1d0442f872910960a2e36d828b083e106c7108e1f098616442bd428b813e019c36d8081007a01042bf8d451b6e039c145526f8e8a21443c48ddf013e47e46e7834f250a019c93782c1040609c4120802900660c04181815d1ae94bce1819126a5e30ac415d8dbaa56f376c95d92b6a5df1b6c268857ea5db0c0c8df52eb8bfe4ba62f18c4aa4af0b0492b45e18c2a41c22edc5e10bb641c222dd2d9014e116c0c0c18100314a8e13b92a299ef1a1c36886e30c82199464c90710d3a33dc676912f0a961b2a951d2a325b14b9e96291391b3d4b966fd836b06fe37ba96fcdc325be0daa971c30106dd4b1605086db25894b8608284aea58b12fc08992c508f14b7e1bf8dc0a5bb190c323918b030629c2700c0251c014a6e0338e111c0e010c94d52db8cd6374296cc03d01554b2607a80f72592366a96bc0dd05d14b563358de6a5a703dc25c928ca59f12cc03383a7259d4b4603392cf88360fda966c0d50e8a21443f883f72597173c32c4d3781ee03b469b52b5a56a0352964d1391bcd4b0604f827100524b02963c27716a54b0637386e5013e09b413880e904264b028b8c0670402005c10483f722e23722962c02b01d14b0e265865ca583041c15452bf813e0b3413880370db6132c23c52b780ce376c70a809f23f20b3407c92b6a57b0aac32e52bb898a4ae6166865ca56f09c420d8dc904260aec6d880d500824ad63a2872d01014ace2cf84faa563351437c8e1ea55f35d470081210676063a956ce111b32457c25b81a123694aae8978dd2a553491c6e952a79b463804867833b04e6063c00982608e971d2c06a52a5a4ce4a925c5c6db17154a966ea82b91c014a8e23d8474a543106c0b4807ea53f1b6c2bc529d80ce05b40aa529b882a020294cc25305c20c041b8835ea52f0084127529589fa47cc6c652938c2e11a2933c2b724cd4a46180824ca51f1cb44054461856e0cec00a8017031e1184133528d8842460e0339182a44705b4911515fa2be384425c8e18a5171d0406a4b5386e60cec5a95289a4da0ac46ea5287a15e35f4104911ca50b4a1415e82bf1b854a166e782bb1c01447688e8242a50735d436d868f0d0e099c62587930bfe218486387431ada12ec06a52818c2e375293fc355155d49f6104833b04e60982638c43d09f5301e36d8c0706a20d5c6244be18db62f84638835b184149d60339274a4f70cec1af52798e5a1e9293bc0f5010b019c0425275808201f2939c16d01ea0abc89352718b9e1982937cddf248a36da936c2b7055a378a935c5f10cc149a60338043085a01fa933c2bf1bbd45c62e7824e86c30d841b882e8a24f019c8b888290f1a09040098007224d45c603387310eb645c28b3d1670489301e36d8c0706aa2f52932c2c506dd450e8b58766a277006406a913b0e1136a66d48dd1013e450a930d2611b19) (ReplayFast.packedGroup 6 0x4bea937c84b248e1344952809500ce03543a388430fa21d1442887f10e8621843c9876501ba0b0c039816306c20cec0c7801500264b4413085cf04e64a621b0c4c90e8e210c3e8874510a21fc4923926f06c2376a0b2cded00e60c4c876803302c9212e97391732502212c162836b06fe46546f752ad858a0dac1bf91391b294a0642582c506d60dfc89c9281039a3652940c4d110960094162836b06fe370442582c506de0c0404a8067057a178c8b3d16701a9383e15a91149c071b6c8fc495b8db6027c940895a88eb1b6c258857b02c605f4373915f1c1a028423a86f92102421c2c884eb038e380c9568e0f0856292a425c84b22e6058c36d868f0d0e130c26684d11b5e38149728dca9097212c973c4b122e5212e4258dc30db615fc0b18095099a13442648dfb1c0237f42f183a7259e4bec93ec7ef230721843fd484b909612c425a84b7096649545c5484b8db6212c2bf4dc7813e0b040744d3d814211d2425c1d502c6025403384cd09a2132494280d50e821d0c42f8861100e1fec69e8dc71b92373c1d392e7109534f604a81d500ce03543a188610ff61e4c3a0885f0e6a132426680e701c2058c8c1841b1076382493e846708c6185c0048d3ca30702540ea806701aa1d0c43087fb0f261d0442f87290d0e134434784cd0bfe132407281632306382493e92f508c5460e04a81d500ce03543a188610eca058c36d91830676063c62181170242178c0af8d74a30702540ea806701aa49bc2f19182a5fb019c06a874110be1ca4040800722394bee94984631baa11fc92b8d3a9c0f1d0c43087930eca075404a8b8b24de11843a188610ff61d940ea84b101ba03840b18095171649bc231833b08f611f423f818d1c0e35140ce805d017534f66ec925704da34f413980aaa4fb0aec06e80e1012a11ec23e847f1c0634f492b805d1bb249f405e52f580ce002404052e7a52611fc6dc92571a614b962ff8cd38bc6334c3218cd0830307540b18095002a0e9c0c7833b256d058e0b1818101d603d407b80ed01f24ac497b92fd058a44e41b5809b1b3e0dfc2618186a5bf479470052db81aa45a40aa41818db606042bf52d581aa1d043a2885f10a21ca43f8807f00120fd2958c6db1bfe421c6cb52ab82fa07348d78d9706360dba8eec10525fd462e16292e6a2f31b6c84391391bfd353636d8c3d814211e20c3c23d01d106060b184cd09a238040c08e05030e19ac6f2418781ce058c26692e50303058c2688e01099a130c3478687030237fc0c3817f1b9617fc2f191dc830f039c0b184c3030237fc1b5837f1be506060b184d11c02061c0c0817f0cd6378a0c0c4d10986061c0b18e0103020ae420d84c9099a12c404a80670d1e1a1c2ff8c3d0c2e0cf406a818519ef462c3238c52987b019c6f391a922f10cf63a288510fe230f4967418782c613246a681871bfa44bc6f84187830e058c2688e0103020ae406e80e7012a185c629833d0c8e312a19ec5cf259e1fbc172886104e61e4c13241879a9a132407381630306061c19e8dfd06de0dac89c830106360dc46cd92231ad90cf6258809502c6134470081810572019c0c280d50e8a21443f8833d1a9a106c2aa8553259e17642ef864719ed35360b181810992039c6a692ab1bfa0dac1bf8df0a557134434384cd0d1e17fc0b18e0101ce185c62585e325bd35360b184d11c02060415c84c90962039c04a8067030a03543a288510fe21e2496f82090bc64b3c12392e31bf90606268816303023534923817f1ba9353626884c30302058c70084c9099a12c434786870bfe176c61c8185231630f62f1866b1b7530e661b8d4d25a930de15982bd1b7506060b18181248e4aac6ea418182c6134470084c9099a130c258809500ce1a3c34385ff256233cc61b818124ae37546dc9139057a4bd48a9871a8303058c69d8181227207346964c378dca028c23f84ab187230f43278c36a563058c25880e7012a06140c192b1185e060492b8dd506d60dfc6e9418182c6134470084c9096234cc0c08d30a563058c2688e01099212c46ed8dc903030af40c04c2f807a11fc054873710c2202442541638db6058c07a80f9185e468484391951b31381626184cd1c1930be0b180f501da03e497e809b01ee4bdc975833b01d601dc36d868f0d0e0fac96d857b25fe495497d92b10bfe1be423a8d9f1b96126c2ca85e31c0a113461752ff80e60b0c07452db89924b6a97ec6db1a86421c69652fb87d61b6c347868724aa17fc93590871b36368c6c7861725d149ae70a8e1f0c2e49aa97bc6db1b26421c6f452eb8db64b848438d9124ae34b2970cd4324ae377296dc16301f203b407b84c31b5e38546f48d4324ae377494bc33b0c2e2b52106c7650f261fec106526b87d61a3c34392eb1b95381620f84151c09058e36d913f02c545c621384e29c2f028436d8479075e00ac23a86e505864b1497080e882c71b6c0b18cf9896215fa678c2d124d517961b98c2482c7058c15b81d5012a019c36d80d50e8621843b287930ff61794678820d19f133c62f286db107615fa677c0670b9e447241dc4cd09a238422f2c6db0bca15fa309c41f0836385c2c88e1487531e4c3b28095002a005c1d4818904ce15b430990728bcb058c15b809503aa019c06a874310c21d943c987fb0bca083441d80730e8a21443f8833b01ce)))) (q (q (ReplayFast.packedGroup 6 0x9dc69d8107017d1c3e7029289221e025436d833b188a244c0c7818d0e1e004c08d819d04c209cc13b8275236a1eb430b91951c111ef623a833d0516443c04a80671b5205940c09247251203543a188610ff61d0442f873502c61b6c3de8dff1c024a046fe80a10df212fc9518d3a8f7b11d419e828b02c61b6c19d91f90e1d1eb66ad8d451b6e017c3d6470f8db6312462286431c3d11d619e8da90302491c3348dde867b0a2c887809500ce36a40b28181248e4a2406a874310c21e4c3b282d1067a11d46ff84c50cc233c42e7928d1bf511d6168828b02c6025436d833b1226063c0c6801302360674130827304ee09d48fb8d571a8636cc6e2805f01ba02e219ec2d1248e3774262866119e2173c9468dd883030a2c8878da902c6025403386db03024a1406a87430e8a218442887650f261fec3c4833d08ea1c3c6ff8dfb1b8638048638dfd22ee4a4c2e783a5211237e2387c16305163814942910f012a1b6c19d8c45031e004c1308277236a1c3c3bfd1c51b9d1c3e145910f012a058c19d818f022e1b6c4878c4900ce44548bb83010c8e05749574475867a0a2c887809500ce060494280d50e82217c39484751bfe37ec6f780750f7a42246fc804319a511d619e877f067a0a2c887809500ce06049428da902c61b6c387809f08ea22cc07180e70b9e21143238b28908b36a404a806701aa1d0442f8729171638444228cd381021034204470f867a06046ef870f08ae4be2459c09f01aa1d0442f87a122ce44741808201180e09bc13982da88eb027c23a8da88f5b041c05c433da2e6058c145818109860cf223ac27119e609b219ec6870d1e0fac2ff86db1b96334c70f41818516443c0b280950302365419e926d116611d43d68dc288eb025403380d50e8621843c98765051636546d481630db60cec489818f031a004c0ce826104e609dc13a84751b4922ce145910f012a059419e926d030236543d68dca867b0a2c88781811b2a0cf495c8dd4867b42fc145910f030236546d482b125721c3c6dc833d081a025403380d50e8621843fd828b1b2a058c32e865701b633bc27b80171165443e0ea81cd256106060c0910f02ca49b46d48163012a019c36d80d50e8621843b28793225e370c19d8913031e0634009819d04c209cc13b82751b4b34c48cf8da4a25f1d144288789098a019c905510f8516058c36d83611bfd06060b1809500ce1b6c85f84c525764af46ea81d501aa0cf43a1840d082a21846eb87650ff642040c0865d256e036c231847b09ed42fe6d4828b1b9637746ff82bb013e0b34138826d03aa33ce100827319e5380e2608e0318723742701c2cb258136c60bf8dbb1bd61b6c347868707d64b926d4c1650516380c6f4428b851612d425b84b325de2e2a61cc61716490a2e1459172908b025403380d50e8621843fd876502c600ec0048005000e00f4231818b19e6351423d819d04e60302145c84525de0a2c2668c3899e7025403380d50e8a21443c48163220e09041808c06987319ac708484582ca0a2c8ca8de48f5b082423accef0cad0a2e1459172867b02546dc920925f90a2e0b281630516491c268817f08ea0cf40ea8844867b058c0b2828b248e13440bf8475254a106c04a806701aa1d043a1885f10c21ca43b2833d0f5a0cec422c66b1c011eb60b1809500ce063c002808088eb1b6c924926f1bd50cf66e8866b1bbd0a2e20d816509a230dc14581d51c0219ac6f180671b7611d42f18716851705942688c3701ce025403380d505161d144288789067a0dbc422830123b21eb219ec16509a230dc1458257012a019c06a83eb0d0e1a3c2ff841b1872370c6e784c906760cf46794c39812a019c06a874310c21d943a0885f0e52058c0be92fd0102178c0028e0124c2063a61bd285186e2112145c6e50dce059407380e109a613442ed826d04e2084c1548037012a019c06a874110be1ca46d48db118720a2a6d8c3eb0db611dc24d866b2535176e2ed8dde9b5336ec6d48deb040636c270bc0e701c209c4136820104e642fa425d1ed056a36ea23ac0e706de0c04070910f1b750d8619d8acc82cb212c161816509620d8470b865d232a11d270bc36109620b0c1f584b91c0e4b1492a915e9c0f385c70a4361896212d425b84b3171633c470b8e0882cb212c161816506c207548bc92aa86c30d840b28e0522e537be6ff84c11bf5365626284cf1c190d8636d857f06c2212c0b2924702c6025403384d1004a130c2648ddd1c2a0ae406a928123061d0a1b0d17302ca212c923809500ce134495280d506c2130c6ff43618e8621843fd816509a2212c0b1809506c2130c2648daf250238520b2d17310960b0c9238165069e44e41b7912f25560c0418d8e071bde009404a80671ba60ae406a874510a21d5c6b3923b02da36526f7c4cf1bdd351e6a381ec9c0f059442582c306de0c6c1b58371069e44e49558163012a019c36d84d1004a132470382b901aa1d043a1885f10c21dd43fd85790b024a046cd8d6d02da07b2940c3a72525381e425912f255105960b28e0703aa4a02703c1651c0e4a062668dfa9c0f212c92384d1254a025403380d502ca058c36d8e071ad20cec937cc450c8631226b4c4cd1bb10596425926f03aa074c0b28d68a4df212c92384d1254a058c04a806701aa1d0c43087fb24de38042648dfd074e) (ReplayFast.packedGroup 6 0x1a1c1b082ab06d60dbc1b8830107e202744729129033646ac193819d0066045c1bf8271109620ea1f8c16505560dac05f8d7b055e306c6bf436186c2059405f84fd07e2191401243f186c212c48f2816486c32dc40b28b8b05960d8404b80991bb50d8605f84fd080605945b88b8b05960b4c61c802500ce03543a0885f0e520d8430b83f11b912e2e36d809d0336045c0199129033a23940b2806706d60dbc8d5827106e20c040cb883b012e03543a0874510be21443ba875703ce054c6b04b71880605941a780bf1afe36246bd8b71096212ec96f4b71817e362404c816500ce03548ed874512b635f442882d30f1246941b7440382ca02fc3498687058a0dac1b7837f242e0c9a0b2c0bf0db6100c6c1809d033600d45b880bf080613f40b28dc3248e375430b8dcd1c01243e03380d51167019c3a288510eae4a440a94165813202fc2018d291b061b6c04e819b024a354c0b49129033a059460391ff235a1cac43087371166073c6cb92b1226234ec23f80a8916705942018de3017e34a46c186db013a066c0928d5302d2301c8d6872910be1d04157809900ce21123c2c7070db6028432a86db0afe02fc6c68d7f097e4582383c4cb1b89100e36d913f080519560cd80352151184e36d90c7017e019c26592bf1a9a00d41d78b5f1b0a35fc6c38d7b1afa010c20a80f701021ca442f87852415100e05f84fd25de1954923895b11ca243c9778655248e256c36d809d0336049408b80350066059460388e524ce184c03387071c1235b46aa8ddb007e05a404b884500e6019c3a0874510be2144394875700fe054c206830108051c1e9778655248e256c36d809d0336049408b80350066059460388e524ce184c03380990e0e211667c80d48e0f02fc27e92470efe01cc03380770e821d1442f88510e521d5c38386171bb2353c8ea803f02d20c0403f840d0807093407384028e0f1d0442f872900ce356c01f816900f9195630986db0caa239438381d70e4635aa383d2ef250a059430988b30cab02fc8ca8d868c274bbc0b280bf09fa1954923895b11ca301c61c890f12b61b6c04e819b024a239493383eb22be019c4228ddb1ada355404b803f02d203543a0885f0e5201fc20d86130e0e15ea422c6db0afe499c033809901aa1d0442f87750e5202fc27e88e50efe1b6c04e819b024a44a40ce84c30e0e2e2c617861723f62114624c37303cd1dfe3bf8d749873379c6e886171bd519569778165250a30e48b986550e0d22ce36d809d0336049408b803311ca301c2bf80e704e222ca61cc3eb22be02fc36d8d8d12b635fc6c48d7b187207446bb908722c130e604c80bf1afe03dc6974c0781ea03dc69c8d3686c31b6c04e819b024a23946a78d6306c236e25f0d26d251237425c5c71b00ce353c6b18ddd007e4a821b0c1692359059605f84fd0db638841b08d831c0202740cd803502ca185c5b8d0a91bf905961b08165058237521b0c36122e51c3e37386db0e1d256e05f92949227025c8df483b9ac6488c6c8436186c21c1e07380e1017e13f436d84c31b5e13246c58e150336185c01982711bb90d8638380e701c202fc27e883b232a13241b086171c1122ce25880bf09fa019c489809701aa1d14428875712b6185c6e48d6d116635524adc0671aea356c4598dce922712c407380e100ce01dc0c38db91ac6026418180d522d24752383c0e701ca038471080bf09fa1b6c38388e5033600cc092827124ce195412785cf0992243c20d80f90962039c070806702c6061c6b68d55012e00fc0b48c7a8cab039c07086db033600cc1388125022e239405f84fd0d261a1c19584c90caa243e0eb8d751ada1dfe30b8d628cab499c07c84b1017e13f403386550ff6025c06a874510a21d5c3bf80670bc635d46ad88b38606474a32ac3eb0d0e1a3c2ff80f90962039c070806702c638646e481871ada355410480970ca921166d191311a89195618181690caa30623fdcddf0bc636e2383c0bf09fa363438392470ff51c1e05f8d8d057e106c07c84b109fa35ec2f187070ff713248f94707817e019c92b87071a551ef615d8db88e1f0274894819b004e049438780e88e3702fc07a80ed01f2367c6a191311b151c3e082810f039511d689e872882cb02fc36d8d831baa02740b24361817e1b6c6c381651bb1061e05f86db1b12376c0b2d1410335058e03380990e364b3a05fc6db02c602fc07580f501ee03e40b283611a6e364c6f4809b0df24b240c380251b62380c6f2418785a61314895818686c3059405f80f5255905963878163017e03dc07680f902ca11d436d83611a76380437c8c391bf91eb66e18e010db61a3c34385ff1bf6178c66843618db6058c1b0870f817e03dc07c80f525ee02fc07680f901ea4baa23ac6db0d1e1a1c6f48dff1c3e4b8419d8c451892185c3278e151886431c2648e070bfd059623a84c524aa02fc07b86db02c603e40b283611bc511d605f80f901da03dc0b186db1bd237fc1b092e0817f4b9c05f4467980e2f8219ecb711bd50a2e25892b882cb37a46e882cd258102fe0b180bf02ca009436d8b290c862c920c0c0671c2d05968f880bf9b520a2c0b28163012a019c36d910f0302491c94480d50e8621843b287930ff60cf423a87bd0e1e37fc7008dfb218e37f44ad86172526119c00a801708f6062c131819d04e6)) (q (ReplayFast.packedGroup 6 0x2fc3838d06819b033405f87071a29033604a8e21019a027c1608271005209b41399257248a075437c87510e0e02fc0c28d1a8ea3044c26080e88e0f033404f82c10e0e09c20c2c0bf1a4212ec686806b03091be60ea80950df11c8e28090748df338848af917b019a027c1608271005209b41399257248a1c6c38386f88e37044c387c4c301d11c1e08586148df302fc0c28d1a8c2b00a41d4c021010d061605f8d0d1a3a342c67f82bb008e11fc0798181a31e02aa066c68f0d0e0334710929503aa37f46e18dd51c02465430b85ff1bf61eb42f181851895033636d87230199057e0c081f6819b185471092950d0e02fc34785ff019a34546fe8dc31bf63804037810b0bc6185c1d487ac819b1a1c710868f0bfe185494a869302be0cac19d80cd1b9235b470c91a906062f5a066c6151c424a54349868702be0cac06690af22e6130c19d86f90e0e1a1c34785ff0e1e373c30b8be51b820e3c612470f860635ac6ba877f25d11be619d86db0df231145ea86170e1e373a37cc33b22be45ec383870f1b9e372c37c8d8e8e1f45ec10483031ad635846b78d750efe178c07e92828e0f1a1c34785ff17b22f5c30b8dcf0bae384230ace21252a1a4c343815f06561b6c6ea8ddb1b72358c18187230c291956028808a8c2b377c67a86db0d1e1a1c3688dd90bfe1fec5eb8c0518323054309c3390aaa154c37886150c2241c20afce21252a057c8b944038c2642921d4cc4b030629c40c0c7ed010d057e71081810caa057c1d443f18c2e33da1d4c1811c42195425880dd00e2033485786db0d1e1a1c3689195098645ec2ff83f11bfa33ec6e48e090806386419d85e301aa310c3a1874510c221441d487f107ee103404743f18d0e388434790af030219548ca85ff22f6130c25880dd019a1c1c6e18dfb07e238041d385e301aa185c3a287ad189621440c187f114e20fdc20691888e0f45ec25880dd0db60cec3878707188a185c6d180fd01aa1d0c43087650f264a9c0c6470fa4d64682383c33b0d0e1a3c2ff917b09621c1c30b820d189621843a180d501fa363c2f18d988e0f12c406e80711b9e368c10480fd01aa1d0c43087650f260984133827308ba433c0c480050236464c6ad8d4500b244b237cc0fd249a083232ac0bf0d1e1a1c6868d151a36348419d8617232a17fc9748d1888f311e40ae46138fda2dfa0afc07102be11e600f8b7e8807385407e8d9a87e337fc07e8d96832f02fc68480fd1a390606857819707e245cc05f8d0f1bb6377c25d8db900d601c406686db0806035484381811bb9100e05f8d0f1bbe12ec6dc806b021601c43a288510fe235a41d387fb07ee1034044801f02bd0fc60cb90af22e636446ed8ddf097636e403580cd07e2035407e84c31bb90fc66ef84bb1b7201ac05f8d0f02161d1442887f11ad2130c1d387fb1bba0fdc206840f1bae024602b8090832f02fc687810b00e20b1c268818781d200b40af418181e634cc0b2c0512259033606682b7056a370a066c7bd1ba902fe0b28187017e0b3c1b7831b019a060489c91af09921c3a0c0c0cd0f0a02fa066c0bf02ca06040bf80cd013a0b3c039912906d61b8c373836f061e306a0c0c0cd02ca02fc167836f0636491c89c870f032e22ca066c0bf248e37344ad40bf8db603340508655019a02842018187018a033c0b280bf0db635ec6bf83f11afa0b2c1b5836f04e20dc41808037030211e21f8c403017e35ec36d80cd218e361c22b818701a20314067816509fa019c347868707e200942ff91a322922a348bb91470e2e1be420d8d8a87e3059416992c2819b059436d80cd013a066c0198de10806059405f84fd25de479c61c436190861d420cbc187017e13f48a98617237503362018187018a033c0b280bf00ce35ec6bf80cd013e1c2c165827104e60dac1b782011341033605f8d89030e05944ad8d7d05a60dbc18080cd0f1a197432c8829098a133c2e787f51b164b3c6c3418782ca061c1f88361032e1c1c0bf419782ca061c1f88361059e0dbc18d830106d60dc492380a10db644e430991290336065c387819d022e132c41d82b90049184e0c3816507e2212c1b043f182ca03d407c83f12316301a1b0c18701421b6c2018361033600d423c80e70962132c61b8b8a86c3061c20186db218e059405f80670d1e1a1c6bd8d871afe0abc30980250bfe12f42f1928711a2476a0c3c165017e13f436d8361248e0b3c1b5836f06e20c0418d81870e364b241f8809d2252066c603819d022e44e4469883b0c2e00920c3c16506c20b3c1b7831b061e0dac92380730dce1b8c0c38757013a44a45b8817f18370e7c0f790a296e31b6c3ab809d0336045c894819d02ca0dbc180836b06e244e4387883b057222ce26880248eaf47bc4ad418782ca0d84167836f061e0dac03980670dce1b6c3718b71013a44a40cd91e3022e065c1cf81ef01d212c43ab80d5012e02640c3475782ca0b3c1b7830f0602019c3a288510eae22cc6a8815291670594167836f061e02fc90c41978db602740cd8117006644a40ce8165059e0dbc18d830106d60dc4923807300ce44e43878197107603742588097226a03544598d6096e305941b0884b859e0dbc18780bf1b010d860b286930d0e0d841f888e5180e191691a926506fe0c9a1f8c0f701ea059405f92111aed0d860b286db0d26) (q (ReplayFast.packedGroup 6 0x341c85780730216234c6c58419041a0fc46bb420d80da074407e92cc81130834066808905aa378c05f8d150212491c6ea8dfd00e61b9c3728707010e36b4150805300a21fb402b82751aa634ec22f8df885ab02fc19e8d14841b0224066807305aa0834201445b8a9a1b1a106c08905aa04242ed833b019a491c22d8be103aa42bc03986e70dc61b941b883970e0e023c04382a10042007c02980510fda1fec0ae85e5060249ec3e987d10f9a20a442188610ed61ffc3ca820d1bce355469f8da70346286a106c1d50db6118484388d1041a4a4c957420d841a37ac6db82050de11796039868f0d0e1b8c19982510d8e11042fa415d80e60c4c0ae42d588b602240668dcd017e344436d82d51a41176e04480cd248e116c03980bf1a1e04246ed8dd10dce1b9438380870542014c02887ed00ae353c6998da71bae117e25681a30902287a1f8d12307e10cf61f8805106790fc608782c3248e1b9c372877f00e601545bf433d821e4572044c0cd08b602246e6833c81131b8c373845b0736033492380891bce366c6ed8373067630a46128dcd0c863862044c6e30dce116c1cd80cd00e617943fd85db021a022419d884b1076033422d86e30dce0e6c2f287fb0bb6022419d884b07e2026c2f2833b1096043492380730dce1b6c34786e52106022c2e2845f054202f4275857888bf084411d43f18dce491c37282a506761a3c34390830bea171422f83f10dce1b941528deb1b46369c5a9445f842208e2044c10d0dc61b9c1cd924717c201cc6e88ddf1b220dcc044843f0caa364467a86e70db61b440e386131a6502269238dd11b220dcc07d84bb03aa42bc36d8dd900da03543a0885f0eea117c04d80890af1117e03686e70db6071c88d845e91a312cc25d8e1e8bb7033422d86e30dce0e6c2f292470ff6176c19d884b22ba1b6c459c0dd0afd212e36d86e500a601443f680571a9212b451d8a3d08ba28e23fdcdcd0199179692380bf1a2237342f2445b8ff6033405f845b1a291fee3fd80bf1a36116c06647fb8ff6033422d80bf1a4202fc92392971a1d1fee06682c323dd1fc605f8d0f032e347468c82b7096601b41d3841923011dfe15382e48ecb133c678445b8dce057c08582c3248e01cc37282e522460a9a0afc055219503360af80cd25de4a5405f87fb1a0d03360af8d7b00d6362404c80cd1b064bc46bf84fd1aee07441b980fb25de4a546c6809f0976441c139864108b609ba330c09f20dd057e0af80cd25de0cf670086691bc50ce6166866084c301bc02a808a82bf033436d92ef0672421c0af8de7229e38620afc0cd25de0ce436d908704c21fc40af42d5a10e22ca0c2c18506aa2fda0afc0cd25de0ce416a884b0db6421c13088b3021201bc0af4261a5e2075404a8deb1b9e387c03584b301fe03543a188610eca1e4c13080bf0ff63482130c0bf1a4204240ea80951bbe4984104826104e609dc6a2918d171e06743bf8d5a85ab1b6c84392f103aa025419e82d50fe31fc4459806f02ca1c1c084806f013e1b9c37289168aa715542a9907085ab02540ea92f1067a1b6c84382d5238e1b6c84388b30e0e01bc25d837103aa02540b2806b0cd6350c4688db2916702fc8b142d585aa02fc34786871a2230e4924806f0212246c0748cf70df313342ff433d86e21b6c84380bf1a4237ac6e78e1f02121c1c25980ff1b6e22cc19e8d4504e609d48c68ddf03e61be42bd47fb821201bc04f87070ff6021a48bc2a9075209ba468c27b01e2441a459cdb701e209ec19e47f1813e02fc68881090e0e1fc43fdc02100a248ac13747f1817e4274688433d9b9e01ac8834339819a4bbc97881d5012a1b6c19c8dc91bce366c1b980fb067a15fc25887fa867b379c6cd83731c321b8c373839b1bb60cec612864318510ce606692ef0db60ce419e87f11b4615fc26191ce8fe34bc436d87f10afe373c26191c68fe303ec1b981d5012a1b6c3f884bb0afe1fee035809f01ce09b413991068fe30dcc0ea80950db61be42bf40898b020404028806f03d6067405d84eb01111be6035809f01ce36bc136827321cd184e0d08a41146e291c3098a42867b4bc40ea8095017e1b6c6888dbb067a37ac3fd8051020215fc03580bf1a2201bc26184cd1bd2379437c83a70bc61d1442887f1011610341fb47fb8db644443d6c09f0dce1b948a2826c86731b8c37380cd07364bbc16a884b0bca01bc19c809b020203a426184cd0f5a0cec33888b28f5b46146ef4339819a4bbc37186e70736212c37282a5038e0ce43fd86db23f2033497786e30dce0e6c42581c706720cec37282a50f5a1b6c2bf820900d60cec97881d5012a12c426686f110c21d0c37c88b3a4d63832378c33b012a1e4c106826104ee351219cc6e70dca0a9497886db0da2377c67a8db91b2234cc03583730342117c5208a1d146e291c52185690aaa18a419c86f10bc1179605f8d211a1e342430b833b0bc9212e97886db187236ec6e89249067a37ac48b8c53188a30941ab820d10c21e1c8ca91d91bc920ee21f808a8ff7363c9638d3088bf075404a86db1ba234cc6c881a101e20dcc0f58a4314821dec22f8ae88f7b1d1c06a47ad8db630845ab837304ee34b23c2c4b323791dfe08d81888eaf0144037912c8e0f015484f46f98966035407f80fd1b25061636d8bd917aa11745e940cd819a) (ReplayFast.packedGroup 6 0xcfa2aec6d70ab9156636b8558908f1b5c83143458db20d121a1c6d906850d0636c83408df71b4c37d4265812e0992421c07122a120fe42c884c9027216440947bb90b21eea41ac859106920ce43388648e1b2144386478390a21e0a3a7c8510e9d1fe642f928a8e0b217c38247e190be1fe23efc7e10fbd1f263f087c88f6b1f843da479f8fc21e7a3b9c7e10ee51d863f08760906320cc41848259066209240ac8331029201641988048ee320cc3b84839908e20fa401c847100520de42388368e3321cc38c480d90e620e23eac7d510191fae3ea87ea9037210c40d477b90861dea384c8610e111f9643087e48f0321843c046e190de1b82434c86d0dc1219643286e0909f21ac370484990d21b82342c84f0d091c66424868480331c6400c47158e2a0062388c71100311c3638680188e131c2400c47058e0a006232ac0f500ce19524adc33b03aa0adc1af491b80d6383a38ec12100d21c72322c1cd0c89245e03990ec91a71a8490248d18dae48da457c6d3240d212e35c8b82908b027c8694269813e09a241dc07520fd20a6086907c9003044484a4471814211c2060c09b018102f604d80bc8fff01cc832424d80e60932239c0a108e511de050847684ab01cc12a425180e60942127c073049d094e039825284e3027c138426b813e09aa136c09f04d91fee04f906c84df027c13745678db6159a202c0750809023e037808e8177026c05d40b9813602e2045c06f0115065604e8194832702740c94199813a0662203c075080d102603a8408804b115c01247f1817e47223f6c3b521551f4e02b909a8fa301cc63547cf817e34823e6c0bf1a3d1e7605f8d1c8f2702fc68d478d817e34623c4c0bf1a2d1e1605f8d108eff02fc687476b817e34323b1c0bf1a111d3605f8d048e8f02fc67f4745817e341a3a1c0bf1a291d0639588610e9a050239bc6370ddd1bc60bc81e88da316cc1de4655a48601f2322c0950236067c0c44613894213da2f2c8470f39176e07b91ac88c307e423081f689fb0ac407d837305b511e6038847888cf45b43c944618e020d1c833445f81b6197a205c63b094d0ea602c8146873b16540fc43958b2a07ea1b1c07508150cf62ca857c85ab42e42be423d90521f4a0b2c2bb00d6075493d816522290836927878c830b0aec0ea833b222a0d8c0b2c78910a21f3a066c39d0dd60e52012c0870d261a1c01288e50c89009604380cd047a06140858025013e0ea49144025830a021c34380cd047a44e43478165041a465471085ff004a13f437381c702161b6c8a88d4914ca4b7453a4165810e08f40b2420d810e1a1c066823d22720b1437386db0d1e1b940e391951c4217fc01292950c2e36e46c88d331bb206842f188af14c61c6c22e84ab14ad066e3ea8800830b100c066c087058a44ca044c85f0ec5021e0c28df1010e06146f64087811223940c2817d0d261a1c19284fd010e491c36d809d0336009c019824d05a2117a043c08902fa1a4c34388e5030a0c9427e86e3010e1b9c1cb80cd067a44c4372820d05aa12ac43884ac819b02240c280cd08050fc604980f104f6011c0534185810e022404e80bf0db606140cd8027003e2dfc68d8d15067b026489481af033a44c447280bf0db6344468291d119fe3404158806903ae011419e80a70e6e21843a18785210e347219ec0bf04e609dc9018d0e830b022405f83f1011202fc19e8087030a491c5f08089019a239405f8d112366341468481d706e6478c6808167017e2394682806901321b6c894819d03ce1dec421874710890fc60668d14867b033468d418581122394349868706561b8c373808707360cba066d1e307e201bc373912d0679021e06680730112239404e86db0d261a1c043819b006643b4192838f2465021e0668089010e02fc68a83f100e6432206ac10505d1021e06680730112035408583f1010d035606682c300e6022405f8d1b030a348406a8197813a1c6a06ac0bf248e343c25d82b711ca34140348d0903a202640cb80d50e86218438480bf11ca34140348099013a1b6c8ca819b0f7e346408b81251a160e9c6808205009600620c2c0bf1a12074404c82c3248e01cc04e86db0eca234c3f885cf049e00cc0cd40cd8112027436d819b006648a436d8089013a03340cd801f004e043c47286930d0e0cac05f8185010e34520c2c6db013a066c00f8027021e44c40be84fd11ca0614043840285ab0b54233420d841a359a201c0bf1a250616087838f010e119c05f86e51a1a346c6828d0f0606117430b81851a42234c25540cd8112033405f84031a29117e6e986171bed033604480cd0807432c1f8c053013a1b9c36d8b4e867b072c89442d588ba0612106c3031b8106160c28bde819b05f427e88e5013a02fc6868d1b1a12341415d81d10606033469086171a1e0b049008270819b026403580bf058e234c68e8197096603543a288510f1203341238201041209c468740cd858e4b2a044c0cd248e02246c492950eca361c03684b9041a0b546bf8d831b0202fc6838109248e35f415b90af00e61c1c0438d79003e00ec028805704ea05746958d851aba03c424081d703010b566c18d771afe0dcc37186e707360b4405f8d0723be35fc9238d7d0dce1b946bc82a104ea29fa106c0891b12033492392950eca361c1d384b905a2360c6be82b7017e))))) (q (q (q (ReplayFast.packedGroup 6 0x88434d514f8d8220b42c451498422093a8a3ce0f069602ea8a2c4b9074e0ff493e8468a287044c27c514189760e9c2f183fca27f041414380bca26f1ab437d5135821e03a2899c4cf081144c62d485bea25f1a746b2cd6520b144b616c907aa257169c2d58c0e9b3f367c1fa51299d6e05c474e46f78dee1562891c11102063ad288ec03d08fe02a288ac431084e3e3a887c5f104a906260e9812103113486418886883fb03b401e81fd0b3213d40ce8d20a1ef01340a050ed813e0b2c07450e7859e093286ac11902423a7a869c7090e55433e03492daa193018c01c50bf8b6e42be35e869a88cf0ab416d8467246142ae156820504ea098a854c4bd0ba60fda852c2cb06cd426e4128879104620e432186190cf21bca84ac29905d7041405e42e385d6036c17147dba1b61f6a841c0b7039541fe555907d8c162a92836d06d073d41be82e86f2a0db34642d25065906221e2831c6ff0ddd3be609281929c43190c37d4e1f87ae14824b8c6950b8925be41c8dee91eb25c404c809712de37bc42087c911e9386628385189c2f152487f4e1589a2197a0d6c7730359384634386c69c1f041c05e4e0d85da1ed417c4e098ad21622703c6251ba537be3118dee9c0b141c28f4e0386aa0d0a700c6910a3d37fe2838dfd87c2147a30ec62910c6203430e4dfb87b614826fcc2ed06ae0c1a6fbc84f1072187a6f8c7c321b6483a6f7c6430c3937b60f983989bd720b42c34de98b6a00e26f3c6670de5379635290e89bc7051428f4de18b6a16cc01c4dcd8ae2373247ac095012e23d26efc2d904fd37762a38b789bb320e442749158dc219dc87448f5922a23d46ebc2ef06893756109826a9b9f02640498dce9ba7026404b8dca9ba335948744dcf89ba12426e6c0950126078c0d54dcb8b52187a6e4c2cb06dd371603587f522fe09748c3800f0485370e04d810301d136ee00f82349b730eb421c90b69b6f017405d4db380be08ea0fec11103f936c61d3842108eb0fdc23a80809b5f04443874dad834a029a6d4c04301ee10b40404da785620dcc3a4823d06bd36960788481009202aa6d1c043082a0fdc6cfc47500fd366e02880ba9b3304ac0b04d978256064a6cac63b095906562b181949b27037406d865c9b230b141724d11814e34440f44d8f83ae0c0c0a94d8b824a06bc0c94d8581e6012424380aa9b070b946c0c0e709ed35fe1c281fe9af311240474d7782260b926bac5510aed35be2c88d6d898615f26b5c035024e04a41b18d698bce17b434d4d678aa215fa6b1c5070acd0ee61dc83b70d3522e645c82429ac301742904d5d858a0dfc6a44d5b87260e343774d57898210125f2c29917c9355641f88210aad354e10192751aa322e41204d4f8882022a6a4c11305d135162cc81fe9a87214469dc033028d34e61c486ee9a6f00f4213848700fe34c691e80a89a5f007c84e4d2d8ad22122695c2c705c134a603880e89a4311ec0544d1f8572461a0fec59903f9347625b87f89a370cec0ea81889a330b1438d4d178b0a138a68ac3a307e9344e92d8035216d34468d3877698b3134462c4d0f899a0d8a686c2d32145342e26684089a130eb4683c4cd216d1cf613c873c9a0b0bbc19f4d01890e02a267fc447011933ee2eb8ef899f3130485b4cf78b0a07a2388c15521621c4267ac5670afd33ce14e829b0ddd0e0e1c186ee99e30eb485b4cef86020cc2669c03707d133463fc874b0e521fdc040800907e904fe42f813e98f7090c3c387e5078d31ae3fc913698bf16f41174c5985a6197a625c1552286062a621c3ad06c530e63778637046d30de2e78362985f1cb40404741807e1d02614c7190f55309602a909c9837175c603c3a307ed2fde260836297cb128c05e42a3899e03a214fc2a30dda0a7a5efc62b10652f66169836a902b0f6431b90d50b891a1640a868497a71d4c38e4b8b820e128405e473d808e0814053873d04c52e0e39c874f02810ece37087df06ed0ec61d983b10d352dfe02d829d094a02f25b8c07d224a1c725abc2d306d92d4e029909c969f21a4418858695d30abc53ac0f1008e09ec5314a71900a21a2194c16d0e390c86190868d065129968be83f6921f01cc4874a63812645ba0c0c0930301291e035911c948701ac8b347278da61c9a51ec0ef232528ee04c92d282c712e40b1471780da1c5a51cc1cf22b506160358184946f025c91c4a1f81f245c250ec0992525286e04c9280934301b48ec4873823647d2437c093247d21b662c8c5e8ea301d43a8486b839e4a72433c1cf24e5219625a92d090c3024c96c485f8db246c242cc6d923f9214602f8234909b1b4c87b408180ce020203ec06700f9020e033808280ff019c03f461d8daa187230fc6d50c3d186e36a861a8c331b5430c455f8dae157a2adc6d70ab5155e36b85568b7f1a7c2df4189812a0622120c06b048102ae04980aa84c7025c131418b812a062a0c7c095031d0fe603683f887ef01b41fb40a78126029a232c09908c90fd603683f487fb01b41fe43fb80da0fea0c6c0950319091e0358246848701ac121424580d609120adc06902b50556034815482af01a40ab415980d205620a9c06902a5118e04c84628153024c054448d89ba123217ec6a105f90bee35082fa85ff1a8417f42f98d420be2133c09704cd11a604c84688de71b4c379433f8db2) (ReplayFast.packedGroup 6 0x4aec39552b9834a4ae295dc09704121c2295cc0ef01512276014889d254f04dc07292a6913b01bc03a9235005201c4722889d02ce165472b489d80de01d473f860f11421b0c304860d11394ade36392b18d16146a7d1c04501de3e8a956c5c525571a5428f52a38b3a1bbc828c0e501b2128c27b50218606219a055c27b015540462cf92109a7348a41c88d389feb191c1ab91369fc71ed417f4f398d5243a2735c4351f2533d621a90208c2703dc15787f9219e1ca4002807c8b2f10742148e8c87130e2420f841b20750e2681a843120650b9e216843520910a4e1048a46805333d42108f3919ea01d47848613246a3ce467a8597017e103403a807300e2166473590351f26402c7f180f502da073c216904919de1bbc0149021055e219c979830120860dec5ab866920a100a603a802907120a4c7fa804100ea01cc80580e301b201f4394872b229a1e04173820304e60a1411790110c0a465e15a919685270a4c4284e6b886a33d2677c0e501b24a8a2cbc70119de39ac2cb80752452407c21890209cd71c0420d841f0b2e48a48114cef884201d49558cef0b2e39aa955d0350862165c8194cefa55a1bf43808075086a4aac6778866a55f075c97952ad80ea01c47c984310b2e3e42955c59b1fc533d679c807500de430420680e501b233d427b47a38f021e8a67acf3919ea039428c85070afd33d63099235092e127c67a917381ca45ca67ad08b23aa039428a8cf4a547127c27b4f39a46a164479c5281809209dc0c04f398c263ce49519280a54b00943c952a380de106420985171d1d4a0679c861300ea01bc74984250a2e3a3279cc42d0c2648d42c885171e71464e8c9920e9e7301d42198421208d3c6e42a910323113c4e18190409cd701d4039900b1cd64022784c433086a413a309d28100ea01bc71a861308663cfa309c06f00ea4a0471a80711e12103407280d9255216442cc8f4102e210ac79c88950a6e228470b92a50c2601d47898f1b03864a8c75852a9881a4842940c42125014a9e87f857ea54b009c5ac52a383422202940d23500de01c471692a31c5e4a9471c8591250238da952c16f0a462252951c5950b3238e420b8e36a543160491a529d8b62171a51ec09514794a6e8c18786a5330aec97945fda2060bfa2fcc5fd0d1217e294bc0d903fd3e7e0e78f9e9fa3145c7bfcf7f02da3f4294ac41520613e8e0d28b829db34a547d181a31db14a560d2819f1d994a4e3a981529ebb01d40388f5d02d23c6a948c6a50de54a3631d80b7095d4a2e1d38462a5132154943d10305f12e0e5c180a8a50b49ac73f52838e3e483a940c07500de106471a4475802e001c23a527d80ea01c403784191c8949ee021807f24e70f14937c7e50e5549b62b48726a4d7106c213902ca4cf18ac8d052658d760cb48d452618dfe1b1a6d1c3a31b4539ae03a807300de105c2188e6aa4af20dc17c525587460f0a733cf6b1cce05b47e1524f8e561f941e1524d8d721b1a924ce8302de38fa921c1671c7d3c5e78b816d02e63c1278bcf1702d23d5a91fc2470eb2056a91ece4702ce38da91dd06f105548e607280e300ea01cc35c92378cba17f291ac0e50af948ce32386f2a4570d5c426922786ea485e3ef887aa1070d2c8414f0ba42e436244fc16d02e63c2a44ec89f244e2272914c0e301b20ba2448c89f11220fcc44a522780ea01cc90cc5b10bf5485e407882aa423039406c84faa4171cbc3f9841b07ea002403f5209855e291a38bc7170485481e8798376a40b1a5434c8222a3b70e8c20883f494b7296c2998a6899ff0af41214c2f89c630bc405451d80a2476a018c05719fd00ae011802b006200dc82b851ca3ff133c20251fd81ba07fa22fc0dd08bd47ee1d784708ac7158c5ac51f7843609328fac1d30242056a8f9c565211947be15a8246a3db04bc0b051e3836a3be28efc1d702b5476e080808aa3b30f9c02f85caa3ab06dc77c48239072208a406c80d0f55061e0388186903b01cc127802f01d106ae40e81aaa1771c0485d4bf788a22fdc22a4a7180a60232340c54b16d119ee3118a710d0219ec890c61922421bca538c623213629c28e9c6ed23a3071c0e280590179473e2d885c4a39318d405291c7909e200c24a4a718ad2155a246c56f14e212328e2c6410b5618621efc34b0c7602dc15243cf879e0f7c01c51bd86ae0dda8ddc05d018142b635090aca36b39a47fe84151ffd46c67fb90010c2e401a8d7c639235b16c491351ab8d7246a637f86c8a02b0f6c22848b9917202027bbcf771ff20c0c80a51a58a921b2a8d1c0e10af946866908588a33f13ac2d24f119e2e3c440d08eaaa32b0bec8c9c7b510ba43a28c7c6390ddd46362a38518906f20dc3d8518b85da04ec17d518985da0bea8bcc349013602748bc5185a1b6234a8becf1503423a8a0d6c1ad0dc142b685688d2a2f7215488188d2a2f307cc0e3517788ba155a8b8cd6301c215fa872c6b721c9257e4af8d63814202746b1516f813602740e3516d807a01f26d8c8390f89037e06f80d705d11c8625c8db08ce7213c3908672a2d31b6441951538db2454a183c6ab060d437e86f8876860f0c1c874872510b9459e17790eaa2c700f403f923d10c120fe41f8876a2c30b2410c824ea2bf44940a9515d858645228adc05d0179454e314825910c646e419f5151843e)) (q (ReplayFast.packedGroup 6 0x1bea8b3c13702fa0722110c6d90d42459a109c2210426171a965c3d9239d4b260958198a58f044427d52c58e3e462295fc5b1257d48ce3569232a58314bc87e52bf8d7217d241ec83d21b60bfa2fec5fd10a94af63ed8378a57741746c352b9a1c620aa959c02304754abe16f82a8843b375c10e88d2a5530fcc7a052a78c4621a278dcf1b20b14a8e1f292a18466172a94bd0db05f544de3239136a4fb089417f522986aa217a6ecc62b0dc136366c686d50c4637626fbc69f1bed48961ad8859244a1bea908c34f073537de36a86250b5237da905c6d30d4a37428f7c62b19c947262998dd0978f18ac3118bc6a38b078c6904d39a2e634e2617c0f9185d45d62b991c89a2303bc6884a6381e2298a44dc0fb1135451e07c920aa263042404746f181ea1bc26b5c4cf1ad5058e07c81629e9b026c7a64d7f821e35fa055c04701550b9e21082e68cf7190c33d509b8c46426a680c0f31a01443e16291349b5b01146d6455f8a02157a2adc5690ab5373e3168dce9a6f03cc69b4a37856e28da884c4bb1439286e25c8a1a93430ae44d0487382e621ca437c03d10dd39ae2598e6aa12f011495c506b8c4a44c26e9c12b24b5363631191c49b130b448874d8786ae21326bec107228d2f960838be490c303b44304d7b8dfa425a427c0950db602646c490c71b0e025c6be92471af64afc6c6868f0d0e213a4bbc5690ade24e249ac5e308e9239e04a80971bad232626882cd01d1213e2f185ff11e91e7e2668db884ff09fc45d461d89ba161a249c1370a3d09fe13f879f0d42188404a80990126232442788631006438c6e784930ab6259c1df89590c3a3862464c6d312ed0a0611482808c3b09fc2a38549126a183c4b94491826e0bfa13fc6210f3e09fc04c80970922374c6f7861c916f0844126461d91ce18e44b644918c421b543508dd884ff1b543508099012e187404c8093012e41ac13f866b109e200c248479f8d42188404c80970f3e18dc4a186d51bb237bc4a3479f8f3e1a84310896b0daa376404c80971bde25b23cfc79f116e18ec464479f8c42025c049822905021e6c86d879f0d420be433f86e0a1831abc37950518586094a821c033003e08ea80fd2d5000600446cf501184220942805c6970bf5402607b84749f730e8c1fc471784ea13f219cc4cb067111d623a87169f6f08248f74fa98c4618b43158ca89edf1acc35486af19d532563068f6e9927324c64a86411931324e323864319253e9635e85b10be93e063038af89e1343042108f089ef32bdc7b7c60f1671158e09985629e9b01bc0808d0c9b3704046cd4239842608e2789c56d22113b662dc80389cd70e9423e8462908b086442249ff820645d22bdc4c90aca15ea32cc9ff142208a4500431f8bf217d418f81608caf195c073865899ff0b0c12745db83f242ec0fb448f811e023406e8023216d07f62b7848e80cb178c67f40298bb60194210806f005201c40fe806525521064723489b834a3c4a0fec59103f9224639c8783045d07f601481fd00e201bc93e8e468a4f06c405d40299cd6176c01488911136149a450c5950a9d226e2068169113601bc2a785950b223962293c5db0a4e226e2a492348a4f176c20685270a9d2246950802902ce226c293c5db0a5e0194206807500e6152444a88911142149c2fc863f11461bcc82f90e89cd710640324d219a42163a67ac5911ae922762b281989107073c07d90ce9103167437747dd860242923a0d0ff0aed176e9538028871320c43ee429b826e14820fec42100cb0a6c44e807503fa019420680e501b210cc95990328537227403a81fd00ca10341c48599242107f6032889d00ea1d044408cf511020194014889d03fa01d4037878d081a039406c801b05363c2444184f5228e168a0fece6b081a01d47848f4d086a05a407280d900ea01cc8058ed90bb60e0439591a703f93d7687f90809e9b10d477e4e6b80ea01c47354881881a00a444e806520222202789c27b014d22063a0888102d23c4c1c08595252d3c4e440807500e610cc804901f20820abc07b92ae910301d403888809def0b641bc4ed981ee01d403980711f26402c82182af255d220e20680751e1233bc1734741871e48a214dcf0909420b9a147c1bf0ddd0196014889d00ca04dc7ae888280cb227403a807100ca0a3c3a0829b039e22062198f9085372274014817300ea01cc038888120123e4480f829b0bb5220644e802902e603d401f807500e601c427081e90ef21cb43a78ed90bb622047b74ed980ea01c47bc8881823205023a0c89d08660a3c032889d005201d40398071206640247c8811924520dc41bf8f1324450a6e08c81730e810a3e032802900ea009c0ce819f051e064c7dd428f88662272032c0e300ea01c403281cf03a23e047c4828f06f60daa147c075113a00a40b9806f0f1a04dc20692a921160a3c82881cb1101019620680e501b213ec44e802902e603d401f80650ef21cb403e40658b022274014817301ea01d401381e9033a01940c98ed8851f01d4014889d00ca0694206828f19de10b477b428f80ea01bc3c6908a80cb067406c801b0176128424c806500ea01bc3c680d9003602ec2508137081a4a8c290406581b2067400d80b9033e05cc07a803f00ea01cc0388065004e0a3c14d81931f723e947d68fb71f523d341d292750232) (q (ReplayFast.packedGroup 6 0x30ce2b4856f18654fa612b8d04a7cf1bac0e553df81424f7a9f2c35506814f8e160826ca45f1bbc91781c6a7c3096419f4d01809234026ddc0331b754f7e1d78038a7bb11dc2d983af0b953c7e9ec8f1f1c7205b478653db823205529ecce5b1c9205cc7b04e5b82ce05a472d53d7859609c25e6cbcd1695098e30b8262a7ab353404353d3877611c29e8d25b064d4f3e283933e8e3f1c7c17c539b9ede4e6a6fcc6b11bf14f3662a835118394f2e1aa8376a79311b425353c788263a529ddc50f03224ece9a885669e6f4ecc79b53b18d164c7293fc6bd27821a6a5e8d3b127752b1e1aa8bd08a7b2b1c93f8ab08a6f14f429b53c5864e4f0e097869a979b2e7412c8bcca7830bcc9e04cbf80e6038c65f4b8b80ba2e2a9e0c2f500712b1e1ab835b158d4efe01488c6a77b0b44127505f8d4a417a309c06b0c254eee613835b17cd4ee60c88566989b31443278c4ca76f415c01c81430a354ed605b84aaa7674ecc7c549bd86a226f29d9c1691d15407e036901ea7630d5c1aa8bda8f771eec43b53ab8d764eaa9d7c12702521a6a9c9c6a527254eb635c85faa7570bd419153a986aa44da9d3c56b25c932fe038836b06411a9e3538cbea74b138426e8c7ea747133422953a1a2020f5c2758b690a4214249d086e904be129a9d0c5a50376097c254503fa03640ec335903ea73f14249cec3d10a314e6e3568cbca733036c1b6539782a23e129cac6bd0bed435e28090d68ab3156443153938d5e1ac45fe5391a42e1bea9c7c6b908b71bf422d46f78d5e140437b86f2a33f1bf42a6919e89df13bc27380e8a71b27c429d8cb4a71714cc9c4c54113c14e1e176938725e9472609b851aa0d71a748e44837845220dc83553878a5e146c09b90ea9db316dc76c538587a2147a9c1d2130a55495e92b906aa7030efc290537f83ca0eca9bec4b32275486e90d84e2a6f715643d55327a64e03a2982c3570c864c12408c2fb102214aa9bcc6af0a021bdc3d75377960a15ac58f537584522a4a8a7c17d038931a62b48535229e31a29b9c4dd1a414d2616c9348a6e320cc9b7c7d91ded48ee29a86af0c8648ec2c4536d8d5e41ba9b5c5a90c352e263118b88a6d31b5c36a8ccca6cf183454053658212072a3edc7db05f51d7e881875e89db1394276482390461862151c07505452086280882111a14d8e1dc8362a6c30b448fb505fa1d2417c37d535f83ca267a785cf0b0b0d41ce8398c68a4171a74905535d85b22b829adc4c91a794d6625f8d3c8ce70b643394559a1c615626e8cdd100ba0722966c64325994d5e5d98566a6ab0b6457153538da61b546765351899211ca9a7c2d104994d3617690eaa69716c42e4534983ca0de2857c6d525e937460e281c9020602f266bc5b1215d217636a8cd68cff21743da82f90cfe19f46e853478c0e2cb29a2c13703b2072a9a1c6a50d561a9c60c5341a4b60c8286cc50121b14cfe2a78518976713242be49a98a321ba44b849a7934e26a429d8bb2934f150429989a6a67b2a7c82d8982a677183c54d4c8b82a23e5a29ec5410a6614f44e5454381ae07fc8b745378a6e14ec2a18c8a8a6f273429b89dea67303748ad461d8ade1872875c6a121d5278e4f1845d13a1274e2b7856913a524560e281c9020607fa42ec85d12292fb62b7856917d94b7e96f84aca66f041c27d533589ba15bc5a7533387c24cc61d78472a65f117433d532d8daa1a845a74deb9bd631a2995c6af0c861bca981c53f26052e463118b9096e7188c5b953298a664b84948532783de0e6a992c68b0a221b1a837d06f10c5489e91386faa647214c82e93218c864a4293ec13724f94c7e124931d8bf617dc98dc4cf216d4b2e31b92caa6334b341ab9226a62f190c35886f2a62b30042b58beea50f4a1c43a53138c6e0f848e74cd78da61b5c66b52f58d564bd25c8c62f172146860ef91a09023440c40848219042204c86c5311875e11da5b9c62d0c5e2dca839c8131041328636b9072971318bc3158b888cef328433b867f23294c3e02c80b8a61b0f84962c6370b8906a60ef81a8a52f08a45444d65827607749624ccb89361482664c6bd0b721a6a652cca5199215b45354ca58ad215c45334ca18d3a328264fc69d1aca304a249c4930ad215bc64f483585da46522dfc69d1ba1124e652856b19951246881849085fb436c41a82fd092616fa650d2f5109219f494b4493877e124a5e1cbc30ae228b2514ca290ade15c452a4ba9826e43fa514cca10ae629a2512ca25175215cc5144a258ade15c4512530b8a0e4c26031805f0a3d38363508e0ca6030b5c9804a7f845229fa983c103017137a617686b50e310f962e685c707ca37a2982d22725994c0e0f28d20a5131af41935059a5124162980c1d906f14bee11482ed05f13f8e7f186e085c3044c1704e0d9c1a1b8297cc05b01754bde0f183b2906f20dc17e52c586ae4b1297ac6a11ba14bc61da84c708e54a261769288a5df125c25f851925d714242838c3ca5d30e3c84e8402a5cf12fc27d45fd8bfa43a2972c6af0e4d4b868328586a5bf30f425f84aea5bb0f8c6f152db868e418a96cc125028d4b5634e869f1791472635491c8a5a70b0413852d1806600d413880e718790e261c483789bd71b046f54dd782fa375a276c4ed01d14b3e37e86eea41b48348744dcb8c4a372a966c6b106ae) (ReplayFast.packedGroup 6 0x2f5e7648f10938f2f8c6278351183126f65f1835706aa2f5a4dbc9af137a271a4d7c9af136d3d5e7ea8e5102e23d5a5e8cbd11edd3c0e0b8817702f23c0a75fc0f523813aee75d827904ea3afa75dcebb04ee3d927bfcf7f1cf93d0ea618f4309023ad2a61c48708fa3aca0acc1cf0a46056251bd19b146d458e07691629363133c1b149af935e26c2502ca0529852b8e1ad9064940b2b8c0f281df14092b8e57181dd141d530e4c9898903c625f2563c13103252a660868f1294ff0d5c5634589953229fc572438983ca0e242c454c182160242a5fc10b011d52f636a906aa97715bc9b949558c6e255233bc13b0ced52e61ed8971231925561f093fe927b151c6fd493b92aa24f42b4893a92ab15ac2b78954a5ef1afc19b48238a8e146a2abc45d0c4e208c2ab517d8136027c37486eb054d3c8e13c82771e45257e2b5895ea25b18ec83c4f9d8d1a1a5c2fa49758c4625d278ac62f22593c3e2b892f69dab00f453147db85de1f6a72fd17d1e1d38a676a8f9d03463c52713c639217538967138e5f1c4a09d47144e5f84ee09e472f51c58ae24712805c68d201552de75185bd1d5d39ee1ad87269cdf06840f44e5d86ae39ea713ce271cba09ec73743e58c6e0f92a5ac037006a0bdaa59c3e12556352aa58c6d50c4e15cc4195327806a14340c985669b2b0d2c99343d187a211b46ca52a18c720f9c95054af854e041405d54ad8b6a08c46a554ab8daa188c2df539186aa4e449e554a98ae220caa53c9f309ba276a0abc11902ad4a5e94b8b2aa64f5024993545f8932041ca2f54a58e5201f2a51c4a11b6d52860eb93daa93f03e48a349ad935a08a44fc542d809a50b2a4ec6bd0655526e17782590689526636c907aa78b0c9c9e2925aa92f3be42b34cd38042334aa4ac0590072050c06054938c72171aa48c10903f1501e1f085188f471344a03422d81ee0ab4102804104ea0b6c3d1822ca91f1bb40e3548da4f249d2a45c6db0ddd4e0e35793830f5d4fe602893f8a913016c7075487a7aa0ebc043548380c214628bbc35b05e20cfa7d0c50122ed3b26a418fa11d91521631b85cca90706947644c79a04e175c7fd4c23857609121dec46d07792f8e63c8c2306b62f8a49ac4bd126949ce02183a5090249cca40c0ed010151fe0e880fd0e9551f62608408a8f7008c0454a65897a299276bceaf1d4a3ac425e820314cb0e8c2088a649d933b5c0cf8ec89f43068c7d05477a8ee2ce43008b3ea8f32ce45558229152151de3058607166951d6023827b112202aa924c04100fd1e9e0f5877b0f4d39e6924817902da3e1271ece3d02f205b47bd4e3d9c7a05bc73c547384a6093c18a821aa8e300f4053546f824205529d7d3af028d51b6090818aa8d70d240e35469a2a209aaa33c4c90aca47eaa32c1cf02da5052a31c5910a36142c92d5455892e5152a30c551033149e693c82daa8bf12fc27b545d87d200d40a3545b8a461512a2cc3a709720fdaa2bc03d00fd272e29189caa8ab12fc9985453961202945465451812e02547634467840a09d42334d47839e351c0a9544f812e0ab413a9106a89b3ffc18190269af304346bc544b80aa08ec11a86390b89512637e85a499ef03f467b544784320b241265445916e015406d909ca42b042c90a5443821207faa20c01f011550fe26383b506c500460088017148d345e20b8d16a87b0ebc9a8543b85a2094aa1cc52f20b120fe41f87aea86f190c9489317181950d682b8518a867018c9ef4de7905a21d46f38586a0130abc8044b0b8c4618b458550df8d62437c42652b580ce4ad29f9c03f0236067c07a818b27e601fa8edc4b50a46476a387c10d00de1c3aa18c4b9074e0fd2a17c4371a110e1e095889c86fb0e1c1be86eea85b0e8c20883c2a85713742c5541ba8361f62a14d005060640a2a13c0f70101464e3549192a84b04dc70254238fce0f12a10c6af21be22ba246c62d0919507e90b93caa83b0464282852aa05740ac2f19026a8371f04a0b5419830623428cac2ed2329505e1778340a32b15048ca541581ea079c8e6807ea1a7434c040541380ea01cc03886bd27da1a5c19553ad8b6201d403993aca82318e495585caa81f17c49de489b808a226aa06c0b71b294dae312936aa54718ec9514d4b8c6e352a055c0f1015536b60778dac9b9f15bc6e753cd8c724f32629c6d318a54b5635092d4a4cf1a7c933516580d245926d3c1d11b4d29962f18a6500c9451e213804300fd367e3c5872f00fa001c121486b82da451c20d90b110d600540028d9ea817015487d52bda57a483a832c58720ca1ebaa04c2df05ba03a2789c05301151dbe789876f241d465609d9194a80f0b1c89a47db8fb64f2aa02c6230c5a32ba79acf351d0605a47c252af815a4abaa01c057011950061aa9226a7ff026c05084aca78f0b9c9e38e90a7fb0bbc1aa871ea7f71a2c3468134a7f3040405e53f78b660f542e253f5a272021a9f9d14b0e554e6e352939aa7e317bc34d53ef869207cc0e549af86aa26ba9f6c6bd0bf54fae23b8086a79b16d411885c68427084c1384f6fa79a31f2353cf6f0d4d4f962b78a9ca4872a8422e8a9c84fb096413e4f179e2e39449218e30901b203430d51e7a3ce1e126f5c2ef27c90d0e12b817d0685314e36c86d518a531062b48dea986b0f54284851e986730cc620856b1869)))) (q (q (ReplayFast.packedGroup 6 0xaf475c865d1d4a0af4a9fc4d11d7154f692d8e9ca1ab12dc25e84bb1d6a3ac475980a10ea119560b681cf022e001486a94f90ca921960eb872d00d25494a7a8ea70e5244f40a4800d002a1fe415d82b11d4a3aa4a9e8e2322c2173c2f888651d6154f610c8159288d3c460eb80692a4a05b4004953f0e521cb489e875302a6003400a953d1d721d9475884b510ca53d42e78f10aa7f54943aec43300fd00260eb80692a4a000c00480050082054c751875d22d645743fb85cf10ca3ac42f88eb92a7b12dc15f9186aa773ab4a75c1d71d3a0754a755539899e0b1c8b894feaa6f03d40bc807eaa6b1e3c8a687f70e520fdc004808284c70ae41315533821a023aa98c2ab056653fc754552f84ba3edaa96c16f1d6d549607c80fd2a4954ae2078d14983710342238c1b1d5d54a68a88270aa4f03ec07b95259d420574711552181ee49d2a8ed4cd1d59544e1728ea8aa1f0edc28f54db897a12dc25d8eb11d6a3acca46c43d0fd91fee7118ead06e60ac407a88b71d46523413982750ff63a9aa1dd447012e3a9a859c28305c9427e03a917101d20b14a8d509181f24ad27dcc5f113613d0e15c8eb9055a3aa4117950e818f031c2e7943a818f031c7a18ea9103e42447514f43855a185263dc219288e533c0ac4615a88e3a9a0acc10b0586093c84e8e9d004600ec02a8057296e05647578eb5084a042c0478c7b08823ac425a83a30c2a1fbc3f283c508f64d447a14c7b9d6a544c225415980ae3abc2e7815d1d42042c1808d791d6e10a40b7808f087e3ac4291815921663ee21f5c4b3074a11920aed51d1d6231eca6d8eb707d63ad44388eab0e0e427ca5b8021003e057474e85232a42093c9de82c32a47546c75c5521a6962c52a8ecc7b00de04248b884cd01d20b44a8e8eb8a10b10fca3d9084aa3f199c75a551da5fe546e3348ea8aa330c0c48d878f0fee148c7dc4c7b821231ec75c86691d52057c047909d1d46015ca6d8eb70cce3b5ca8bc43f1d6931ee75281092a2e3aa463d8eb1011e10fc7ea4c7ba9b63adc1f58eb510e23abc1d1841d0bae0abc084909d0e0e00ec75194b7040631eaa6dcd7929b63ad2a8bc2c70212537c1745511881a10b420283ad1d5d48fe1618ea905a247d63348eb894730b0c75482d129b9091e0eb8069060628e48c391bf23ae004c1234a39801a003c91f475985560b0c1628ea51d5a082418182470eb247d23c0d50b03d917be0e781d11d3a0c6c756422f81ba036c06b822f1c460434a7f94d91d6908be10282250be23ac42e780eb01ba010421080810e421ca43958eb30bde1e047548275045e52dc33883af1d6a125c23945ef82263ad42f784b5096e3ac42f88eb88bdf043c75081131d6a03ac06e8753227a01042e780971a4e5444758841b10ca535c00a872f0ef628e406782b705723ab475c85e90bde545c74e816d02a60c045ab857d06e216040f65517863605849e1c12d278528e60338a390ff23a740e681d11d3e3ab418d8d98aa23044c75a80410866535c2e78729229a544475295138be25352a88c205056a090aa87c1131d6a5444075810b1c46044c75a810f1d42543c75280db2a2e3ac4a89824eaa2f043c750810b1c4605b40e7809700ce044c75a80eb08364924394872d0ff253d415c8ead2a2b316475c5513806e03741b15511896612d4759943f1d61543e04b816d039e0ad46a98a3925320c0425b8eab1d5a3ae4a86c37f16ad542e0b694d0aa1344f4a6687ff0fa23ac42e7842107f5541e25b8eb4aa0b3aac8aa8ea2aa07043475a810b29b1540641d8eb4a9ff01bc08580e8a9fb3a9c14182e2a9f7106c20f8eb50b223adaa7cc19d032553de0e882b10ff153d604b82b7230d53ce25a84b3096e3ac47598eb901421e8c8e08ea8a98b1314a6254f1a246043c25a8ea923823ac21dac3b5107543261d890c8a9df01cc693927500fa3a8c01d8211008600e41d88eaea9db3aac1898e9c8c2b0fdc85485cf0bae3ae47528615277953ae6e98e9ea9d335d473554e78cd63aa290ac1092246388ca69804129ad42460208720946f0864108829f1d6a12d4036827321223a8407e9215068e0a9c37481cb146e0dfc75554d182c23a7251bc2191d4e025c10080331d5a0e64a6882b70326492c51b8e9ea9cb12dc75c52158432084490a829ea9c73a9c7518ea9053e09d454554e1a16e037404554df871e3aaaa6ec66b1d71536e84894d98ce23aa2a6bc0f90101424675594d5058e042484854d58cce3ae21f5c10907d6134c29794d50896023aa6ac057213d534e20d8417081e388c75b87d31d5d53460eb81d51d3a3a7c1898d98a99f0c4c75552eb89924baaa66c30f1d55532e1d383a51d623abca64c43b01210a4e04b8292a98f429475354c58b2215f2a61c0ff057a106c49a52f3a8aa3aba387c4b9096a3acc75a80a10e1d3dbe2b290c68bcf3ad42e782af117245c403b82d71a4e4bf425a84b71d623ae403a91c11d4204546868ead20423a742f387ec9173000c00788b89847026425992fc8bcf0ffc8b885e70b9e01d47b783011846453439480810076496c097927ea38313342be85991fab19c475a4f6f82c247b40968d689ecb3a7489492f29e2345847534c4f8bc60e8c25e83fc8f4f37c4a0b44fd89fa0dcc0e887a698330d2c05681ca97c72f8c748841b20952f8e20784151d31) (ReplayFast.packedGroup 6 0x448c71190211d41063e3a48eb9026a3a940328e9d03a608bc08b80e705a60b347568ea7067608346b3818e8e93546c3a480e7029a3ac409a8ea50bc6019474e81d3022e0b041628ea71d5a1d6419d83030a4626843b48eb70f0e54948a58eb519ea063a3a4c2672a36019474e81351d4a1da475583031d5a1d248fa4769829a3ac425e80651d3a074c1178095026a3a942f18a428e93053475884bd026a3a942f180651d3a074c04a822f0602290c133c027005a551a09ac0330ed204d4a938cff1d5104d60be8769026a00cc3a482c9059e0b0c7538ead1d52099c11e47498ed2551209ac14d1d620194013802d006612c425e8eb905a2095407482f5026a143c4594395a99a093211ec14d1d62019474e809503a6045c11791bf0a463adc0348749047a492c8a58d1b0676256c0ce8da706e20e54750476980ca05340be876905a217a401a801f004e00b40198d2709a215fc287927f04991da69fd8f9d0bea1a5409a474189823ad2188c131026617ca0a6c7691c46443c2e783110602019474e822f006a20ec75283031d5a3aac3a080c5039e053475084cd0702429475382090486453439494fa8e83019474e831110763a9475583031d5a1d0488785cf060208bc51c8d891d5247d61bf836c9b131da47118741221e173c11780352a4e47d426790b7081a22e497e4a39858a0b2c7548ea72a4e0a4a41dd10f06220c0401985f1122e548a3b4c3110602019474e803310763ab41818ea50ed2093421f8a391d6920ee3b4910f004e00b4200950301d20b4c16295228ed300d400f94e08e831d043b48eac8e831d0471183110602019474e803500660c0c752824d147254023b4c7411c4612c401a8027005a540c07482d31d7220eca83474189620c4418080651d3a009c01680330e8244a40b694db1d423ae46c48ea506063ab416994f101d11d063a080c9096200d4a7d474180ee12c4188830100ca3a740138729229a1d0475a84b729e63ae43b48ea50606533c7568eab2a1a04523a0c035096242dc188843d1b1e3aa4a6a84f10e815356394914d0962443ca678ea50be247d2a67d10f0b9e0c440328e9d004e0c0c8cb8ead21da3a9a6c7c0651d3a009c0168d8ea21f00d46874d8f9a32044c75692ff06063a92188c4cd06211d7626794d4862300d485b8065081a1d74858872f221e388c6c78ea506223aa4a679129087253966d48eaea99f549c0424fb9887a10dc89492691d5d1da625b8fb91d710c46019831105861da26c7d10f1c461d74858872f0eb60974206822f213e363c75480c90621443e21f8eb50ce23aa4188953929c9363e206822f1b1e020284fd4271b1f001c120475d80ca3a7401a8d271b1e3ab43ae80d1039e074c7508e9f026204cc1b1910f1ad2448c84f8eb8a21f0c4475480351a4e0d8c6b494dc8ebb363c75680651d3a045c013802d02a61d74711912902da10f47508eb5221e53626c7c0651d3a045c01381d702a61d74711912902da10f47508eb529e60c44a6c4c379172290a3aec15d088254b4750431180ca3a74034822f022e00d43ae82c705860b141608eb91d4a3ab475381d7012e0c448c395251d6a42dc21e85d51f6e097421f875b1c4644a46c7475d80ca3a741178117004e00b4074875129fe03ac0878eb51c463a840b681cf02a6459485880030e5e1d723b4d0d51d7217c41274311a3ae30dc7db426786020942106c76723ae0824181824080cb00d40328eb9041a552c18880651d720b447528267059a3a9c3b4891a84cf0c440328eb905a23a94035812b1d3e0b4c75682cd1d4e0cec1638ea92a4e533c0738095045e045c01a878723ae452caa89186841b0c440328eb905a23a941668ea704120b1c754952705a63ab4073812b1d3e04bc096822f1a4e173c6b48eb12aa608341214065862219a475482c105863a9c75282670f0e01942e7919680cb099c3c383110cd23aa41618ea505823a9c104954d00ca3ac2aa6c31101ce00d41b1426782563a7c18886691d520b1475682c11d4e0cec1618ea50412533c073822f022e00d48cd914b04ce063c30b954ea9f7021420690b6a99f0c4407380db02563a7c1178027005a03140e681d51d423ab4686815d221e0b3c75c8e231d523a9484f8eb1126a530c20694fb09f63ad26aeceb30b9e50fa3dec55118791da618091ca89db3574755431189da3ab47558311239513b627684d10f7a1da4276954902563a7ca678ea5025e04b40198d272a9a173c6b48eb10f2a554e0ea822f022e00d419d82932aa3063c25c954f8aa230f4759554d8cbe13b2aa5c9b11d611ef6276812b1d3e075404a822f299e3a9403595490f7a12c43c580330cbe173c8cb8794aa93009c01680eb2a4a03a42628eb489db009c01684ed2a8f03aca9280e92a83130c75a479584e23a9a276ceb902563a7c0ea94cf1d4a01ac04a822f022e00d401982711d4e082419d879504ce185c75984ed0f7a1da40c7855104bd13b601a8027005a12c425b84bd08e63ad475884ed19f11e5604a822f022e1e548cd87692496063c25e84bb0aa23ac48638eb2a99f533caa045f38bd617cc34d55458066093a7dcc0351f715506019824c845f55041558033049a55041178eb9057e5472117c4d12a820aac013802d006603a41388ea7056e3ab4127822f2a09550e12793f18bd24fc2aa0c2ab1d4a)) (q (ReplayFast.packedGroup 6 0xb1c75c85d505823a9c8cb914d0e521e2c85895251d6a03140a980050106103421687971d5d05661618394829b10848544133a2e21d44a8d40659d42388c0b6806502663aa427680c901a601cc7528eab01c603641818d531d460b9414b8d3880cb45c40328135858e1c6a099c16d0192034400880731d4a219c810802906023ab40428b570e5e0dc43bd87810b0204ca032cea11c463aa4032816d0192034425881351d4a0534756837302b20c0409985810b22351c0f68eb70cbe00143bc85f10e5a3ac4210953682b3388c032816d0ff505367508e23026a3a9425880650afa3a84711816d0b22418475b8c590be23ac421089ca826b05b406480d101a60044433902106023ab45ab8371026616043c08c590ef6173c6cf4133896215f2032c2d105a63a948108eac802300b4013803500ca3a740a68eb1026a3a7c00884b1097a12e425a8eb91d663ad42b28471210e15ec75084ef09d60b4416382d31d4a3aa475695332042388a008c1351d3e019474e822f022e009c016816302b2004475c823d09a203a40998eb52246065c0868ea11d52388c0b68882826704cc0ad8ea08267053475881331d4a534c016802700223ae43d18ea902ba388c80485cf00ca3a74117806902c60564133823d19a2091e0eb820d98b23ab20adc159047a099c0b181331d4a053475880651d3a01a41178117003e073c43590cf230e388c0b7917f041900460ac826702c604d474f814d1d62019474e801f004e004475481971d6a056c750886b2196388a0adc15900223aa40b180651d3a04cc7528267045e053475885e308bd00460a68eb102663a942f1815904ce058c0328e9d045e009c0168011039e3a840ae8daf1c46530c75a415982c604cc752814d1d62019474e822f02b2056c12a8eb90bc6091c75682c505963aa4753866b232e3ad43c787f72282313c75990811d5d056e073816302663a940a68eb100ca3a7408b80c52a4a549c75a8ea91b1e0b1c160815b1d723a9c3ad85e32a5d09560b181331d4a019474e822f022e0b4c1668ead1d4e075c181891282b3058c0998ea5026a3a7c0328e9d045e045c2b28eb30132056412a8eb905a63ab40eb92ec84ab056409a8e9f0aca3acc2a8816302663a940a68eb100ca3a7411785e3048e4514756861705963a9a0acc0e702c6019474e8117018a5494a938eb51d52363c16382c102b63ae47538755230605620b1c1331d4a053475880651d3a148c75b81632a4a549c1338eb51d52039c2c88d8f058e0b042bb8eb91d4e178c7db929b02b1058e0a68eb100ca3a742918eb702663a94013802d02c6073c0eb8ea11d5a05742ca87951c463ae412a8daf1d6a530c7549135070a47f212ac0e70679058e0998ea5029a3ac43a48ead02c60b1416582d31d523a9c75c80970412178c9044163847a04cc752816306021d24756814d1d6209541644759a46209cc17142c982663a940328e9d00d208bc0198293148e3a9c1018269214a3a8c922827306e2441c75442558b9e178ca8a416382c6095475c823d09a249c41644749829a3ac40328e9d02663a941818163047a175c164c22f0266290c752425582c604cc752814d1d6208bc2f1823d1485058e09a8e9f01ce058c04c8eb3048b15942bf416382663a940328e9d00d208bc8c391d702c63ae4166891b1d4d058e0a68eb1045e178c122413382660b2475382d11d72025c11782c31d52549c0328e9d00d20b3c75681d70e96066c8888159826a3a7c0a68eb10aa2159450d8eb2826704d474f81330262019474e822f022e009c01680331a4e099c0b181591d724fc411e84d104aa03a418091bf039e075c7508ead0afa07d41b5415982c61d640a68eb100ca3a7408b803302b2388c20d95450b9e0fec3f990b1049a0c048ef951c82c71d6409a8e9f029a3ac40328e9d045e00cc2918eb70ed2053c41d8eb902b2388c0b68ea10b2a15ec759874902c520ee09a8e9f026604c40198d272a851da63ac8267026a3a7c099813100ca3a7411781170066349c3b48e2302ba3a840e781591d724fc411e8255060245920acc065006609340ac94e68ed3019474e875904ce08bc08b80330ed2243c0eb8ead00660e523cac4d106791da60a68eb1083604d474f80350132000c759807f0992159423887330aee11ec3ea858109c51d6613381351d3e053475880651d3a08bc08b8027005a00cc75a8daf09863a8407481cf021a388c0b687590a463adc2c885770aca3acc04c890e8eb304d474f814d1d62019474e822f022e433c80f8099082a3acc757856521011d262e7824e8e1f48fc12644ed89da3ab222fc2471d5a3aac1bf921c847b00cc04b8794841b3adc60d808c831f178c008cdc500220ff209ac20d1d5a00b43a48ea9031e009c22f80e9026a3a94032814d1d623a7411e84b50e1e448c7118ea125c6219a11ec20d1d5a063c9718095026a3a940328e9d03a61d247549527047a173c1178a42841b1d2475481351d4a019474e830304191d263a48eb9026a3a940328e9d03a602540a68eb1045e045c013802d058e552422f80e929fe043c0898e231d423ad40b684b51d56459418083032a1a3ab222fc7492a7d08f63a48eb909a21d2475c818f005a009c22f80e8841b063ca9381351d4a00cc106823d0f2908360a68eb100ca3a74013802d096212d40748eb5021a) (q (ReplayFast.packedGroup 6 0x12ec75984b101920b2475282af2a4e057471181630412065c75690ed1d4e173c8cb87ed229a1ca47dc422f81920b2475282af2a4e057471181630412065c756818f1d6201d48b88d0c8413536c75c81631d3a063c75880c902ba1e7c75782091d6a4704032420982ba388c068818f1d6203241648ea50966109c759822f287d063e008820901a2063a104c2c91d4a082475a85d702ba388c06482af2a4e11d420f8d6f1d6d063e92d82091d6a03241648ea5055e057471195271d3a063c2e782a31d72131418f80650b3215f2151c15d1c4603241648ea504123ad41579527126a103420f8eb7048f1644849418f9d3a03241648ea5055e0574711952700ce091c75c85e3097a063c47a8a4714861fe400381512949091e74e82091d6a03241648ea5055e05747119527098a175c210900914763acc032859906723a9c8cb914d0e5202146d491291d5e110c24b84f4841303241648ea5055e05747119527298611c420d84b51d7211d42e782091d4e027c16680e900e23a74123887f041b019c3fc9187256a334439491d7000e02140a8824084130b24752815d1c46032415784b52a4e106c23a85cf29863ae410682c91d4a082404b84b502ba388c06482af2a4e019c00894eb230e475c151824085930b2416883859d7219a406442c985923ad403984c322e203a2164c0c9057b0b5ca6c40c981923aa2151c30106065342133c2671d41061620d94d682cb542c75040c982ba388c8b880c90b9e05947528385030a3ac42e9953e830b0b0c0ae8e2305921d020b2c0c922e217542eb8eb91d62056e16382a2819303244678eab0192056c071925882b7057471180731d4a01d4758807102b63a740088ead28260aec0cb81d7063e4a6425a950b1d563ad4750838f236d03260b28eb922e205747118185080a3a942fc82bd0aee371c0748ea701920b148cb8ead229a1ca42f3808502c63a7489481d70606536c61b45e782ba388c21684351d5e117e3cf8eb6880b06140b28eb922e24bfc2028eb11f3a55040ae8e23084245c40088d272a4a179c751881f04221af48648eaf09da010c3fb873329ad1016161917108bd06168b8815d1c46101475283850586457475181850bce3ac43a882c91d6917be10d824e8bcf057471180410e421324759440582ca3ae48b8815d1c460af42bb8dc701d23a9c0649197229a1ca42028eb1097a0c7a202c15d1c4654440ae8e23010a020402181631d5e44a41d68439080915de15e917102ba388c07384b1030a0c7c758845f8ea2547a18fc42108e906160ae815b1c4505968b8831e82bb540c0ae845f1d510576a8181850b9e057475881651d7245c403780110ce23ad4262887101d23abc16882cd05a6104c2bb8ea4830b540c0ae8eb1030a3a942eb81651d7245c4037801108be3aa43388eb5098a21c40748eaf059a0b4c20985779d4e3ab46bc8eb72a3254f222fc1651d7245c4037831f858e428a02bc057213906160ae8eb102ca3ae48b8806f05a24ef4a8180e9098a3ad451b86712a2505760b28eb92a723aa40ae810d1fa905760b28eb92a723aa4267917102ba3a8403780e905560b4416682d31d4a3a9c7568209030a173c12191d70f4a1c5c75186712a2e09820c2c1651d7254e475481851fa905960b285cf0ba63ac4a8f8185821a42120b2c1650cce3ad44388d791d6e061418f8ed71d450c7e3338eb502ca3ac425e88711d5e104c1d183f70fea09740c28ea5021a19a4754831f232e3a9a18fc2c12165061618f88f502ca3ac425e86671d6a21c4757841307460fdc3fb810d00da057475091611d4e0ae422f85ef0e96549c75482c322ba093c0c293cd05c9117e8b08ea720a24044754829f1d4609d4546431f82ca3ac425e86671d6a21c4757841307460fdc8bf806d0c7e45c40ae8ea100de00442fc845f00aa084401c85b70bea0c7c35e8e9d103e511c5b581cf1d523a9c756952729e9117e31f81650bf2199c75a88712696061463d951a830b199c75a8871296e3a8c0b28eb1097a3abc20983a307ee1fbc8cd810d22e23a9ca71820525fe0b0c25f8eb305ca09cc131416582ca1304a8f4165a2e2059475286691d52042c97f4165aa3645c4a98806f0216371ca7f8ea7058a3ab40b2830308bd05968cb87872306042c00881650bce06142bb45e786e2465c3c3919b04120d543ac4165802205942bbce9f16b215442b28eb30976532c50e44ed896a103c60344718cd654fa22fc1631d390b263ae82c8872b13341ca82c305930b2440e4395899a3aa41b18037277a53721c2c2c925fd0c6e18d85ef06023aa4a938011299a3ab41b983851d560c4c18a830b1d3a53bc32a915e870b3ab4753809d1d3e0cec460431b82da53b2164d051021e3a840898eb504cf3aac1808313061e3a747888eac84ab00442918e9d0636058211ec2af2a4e004439691d7010a427c894830102c108be26982af2a4e173c61185e71d65065e74e81d71ec9056ea928eb501ea3a840758d452a4e3aa407a94df1d41032671180f51d42549c75495251d6a0324075801101ce0b1c16182c11d723a9475385d5232e1e3c3fb815b1d6210840a69535074e0e8c7598eaf24b6125c894859f088613d20adce2302b6058e008925a82b703d475095271d52549475a8e9d1d560e3c0ad91b72251056ea938ea905863a941628ead0606) (ReplayFast.packedGroup 6 0x10475182830469002606481131d6a020475281631d3a057471180791d4205b400180d3019e03ac15f80091d7201f43948865252504ce0c98c1904d1020675581631d3a057471180791d4205b406480eb01023a8c020800305763ab41578ea906fe0ad4753801105c60a14197830116e23a7c0e581928103000c15d8ead055e3aa41bf82b529f901e600180c9021e3aa41588ead055a3a9c1598eb9055e3a94069815d1c46019475880790e52542412a87951d6d01e6064810f1d520194758800305623ab41578ea5242a5412032c00305623ab41568ea705663ae41578ea5299a1ffa001c0c901b2000c03294f322450196001815d0102032408a80791d62058c74e80db02660192040c153000603440b18e9d019203ac06d815d1c46044c08790d51d6a3a8475c808102da3a94755950d25323ab20a9c00301a2058c74e80c901d60574711830102a63a940b2810f1d4205b4893416580060c040a98ea502ca134c06480d902ba53cc08a416582c63a74064815d1c463ad489181131d42219c754415380f23ac4064815d1c46020475a912302263a8418d821902a6503c75c41538192020475a81132a35020603c8eb102ba388c25b8eb90be20e5203cc1631d3a03240ae84b5097a3ad4891806580ca3ae2001c0031d4a01e40b18e9d02ba388c040816d1d563a8418791128103058c74e81650412000c752815301023aa406482bd224505960018ea502a6058c74e80c901d60574711806722b2001402091651d460c041064153812e491c75340038192058c74e815d1c46000c0b68ea12246043ca6c400380f2058c74e80c901d6057471180671a4634940a98ea902ca0dc400187290e5e1cc411e877b0f523a8416d81cf1d7e07b431787f90ae202540d64003819203ac0ae8e2300fa065c001818e847b0e04755416582a63aa403c8165031e03240b18e9d039e3a843389122832f03240b18e9d039e3a8489180eb02ba388c8a380851d5e534c218845f1d61063e0a98ea902c63a7406480eb01ba057471180670ff2461c8ac86130e52475c0038085048610341f985cf08123ac20b2c1631d3a0324075815d1c46025c0658ea70fba449a0a9c07902c63a7406480eb02ba388c0878ea1039e449c755830106fe020404b94c68103058c74e80c9021e3a840e781131d6a03ac06e815d1c46019c3fc91590e52010c042818f1d5e106c75b8db91d6101e60b18e9d019203ac0ae8e231d5a075c03c8ea9021e3a840b6808125323a9203cc0c901d60574711806702c63a7475681d7032e461c8eb916b0ff21dd4394815301ba059475780811d4a0c0c94c8a43213e099c2e78079030a310c758408182a60574711808100823a8c106c2110e1d02060a981631d3a3ab40eb815d1c46019c06480eb032e1fe4394801122b2542c7508081224505960ae8e2300860324075815d1c460044151807d224605920cbc15302c63a7475681971d4a0c0c45e4197a876054e0b18e9d1d5a075c06480eb01b2057471180110602065c752823d012e02640068ea71d6608641498eaf28663a8c10691231d4205b40a9420d8022025c753821901323acc06480d928663a8c04a8e9f001a0c040b18e9d03ae03ac0ae8e2309a6083408a815322520b262ca857a8103057471180c901d610cc040415382a6449493a4293847a0034001830102c63a740eb80c901d6057471182931d52044c0878eb51d42109c0b6915f00fd0a4e11e80951d3e003418081631d3a03240ae8e23002219c48918ea106e653e4911423d8602058c74e81d7019203ac0ae8e2300ce1fe48c387290eea45ac133820d047a5394754426782c63a740eb80c902ba388c0088eb52246044c7508ea906520dcc74f94f91d7d08f60b18e9d03ae057471180c901d6036406b80111a4e3aac1858315045e3a8c0208433256908be10890c8841b03240ae8e23021e099a0cbc1631d3a3ab40eb80c901d6057471192990602058c74e8ead03ae032407580dd02ba388c894816d1d42448c0878ea9032e3abc6dc8eb108360834001800f1aa2509a0cbc0430546109c95a8729001e4534120418f886205e404240c9832e08bc75a818f1d6201d406481631d3a075c0e98ead1d3e027468694dc832f08bc75a8197031e3ac406482c91d4a0abc0ae8e232a4e08f47578043084e4ad445c80991ab908f61498ea7013e065c0c78eb100ea03241648ea5055e0574711952700ce0eb411e918701323acc26380e9059a3ae416985cf117210343f642d385923a942ea88f4847b063c758823d216e08bc75a818f1d62032426794dc852708bc75a8197031e3ac406482c91d4a0abc0ae8e232a4e019c04b8293230e173c39682a31d5e0eb411e91ff29b908f60ae8e2301920b24752822f1d6a1cb41518eaf031e3ac4206843904790a8e021842729ad08be0cb818f1d6201d406482c91d4a0abc0ae8e232a4e019c260838522e203a41668ea7012e08bc8c382930e5a173c6d490891d5d08be1c2818f1d6201d4260917101d20b4ca9d4209839e3a820cbc18f1d6201d406482c91d4a0abc0ae8e232a4e12c40b18209032e44a475690ed1d4e0c7c75a822f05463ae48448eaf008601f4394914d0baa465a18fc0c905923a94157952702ba388c0b18209032e3ab40c78eb100ea12dc2598eb91d66028468642a3831e3ac403a822f1d72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39e409b87db123923fe46180e306020d5c1b6893081b34efc038806f01b20594474c547246903669df80e301b201cc03881ff0a8e23a4180836d11fe50a47c248ff81c623a4180836d118614ec038806f129e39741ab81711ef923a606c807100de4efc0ff8547045e04dc0ec88c3197e23a448287db11fd24c603889311efa148c8144903997e240a498c07500e601c449849039c62038c1b688c30052240a498d44d1f11240e719807500e6240c49b893106ae4eb463c89329c6748e40148601126538c66bd92348bf71a5c34686930d3217ec9b08f9c97ff0b2c5ff4e2d8c6e0f8495649a987b6152c4d486c69c571a2c2a58b78842316d410885c69c534a5c5514e0d9c1a397a711c6670ce24092706ce29034a067c7614ded9bda182c7bc4ded992a2bf20bfc17f010d17a62f482b49bcb3bec8268481208d371604980991d9d15862b084c927a536c60c193788c2f185c1f546a58d521a926d7c097012602647734da98a8e14826d3d0570a3d367e1d18d6f80da12f48c045eb809a0f1a287c50f0a1a00e22f4c055213a036c8a48d6f042217ac2f4944a8bd717aca228055213a036c8a482111f4a08ea2f5c055213a036c8a48d6f042217aca254d8f8cd240626c4ca9105b22baa6b7c05504220f6c11d4d5d9a92039c4e74d5381ba15f26a8c6670cd239da6a7cd4f039a074c7a94d4f9f3e3d22464c09f119135363698e0c9a8f4dd45564d459e46000a69cd0530cd2408a695c3cb2791349e04b82ad230d273e08984fa8eb714dc6488535139d1d663ad8758991b14dc4f28c8d0a7e32da692c4c916be00d46a64d238d1a1a5c2fb4d1b899647ea2ffc4050bfd33fe285814699eb501c34a8d4a99db05f467643778c5a50aa182c30506ed211e3e086c106821a0c4234c3194fe30c2676d41b06ed33ae8c48ce9a5761eaa668ce3302e23c1a664c16f1c590ca60c1937b241d03de07b832898f703b48b64c6183aa074c7c54c4f83c64f2a625cc4b1f9619a47f34c4b8ce2199c7e74c37816a051a611c62b0c4627da60dc2bb056e3fda60cc2252451301e0cf93ca97ff1a3434986992a512f8e096816097a70d6c42646a58d561a945ff4b71a7261adc60e48b9839a22e223ac1cd08e911b6236932684fb18a413e4b578ad63e8257cc349255d2a662a393a0948f12e494543eb88fa0faa521c1130e9128ee25a952a9473044c6954a378136477250ec0ed28ad286e01e94808d4f1afc353431583760c524e5c449153126e60499450936f1a1c34786570bf6133c36d90c723ca021a4d7c10729452686037940a8cff1a8433f46738c5e19ca4adc6af21ad0a063198280926b05ac72d46a78d4a1a9a48dc2f31991244e1d6950e8f2f1fb43cb84aa8207040c6db45278206149a487c05f21f522e60778e6e9107051c0308e1890ff074ca37486b8b4a1ba4253486784ee51c21f4c05d075e126c1f442cd859a3752104c20917c6107c20b84111d1d082610488670856108c7494867a08e10c4746420984124122432d285206520ee0a281431db120de1ec84a6903f0b5c03c42f182a20bc240ec0ad02290de633583788fff115462184528ff7152c88042f186b60bc4a1047f58492088a3eec2f121c91f4616c87a98d5e0d549168795a42e1eba3c7c49d26a11e2e2a4851a8f03152492d8123025e146a106c701069241b410645598ada060c2ac4769826e453a3b0c5b11a951d7e29d93968ebb1d8440b42098412413a3adc6430c8e33a23accceb0c8233b23a8cfd71f0e05b47424749898a13ea0dec1bd071607ea22fc45f1d763af23a0c10f03fd0ee6a5a83b885a7054416943278ae24682167c325064e0b3c2f747319f8a3db40b68e688e4315248614305a1e60c1238dc35b16b51c5e8bd8de48e1f0efc09b88368cbf02042fb46558a663ce230ac355115d184e2b181c28bcf05b40b78e2a8aef073c0f444b182ea43da23ac17327e511c61ec948488bf028c75d8f6304f63dca202c3b9216d0e56321936a870b0d441ad8c6086530cec233431f8b7a020c93783c68637186c6d8833e862b040c181c05901750b4e09d817b0ebe462215ec2bd0c02182457b42bd95f2183459a42b580aa0232151c6a120f50a4e1a581c4850b00d4011814685072e1426e8b7484d312fc24c8d3c84cf028426480e884ab13ac257423d9f063ccc0b48e80845f3cd41178f0502ee38fa117c17102d638c210cc68b0d320c92106c701069237b2104cbe3084e3a520d6c63b09ed065e039822e831f13342be41659cf23d5a0b1c6390b9505763458b7882b30484625415384b245da099c54f280d034e2a7851a819302cc1f184ac818f18ec9da40818d2e1a24191407d935e26dc1ab835b137101e61a4839a80cb014c6a7401180ba4f7a004c49b22b5000e004830101023a940b18e9d00060324008881f1d463d0c30a401180120c040408ea502c63a740ae8e2300f23a840b6800301a603240758ea9022a0acc15680651d723a9c75887d1018e173c7598da325e500260408ea502c63a740ae8e2300f23a840b68003019203ac00880091d520ab415880651d4e3ab4758821908420214099872917a63a7a004c0811d4a000c0b18e9d01920024756807d1d4e3d0c751821102b101f60048ead01023a940b18e9d02ba388c03c8ea102da03240758011043204cc74f8b710076) (ReplayFast.packedGroup 6 0x2fdc91085a509e22d4a167cc3100520c3c31c86e5070624f41ed918d26961a648f082ce870730c418786390c6e16c435e85c7171a170c6dd838309fe141c34e860f15f62bcc83a8aee861f30c42d886bd22e246b49fb8eb30b8a3abc98e8a8107c20924753830f0cb90b3e2d886bd243217dc2008ebe849f183c4c5402980523a8c1278541268d093e014824f059e17a435385fc859f00a4618871707b6093c35f8e6f0b92173429786950dd21bb428f9221059e30cc19b921f2421093e01487171862093c29783db1cde2fdc01b83ce9cdf172434a8518849f00a412786a71cde17f62fe8c3100521c5c1ed8c33069e3aec2e286390a3e36ec345869924b60caa75dc02918621c5c1ed92aa8bfb04dc11280290bfa3ae63038aa69cdf00a412790f12291093e61880290e2e0f6c2e486950d2e1a2428f82cf049e39bc92f832a849f17242d9868f0d2a093ca39844f01ce0d8a167c6890d2e1a3c34a925f059d3a8e30389969cdf0d3c619cc3320be190c3038b3c879f00d40118b8d0c720f3a619c6071681093e23885c90b6a093c06d80e709f11c5e3078f80805330c435e85b1005239bc1ed85c91d7611542978c31005239bc8d686e50b620f6c2e486bd089e10041ff87170bee3afc34c82f507051c5e7378c3107b600a422783ff0b62172411291ad0dda1b9431092cb22e20924751801f00b6017c9858e5b1d722894249871718653afe35e91e5004e527275ec62316893aee02a909d0bd2364c2fb4eb98cfe482c5564e6f986216c435e91711cde18e49e694930b8a4fdc1f0931d0cba17a436d830f88ee0c3a737c5370d7e153c61885b10d7a45c42e382b5171a1f3498e824923c2197429045c78b621af48b885c726961b941f383d5263e3a8a1c1d1710b8a1b94737437b86f60e0a6fdd31d049219762d883e71d4500a661880290c7246b42d886390b8a0f8427940299862018c2d88029259613e406d8d930cba3e9421e84370b9247846fd4063898213147d2402989e618dc94e85b1258a018c11a80290e93364c3a44eb3803e0f9c7598eb7a7ee45c42e286950d1e1a2473743cfa2e20f3c68685c49d6b2bc42998af49d6745c42e685c71d630f9c6864eaf856a500c2e6497187c225c4a034ead86aa4b92755c3cd18f1086610c85ee9d531324191c507292d061e35e8323064a092c0c34ea78db6141c34d4ea5a54a479a751c9031a313a861ee845500a6148274fc757089d0c3e043830f08053a761d6931a9d2b1a5441d851a9d173e0c0b68e809d0b520c28d4e6f921e147a618c60b1861379e2688de3858e03a26d8c699150235be1ee8de2865314042b68328920b24142d24c8f8ada36c232fc6bd058a0b1c32f4c85874e35ba618cb3b162a265482d885320ba30c263fc24927d930c69908b36985b050c01c4beb8d3a2faa615c62d29752fae6f38beb10651bd636986f4983f41ac58a465d8d7a17dc9f684010cb92fae33686632651292e63f8e6f1495293e6428573149d2f76647856f1909213664c8a7e8cdf19bc3319318908f0d6c4268183108e21d25d4c34b16cf02dc0e34b6582a2437a5b1cc2d0ade30aa53fc70103e601e2106c1f322f208321c2ca7f17ba29fc1c28c1e94ff30c41a88a7f17d52d567c58e8b02da3f6a2aec98b02a22bc2137d15104dd06ae0d5855c96932d245b38b6316aa15a48c98ba916c90b4e0ef853505a539e6481851a98ff15b42b98c7e9cdf15ac5244dcb84b2372a640ce6f0ae615c46404e6f949a15bc5244d8181b6360272fc05d212936466c883989cbb397472f847f08fa3bba72fd02f090e3bc272ecef3207212048184e5b96b20722727cb5928d538fe71e8fcc90231adc4084e3386a2079490387dc974b420c980888a97432e942b78ba091d30d2c4744e319ba624526f0cd991229369ea5a84048bff1a5434c85fe8037006c6d348c980362322287c01b0a1d243e00d890e9077006c41d420d80360832133c01b04cd371e00d8ed88023006c0084dc3803650ca09ac01b0269365600d8d949a33006c93f4d0d80363782677c01b292932fe00d94349933006ca0447a380361e8a646c01b27bd31e600d93b689df006c2774a8180364f021f2c01b07c90f3e00d83ce92f3006c6e3494f803644d249bc01b21d924ce00d8dc29263006c686491d80363462074c01b01d1241600d90608073006c01c49038036415a47fc1dd02764a0a1bac37504ae0b5c1ef48f78c764b6a474c63b016e0a9a46bc10709ed233e36a86d31931233606091bb00b2147a463c4d10af9230e334837491470b6454044698eb632320cdc4d7212101d60cd846880df006c04d803920ae4e72014c2492729009e9e1925a803701bc03a80290dfe1b1c35c868b246a45cc013801b0a32146c0a38349259e07cca248cef02ba228c4674075a46a1524037d3bf11ae23a403a806f08a20f6c30588cc912b1c041a49198906f18dc41b481182a20bb4408458d9c9e3d540b88fcc81cb20bc2a492b080e7026404a8f4e80e318e483c40298052231c91a807100e6153446b40e383ca1632039c89501c601d403985f901ca197244ac8cf112a228e30088cc912b4efc03a806f202901c697b807091170d2c05b863b05510366062807e80e301c49df9235112a151c45188ff197e222a038d3bf1206230c038806f01b223dc4bc88e9045e)) (q (ReplayFast.packedGroup 6 0x1c242d785030e310b3e2db83ff079614341de415d8c0e093c29e815d059e0f6c9a5822505f21b5436e866315510be612782cf07b64b2c303853d02ba17f429789a71c320be49bb854113a517f612786070a7a057416783db269608949659059225e4f9455142cf849e181c29e815d00522cb41678eb907b60c1c3f588350bf914f63118b3d25962c2a0aec3c70d56093c01486bf0e2e16c49658c530a8e0f6c49e815d235e39bc70c813723c20ccc2fb820d0c7e21ac44182ed05f61eac82e853d161e15ac5944883953a15ac550486b8d3a20cc17c885526791c5e303824f00521afc2a383330aba265c3af8b168cef1ba437582a08bfb3c6c82c8137044a147c34a85c885d70a54175455d82c21354285851a8ab314042ac43c7878e3ae41e382cf0bfa093c35f907f0b62151c49e8b8702ba3a849d743c7859e17f412786bf0a8e25c41e382cf049e151c2fe8ea10cee182c2ae8b628cef151c1eb8e1f2202115422590c7244221aa1e3c24f00521afc30383c728ee2cf455f83db0daa188c17c43c78c160b3c12785470bfa3a84014855d132a1c5c58a86770a760f1a33bca33136a220c33b4971a8ee24f41ed82851a1e112a38bcfa9145e2e222aec547127a16c45c3815d275d0f1e62992f4859f0b3c55486230daa093c2fe83c713c22894551906b153d0f1e83e82cf8c0e17f412780290aba0f1c4f083cf059e25c22aec3c7049e0f6c2d885c9044a4b2c8d78b730aba198e12783db0052198c55d8717165d198e33f85330a82263a1e3c029049e182c5148a2b0cc628a45258a5b078d198e30586230cc6336a525cb6d14962d24297910126d1292e33b8b6d215e27da331c60b0c4619b43318b8c945700a4127860b14523ea459b8b2b0daa307a4f0c3db259618dc86889e1095d15761ed802925964d2c2ae822520b214bc70c8a60945328ac514497187b61fae55f8b3d0e2f1b5417c466f8c6e25c21e3ca6d215e28ca00cc0190fd60f1a2feca4b049e17f41ec92c50b6a11c431b866f0e2d17f6525824f149e17f4530ca51141215ac5064a518ae615b45814a4f8cde2dcc525824f0bfa217412783db0d3a218c82e90e3149e0be45549321175e2ee45ab8bbe949f00a455b8ab9156a2d5c56042f98d3a0be22fec3db0a0e46346b642f98dc24bd417687b50a5e17f417c4a4b8cde134c12780291712314c3058a5109d62984515ca4b145615c45e04a4b95de0f5c5258e1f220204dc78d8a4f14b5292e577852f14963c6c4f8813b14d12bbe6048571146529865308aef16934bd42978b49269929866098c09181e29845fc4a518c1629445b1ca110ae62c1a528c66f0c16314c5c480290d3a218c82e8a5115522e5498b8bca94a335b4127869d0cde182c5c48c5310c64174269802916c64d3409b8a511b512d8e6099321181d29461df8eba8cdf093c5b18a510cdd2d8e337824f09d61a743058b3714222c1c59d94b10c8621d4948488397f214ec4da46a5824a220a337c24f0cde00a435291af1d7200a43038abf165a284c8ca89968cdf182c249802916c6093c1eb860b09a619bc5258b2a8cdf00a43528c530c1619bca55866319b62e36673932919712d8e30584d314522d8c5774b6d9812303ca5e8bf896c7182c5148fa90052314c35292f5182630245f58bf8969304dc70f4aef95522f045da8bcb14c3190c9944a518c7252e2527c5710ada330a525c5690ae229845158a331463381409b8f1a945f0f5c31d8b691c3e4404284850b186e4b7a4f0d43f1d3d271e1eb84ae937b26f44e349d9996a416c4f846038c0627824d2c56f13ad20d62a0856f13b11146978945508a11c5e75982348cdf482c64f455d8aba15c42b98bee8abb28bc2b78a3089274e2c59543cf942615cc58443858d521aac5fd424f849e1c5a183c3e1079d093e127860f0d7e45c41838ded0b6218e49e68eb329264fdc1128c79267650e475b43078c1e3a8c9898aef049e3a8c183860f0b624f348b892a11206233c99d8eb715b64e1c3378ebc860f00a4307824f1d4618e42d89493070a089499d83071d6d0e1635f90bb06660ad420143079d6a4162127cc890c1e00a42498835070a093c176855d060d124e249860f0052292c64487010d7e37b498988351d8614bc87084c309ee044c06d8ebe906b26945d38ba305e22e62249c60f0d7e37b49898b6d16c632245d08bdd0d5611a42a790e9106a2d2442a813704b21f0487f91770925093e307824f0a762bc2525c60f0d7e37b49898b6d14a2183c35f8ded26262db45278c891496141c6408ecf0a5e2e3487f85751d0a4ccc96c85669d9f1aac99190e8971b16c49a585210a3247845c693b096db183c467869d16da218c82e8aff26422bea640cc890d56183c35f8ded262632045b688cf1d6a16fa644c60f1d6d2946528857319112bbe503857315dd3b0e0f983491e36416409b822503964d2c8ad80db020a3afe1b78a7e9d772a2c59b8a11160e1b548ba4eb780522aca5b6c6230c5e2db229ec53d0df53abe8f394869d471afc6f64dfb87aa31e26ddc5b122e24fdc6fd85c498670f4c9624af380b6017c0e546a78b6248641d6931c8cbb0f5432e45fd844a39ba2f4c57117d50f3e31b8e2d290a050c75b43838ade4db2187c70120ed0b3e311862d195900a66188029059e1c5ca5c893d07b6151c8c686e90a12) (q (ReplayFast.packedGroup 6 0x146265cc50726ad32d6670856f196115b64be856d132132ae11489829953190c5544c9f8a3a098464dc10d095d324641484a8849309249e84c899d5632fa643cb6919fe387a48ac6eb1229320688187c10ed109561eb8254989b145c0e548e391c60e6261bc46b095130d609a92c3018d30ce01b92b28ed3483c3b49416986313ac1eb8547231a36a42d292eb171e12a2611c3470e0241a48c64b0b96161afa60fc2ed0da643aa60bc51b1d0a517428c4a3187c228c22ffc5b90bfd26a671589a88bd31abc2f4418785ea061a60ad1ad1b75304e3169334981f1b5c6aa4bdd8d5e39ea0d5c56d035501be02c806e8f97480ca3445c797ba171a3d0c6af20c90c7e216831e86bf1e843e5835e981707d41ce4c09839604945ac4c0785da0bbc557452b8a0214aa5fdc0db14ab0dbc1cd49d793ae29545e38c9a97f308a45464bf38c724a724b1c34b12c52fbe26185a4961701645854bcb8a8e241234ec6950d3a147a3fac50717963a9a330c08706fe100a2ffc2f30fe909b635e884504da198413780e70bfd2fb69ee808697d707cc1278e4e97c74a846fd416382c61a74a084bdd87b64d2a191c28506452f2e563935696172c2c18180db04e12f1e29a910c9783330452e8c3f108e2ff25b6cb6d14e12efe26e898c9773511c7b84baf8d6e2eba175c05b05d52e9e5d39376803704dc00d4bb58b5216ac59a4baf8d0a43625d5cbab17fa1acc60b4bab8d6a1adc65e401b9bfe006a5d3c5690ade2c0a5b6d22116da42725bac62f0c5a2dd25d1cb591ba12e86539857119bd2e662d48718972b188c8f74b8d944615c45c24a5394de15c466e47ffa7461ffa4eac4e109b6294a44fc89f24791d2e4ea874a830b01040c24b879a8a3c8241ac835094d2c160f281dd14d5271658289c503ca29aa4e2c9c5160a29124bfc97f0ae227ca5b9cb7302f205bc7204b739ca605c47ac445f88be05a471245e78bce399c13d8e3e96e327ec32189fc94db29b44bf4b6d89e216925b1d2e709590db6073836c9693313462a4b2f8da641ba585d4af0541272682a89c8960b077c0ee8c7295df18b43158caa94db27cc0f189c494d31bf43654a5b96f62e145a88b930d6e4192527d529053d289636d86e5010e521c5124a4b841e273a472c1cd039e1d14472874c9467169408989cd898613da2cbc9cd086a10a42178e8e85cf4f1c17385969457138426d8b0493a7274c4cc4a299f32445472445e79d82179c76e422384da088a4e6ca29084a10b474c49c9990e137464849b5933626d4561474b939213744e6407580ea1d2a4eac4e109b6275229bca2b1cd111a629b8468946314644aa890293a7264c4c68991265e267229bc53713a528be80281711ed9174e2e985d50bae40da2e9cfff0ba6401a515cfff0836400a514d04b08663a42512c4af1a7927c606d81f893d303d40f649e18226360a4ecc0e7116d269e3ce8789081e1e324b2c9650866109473e486590ca269c94a8e8093a7274c29f853113c9274e4f98539196d26d60a88b1a9357054460649a7a4d6103c73e49a581ce0dba4b8d0b9258d2596740842d2061258e36d918e803752cc4aa83e10c6e30d496f805b003652b405c80dd020e30f486849418a0e1fae3f583af0acd11b62368a80927f42fc6e38d189277222c47482c12a5121ae6f58c07241d219ea1f84a690b70efc8e3485597da4c52153c09f01360a9a429cd63127511ce2808472907f18e43819078906b50fc22647eb8a0e4eca11cc05f04711d7e112813729651c5e1f08e188dbb0f8494646d987b6153a35fc2a725a60aa2354c08f0a3a29c49b2469d828a050c686467fa966352c0a2814312aa3432069c13701a5197e9468c8d018d0b0e161865e8cdb1aa45b8466381da219a1e5c0fd07950f962fe83e48c7f1c048704607806a4eea2fec5b3186516fe04a8dc486330c645f145b78a124e122d7c06722b1155e369883e8a83019c869431f80820c7a29ec0fb29ed13f607d84fc8a5715ac2ab450d813633ba239c6a11bd10f2e25a8d16878f1b6485643bd8c56188c607432386463aa4239438586b61f7217cce231a71093e0f993ef024a51aa101c547066608320aec15d0406093c61886070a7a00a41ed8547297238647378a95130a18dc55b8ab9044a2ad429d856b0cfd080e618815d0c0e00a41e3830704060be46058bf3182a0e142b794aa85f3080c61883c7060e093c1ed86070a7a0574014934b044a2a5455d8ab50ade19fa101cc31049e0f6c303853d02ba00a429789a71cde38641128ab9157615a4331415d98a60be40ae86070c16093c1de849304060f5c1e589f1135615a478d942513d10f2e127860b0c0e057417c83bd04060f5c355849321d2214c40786bf079615a4286852b026e3c6c83f452b82a21aac28f84ff0a5514365da8a311965080e2498203134a27c2101c6ab21d2214c34e83cb0ade326c6548bab128224fc10143cb8d5643a4429869d1782258c4b28cdb196a080e17690591e36012c09c8202877b057430583c705f21aac1de90e90b7e52ac42d866d1f522e245e38cdb1062163c1a580b7268a3c6a1dec2f902ba182c12789a7077a2d249c6854118450ef60ae82f90c163ea434e883310aa2764835938885f3093c2a3815d0c1600a42ae86bf132a0ccc3af8b1484071edc0a890e50612080c15d82430f0e) (ReplayFast.packedGroup 6 0x3fe406d84ef1f4e068433180a70f5b3fdc1398dd489df1cac8d387290dce3ff40898ff9056604347348067020e3b8401e809302223f1407584ef0ff2073c7b6812b0f5a12043f8d0010aca445a3d6d4f9015113be06d80d7097a12ec7ff900123e6159427790bc87e31cac8d38ff91fd2226c05583f11e4e12043cdc19d034240043b1cfa7024a2272373c1131ff20acc0868e6900ce041c770803d012604447e280eb285e3ffc25e85fd200a107ca9b87290ff21b760e681cf0d6b3e9c6e98f6c8cf3497c793465f8a2e3c9a2fec5911aa517d684b8f26842308449a744e7816e18ec12a433f8d6a0d5c32392268637190c36f833f06361f2433c84e68b4709f48c2879a8a1f1bfc40a44e790f638820e4c1c904ae375a1a2d20f0f5646e4177834b11d2222c12b82d7068a4af40be81d916cd0d461a8837487cb143c9dc803887b321d40ec8c8087a7417499543bb8d1e4a8c01b86390bfa524c2e283d907764674250851d0f0a19c43ce43bb8dce0eec04594c101b61eb415243bb8db61a3c34383bb08ae431c24b8c3d0fe21e7426584190bea324c3e743bb810e3a948aa8402849f23943b14037806e420c1a58b67024a02741f2803721060d2c5b38125013a17f4118421389c2310201bc213049e00dc01a802307a6197ca06859f07761462127c213016e0d2c31c86dd09ce168c88293d48427084c8fe857c8427093c1098e7a849f028406b80e122f22f82109c5fd069629341099083024a2d9a109c6390e0e084c1ef82dd1ab60e4c1c78c99186a1a1c34787cf27ea1b2426385f50e85084e0f780b70bfa29341278233279a18e410980e717c230f4287819126ad2f86063940d07b213ea5e8c7032259288635083b305461b840ec82d70f6a420c93e888a86eb288409b920f0f56440c8dc87d906ea3412510c0b70696420c0e481d919d921de42f9417044a1f0415087d914411d7e907875f11a51da60ec876890af0d5405b88570fb2440c3e0920f22ce505a42bd3cb245a076416b8b67111605f460c482b8d620d6c93646558a6a38c2071cb2b162a038c508882b132a1954886482b96562f4458a40e3962a038c32ac82b20ba30b2071cb1501c630b459c8b15165621dc42b865481c72cac58a80e3160e18745e8c5351329038e5958b1516762f4457b853117c21bfc57284e1185a21e441880e3132930b69958b3697c318ec74f4bd18ff62c844ca8535197d2e1e07a8c6a970305745e845298a7214a2579d2e1218128960288be5211635f4275851c922f130c0744409881a102467e840728fa00d40b08a288b1f35bc616445f83be15c42c7400388be000c5c3477f804234ea3a3c0971a3d1d163a28421083239623a2cfe10866395a3a1c15d0eb10b4607a80f91ebd09362a88578846b2bcc11a4025849a26dc1268f050046289401a803705a24a940128c8d0fe2104c3c442d1804628945c08784849b3c140118a250db600d401b9247122e439c126877f0f0a2f843a1808701ce0b446d58457218e32345af8d3d0f9e1fc44d387890e8a11ec03684bd28be075494087469e0b008c51280370d1e1a1c78289b70f9e17dc6494f05922e09343c282d1170319a43e74a258a3a022c06e810d17022892387c5491c2e1c3c70c4f0386b62d9277ed41f0c293bee09d81df0edd20363148259101a483a778ceb115c9065e284868b0d2a26a498e850b0d321a4436385210dd2065c94e486b8fbe1ed43e4886a846308cc118803896a30cbc35d83368e371c6c5a84eef86b61e8276ec06d013212e48c34ed98dd212ba276cae503ca2caa1e2c4ed0c020f1203cc6ff00f12e8e87f851b0a42142c5d14d579076147a173c5971aae0b9a75fcebf082610b472b4ed7844a0f1a6d3cda7216d38ee3508fe285fb08a417785a902fa158ca4d82fd0f8538be2a38e1e9347268c12c89ba80b7016c6be9489053a422a664c4b308fa287a5b9c04300fe527c07a8fc6926b3c7c7818b73126a05d471d4b739e0633247174b5596e62d52202c4cd08093b3e8f6851a9ce73cb473981691ee93b0e54282d915bd3afe7ee84211ca93a1e07392d69c8310cc20c8e8699a33cdc668817702d6390275ed44720a20a7a75dcabb02a22c4a75cd1fd258d2ac6558815115bd3ade78e8e5902d23d7a204c409080e0374a3d4a698d7629a275ad44327cd3ace338903c935b26b44d14d178d16345a37cc4d10df13ac616c8a8a9d57260416c89889d530fcc0528efc9d4716d4481918c9d3f0d2ca458578949b4f3401c823307c927564ea8a4c8b6b18e42da82310b95240e34a92a112053a4636d88f69cf70f840b143278a6a0c9a737d2132465388e35d8e229ca709e48064e4f9d621a72309c6130a3d38fe3508aa49c63234495c8e089c57049401c4cbf87ae4a34a0684d3197d388e37e91a485eb1a6417982f51d0a146c644814696c72d8c2794dff955208a45474d458c1a262a10cc6bb04320c82001c0031a8a09ec7944dfba4be072a655ccab1301244e14289129bd3497c7184dc5944604ec4d145b7850a16da6ddc6e90dda0e7a6c1d39b0f5d35569d593409a97374c9ab4d398c86348e3578b2e9a2f1a5434c93c499ff4a241908bd91a4533be3218b2e981f14046074ce7a73e31e41f181450a41336e3698b4e99871acc3238b2e997f115c62047978fda1e5c2564cbda40a)))) (q (q (ReplayFast.packedGroup 6 0x154418c818b02423db2023c19d00223ff4002826b1f8a0d4c34686990472041c80180eb01b6011c734873100ce2dcc69b872d1dc204142fe80ad015e3fe43e591f31fee40042598d26808f06740088ffd000a09ac7e283530d2e1a34083900301d6370408581011ff23b8402484871a02114439d877b0cd6401c8f88ffb06e60ac40f584d7004e13bc0c04011800a09ac7e283530472041c80180eb002239a408581011ff23b840498047200a1e7c2238fff00da12d410a821f07963c9c0e1804508a2029c39a865b0ff23fec15991f1200d0f2e2238a70843f09ac7e280111cd204047708047200a08542238239140d08560d2865e808f004473481011dc200141358fc5008e06740d08ac71f4d011e10f80111cd20404770800504d63f141a98107200633dc3be87d5042a011c1d683af1ffe400423f83ca842b041c801821f04d63f1400283530b0a004473481011dc2042c7fc82151a210d4e0e881cf1ff6035e18c8f6c808f040477080050d1a1a6406b8dc1008e01147f48f27024e268210fc26b1f8a001434b868d1b8205bc0138f6c8023001434680770e620044366811582ba266a087c1a5021d00461358fc50ece3db40e780770e62019c0028107200603ac3cf8fff096a04540828ff906a61cb46938ff7043e14f404c809520023e9c09880108a7b001403b826b1f8a1e7c7ff8115020a3fe403387671eda073c0839003096a03ac39883530e5a349c7fb853d17fe3fea29ec07704d63f143cf8fff022a04147fc8107200612d43b38f6d039e1cc403383730a7a1dd43d689e88ecf00143b1c12d24b51cc613580050d2e1a346e080270e6106360c68a2e84d7035c06e80db129e226a10ac00501b609cc13d82771fd23fdc10a826a8dcf15443734451800a1a3434c80db04e609dc22846e79cd64002228c7cb1fed0d4e11c9276831b05a432f4005983230d47348005200a0fc41a980d701ba036c0c68fc5129e3fe461a8e69047211448b14679896640021f8ca2f02ee19e21a9c47b020e400c23f9001090e50f47fe418d986a39a401e8005200a08e408390030b0a54dc0bc872b0e5e1ccc8d3877b0faa22e47d3818d1ffa0fc423d847f06a50fc611c8107200603ac84b80a909c63c9c259879a831b30d47348005200a00f411c95370e661f5439591a7020e400c2c284871a02332484b83f0821f1d8c7934005821e3ffc5f08ee1031a1b9c7fe81072006121c00246e780620632002c1091f8a041c80184b5047203ac6a988b30b02154427188092296460c8d38815148e425c00290011e4e15943b1925f1f4e353c0c5418d97c2043c7ff80dd022a0cf47e241159dc239a401e8107200612d411c80eb03b2239408a85f50e721d9c3bc87fd10160b5c50e87290dce3ff40c684e3117211ec23f84899f4e0d4ea339000831b024c0839003096a01b40758dbd0b02160c85e8551102a11fc24490010aca3e9c0d081cd03ce06343fc83532931205607590970152291c1f846e7943a1cac3f2803d090e495232dc34f06e614f406689228bfb04147fc81011cd2041c8018fff096a03ac06e80db1b46173c335865b200d17d67e288151cd1043e08390030dce03743cf8ffd020e400c24385fd1ff2043c0858e690bea199c803908f1ffa041c8018487047203ac6e08d6925d6400425984e30f5b16046a945f59f8a202c404872d234e1eb42fa4c418e5a286a61ed25f1ed930d6085889a91cb01dc0ec823911c930b628b8ffc91cb1cb447241859cd206147f44c199dc22f86082889b8bfa3fe23d6c0770472287492f87308dcf3b8408286dd8ce23fe22fec1070ce2400a228c27304f609dc2288fe88473041c80180dd081a08e48028423082e3ff46788ffe89df01a47b643f18f363c9a11cc1072006037411c84251b723ff211cc40d020e400c29b8fff081e500c7fe41118dba492a083c107021a3b8473484ef18f60fc4803810d1cd204447e281071dc2044c7fc8239086a40143738f270bfa50bc2168ffc8bfb145c8da423982223f1436e872b234e043473481111f8a041c77081131ff2036c11c8f27034a226c6d686630f5a3fa2228cdd51fed08e62fe872b234e13bc1f89007021a39a40838ee102263fe411c875b08f611445f04763833a06843b14be189de262a5b3c89d1f4d1d6e8b180ab04e609dc1668fe884731cac8d3810d1cd2041c77081131ff240045b38fff0eb610dc7fe84811b4a49cc055827304ee16ec7f482391fed1d6e8008b670eb63ffa5b3c729227a0fc4803810d1cd2019c0838ee1012604447e281131ff212e4a2c853d0b9e31647fd475ba00217f4397877b0e56469c277810d1cd204447e281071dc2044c7fc875b0b0227a416c8da5149b50bc7fe475ba00a0fc4803913315e217b4366875a8dcf1cac8d381a5113636b43318fe904e60b361668ff689df04347348111102a3f121f8c10d1cd2041c770803d02223f1407586e707e246d4277881500fd13be1f88fff097a044c7fc82b3021a39a403381071dc2024c0888fc501d61ca427787f9039a3e9a1f8c3f1200a1b9c7fe81131ff20acc0868e6900ce041c770803d02223f1421e8a4d0fda400425d8481147a3e9c2778c7a949b043408880dd1a261cc2472ca1d102b1cc40b9867887e303ac089810d020e3b840888fc50dce3ff4734803d085654dc1f8872b234e) (ReplayFast.packedGroup 6 0x39a2083c107002e3704021949f0e561f9492a83c307923ffc1d083a520020284a1f86670b7a401c7f48d6b0bda243a098c7ed2001041e002840f084e3ffc0328e68818b03146b69003002e04064e884dd13bd031628b8ffd1ada400c00b80c5081a04047ff83a3020e043c7348043249e527a087c00516a5041e28b8ffd02023ffc0028483090e11f42428ee1062a01641818fc5033a06d47d38107213a39a2083c1cd002e36f4a4f87290112497c7b68525194251b2080c54b081a145c7fe8017088239a4021949f0e561f94080847d25e24002080c01713b6182c1e440c59ada400c00b874a80ab278c4ee4047800a007626184f88033180c4f24017803a39a402a80471f8a00141ce80471f8a005c801859f00323b8400e8e69007a03b4002819d018a13ec27984c1097e131423d8fff2002401c05483a70e7245fc0a640cfa85e3ffa062c0172006110c7fe843d1ffe0e8c206819d008e3f142cf80191dc200747348a1b00323b8400e8e69007a03b400b9003000a1ca4395913d234e42a4054900708f6131427c401d802e400c6bc801c816748847e2401d808e3f1400e92211e4d02ae0a381290a31007600b900310e20a6a00cc0172006011c7e280ab03760064059801d1cd214748538e1e803b00740238fc5015606ec793816902623db200cc0471f8a02ac0dd8f27003239a40b48f6d003a04c200cc01d008e3f1405581b11f4e02540dd8f270236005c80180050a3a0144438840d087e3ff47ff806d074600647fc84f9098a19a4803401d808e3f1405581bb1e4e005c801859f200a05dc00e40ab802e400c0238fc5000a1d5c73481f90b3e40145178177020e3c9a00ec7571cd1005e0558017008e3f140028dc1030239a40c680050156011c7e2810103ee043c06280cf0e020dc46e08017030200747ff82730bb633cc14c8ff924f20612087c0ab002e011c7e280051b820604734810f031b2e3c9838f27003e05a492d8f6c821f370400280471f8a005c0558101030239a407c870106e200747ff84b500da33cc2ed8fe905220a6408741819b3611848f44101808e3f1400281f90157005c0238fc503763c9c0558e6902d23db40808131a4b604bc6a58578824f0dc473480f9012a3704093837d1ab63fec7fc82b12121049e02e800516fe12947f4915b212a0a44087cff9289e3fda080c017008e3f140dd8f27015639a40bb8595200902be324900681571d5c00b401d802e1d5c00b84d3008e3f14734801d01563c9c08087ed015d041e02c92508203005c0238fc501563c9c5c781bb062a39a400e800513fe308c0fc40af971e102c18a40ab9cd205a47b6925b006a02ac4d8809e815739a40b48f6d23961d8c6e08d171ad2027a00ec017008e3f140028dc1075a00747938177200a10e498d809e803b0c540dd8b8f094a176a00bc0ab003a3db400b8ffd031a39a2055c0171ffa001402b401d8dba011c7e2925f1e4e02bc7348177003a401445091cb1aaa1e046bf409f8cce401a00ec40d0156011c7e28ee10dba496c01680d723960014014801d2002027c2e985f9167e35ec6bf8d54803b11fc00e40aba4be3c9c00b8ffd1a1210e421d900502ee39a204fc2c7099634a202ac3f12009007601e94d70e56469c07980a9185e067404f4017800a005c2068427011e39a200bcee1090e0efc26980471f8a005c00e80ab22720152055c0471f8a035c7348067090e44e405582731b0a1cfc3ea8a1f0b021d040238fc5071a0e4c1398d850e6a3fec06b8dc10202306c14486ee82033fec07980930ff2075c0ea86b48157011c7e291391ff6035c734806701e6024c00280ab033a340439a87e105ca0aac16082c70ff23fdc80381d703aa185c7b687f11f4d02ae0238fc522723fec06b8e6900ce121c0798093000a02ac404880723060b9415582c1058e1fe47fb900703ae075430b8f6d1f4e0e1c80040ab943e027e2c081f880ab3fec04e809f01423e9c7fb84a90676242a00ec0171cd23fe4770801d090e1ce443080ab0cd609cc13b8fe9059a401a00ecc411cd1005e7708487009203ac00e80551fd216f40808ff9015651d439c8017284504062438049008e3f1406b9253090e03cc0238fc50e72202c68084e3033a1604a4840d7896e1e8c8034047800a011c73480d71eda059c5a98f2681d7001484e401982be44fc7f48ff7009e16f4102801881af011c73480af800a34bc92d404783b201dc2fa4011890e486c6804005800a08e4083900301d609ac7e2835300223ff461a8e690e622dcc02187290e561cbc04491a70ef604047d380471a0250540f48ee10b02041485e8ff90aa20dcc0c58ffb0242035a023c0af1dc209ac7e281011f4e067c7938059000a049c0238146820300447fe8239020e09ac61a87311cd22dcc39487e1008e001480181310332227437340af80223ff411c810704d630d43988e6916e61ca43f080471f8a001480181a1021e3e9c800813103321544735404780223ff4002826b1f8a0d4c11c8107200603ac0ce80471f4e02bc08581011ff23b84a478049090e3404885873b0ef619ac80391f11ff603341b982b1124a07ac62b8a3d0b0a12d480284411ffd02be0238fa7033a00447fe800504d63f141a98239020e400c0758e690e622dcc0218d370e521cbca0a8ee101121dec08281e91ff216041b990bd1ff6)) (q (ReplayFast.packedGroup 6 0x425c770404f81f63122021d171000a19c43338ff902b6401a00cc441011d0056a4f928f1991004602d8fff00323ff400880c50b02005c002806f006a04947d3804f021e39a4021801520060554397877b1a0e13ac2cc83031f8a22e47704015821e39a4037805b1ffe00647fe8dc1002a12dc6b59006809f00647fe804f08524012037c0191ffa013c802800500de1034215810080df00440428fa700de035c7348053028d035e7e280191ffa013c8028011018a160400b80650e5e1dec45c83a91dc101be00c8ffd009e004406280051b82166c2cc9003020e488473480d7002a3b8425b930f0606401c67988c9197a01ba042c019009e00440ca851880cb010ca9b405b80323ff40279005002203142c0801708221464094925f1eda148ca2d8819227a1d4ca18887f16ce400200cc0192006016c7ff804f200a21c4734841f0032400c4388e69002226bc770805b1ffe005c50e872f1036013c80280c50b02005ca2d8c3c8033016c7ff804f200a105c25a80c50b02005c0c08af10a8a35ec1ed8819227a00641fd405b80c2001402d80851cd1016e02d942f2005016e0328ee100b6035c23f90010142131c04f80050ce2378c7fc40d7802e013c8028431143a1ccc3ea872f0ef61cac8d380ed002203142c084e3096e12cc8039001113a02843ad8fa71ff222e406b8fc480cb013c8028011002e26bc80181311cd203e4218806501d504c60308005010b10ec045405b875a00440628581000a016c7708303135e400c0428d0681d700444d79003000a0c0c0279005018a160407c84310151021600b840d087639a407c80a900cb0214405405b82463db40928fa703a60254034802d075a005c0028dc11a0e103421d84371cd2400c0768a1d0e5213346b580e9200e0aac68e404f985a0314032804f00b600145a98e69002a12cc09840658b22400a02dc00516a639a47ff805b200612d400a8c2c80b71644062404f8a8e031200ac011018a160400b8107293e4a3c50f4011818a160400b819d00223b8402c81bb036a3f147d381cd002a3ff4027900301fa07a43bc872d293e03ac734404f80223b840e080c51b82013c251908a809f00547fe80111dc206ec7e281b51f4e07340e08059033a03140028dc1017a013c5f2908a809f09cc2c080171b823fe407d81e90ef21e0c02d908b1fd20a440278ff7040a317a00ac0111dc206ec7e281b51f4e07340e08059033a031400a942f00ca02ce4388e6880cb3ffc2c080171b8203d40f487790e5a01947f492492a42107c7fc900517ca2202032c4a11b82016a00ac0111dc206ec7e281b51f4e07340ce80c50b02005c80180fd03d21de43968065002a39a429b9276802b400c0328fff096a004477081bb1f8a03142c08017033a03f400283cb200a105c00a4065800a0194a648e6880cb004477081bb1f8a06d47d381cd018a160400b819d200603f40f487790e5a019493b40a988f6126c33c84e280cb06248014011818a06742c080111ffa019473480b31f8a02a4801818d031310c40eb40a981523e9c0598fc500ca39a40088ffd018a06240ebc5172009062604e80ed033a160400b8005285e3ffc20f8a1d0e561cbc8d3877b03d207447fd84c3126e24747fb86631ff102a60598fc500ca39a401e80ed00223ff405180c5033a160400b800502fa22e40e387790eee1bac39691a7143a02a4206847b139a16943cf8536816701940088ffd033a03140d78fa7187a166473480b3200503460e980170ea602243fc871d03120aac1ac830106ce3fea059c1d3007a005c2198199143a11ec23f872920020224a3685511a36027a032c0b301a2400c06280111ffa019400283cb200a06742c0801702b23ffc20b84b5002b00544218f6c802b073c2bb8523002a1dd20acc43b1a110346008807d90e23ff2032c0f310e2400a008c01101da03bc0598e68802306740628581000a01f4802925f1eda03444e580651e26400c7ff840d096a0042068c19d0b02005c7348d372006167c7e285770ef21cb4934407d987a14bc024819d018a160400b80d10a463ffc03e81af1f8a15dc3bb91a7015211ec24091f3200101f67d3812103a613340628049033a01f405487350112359c0c5407d82920834024819d002e36f46df84870902122c8019001076a16643f6943f1cd23f142068cff10de519403e8f1481a30314297820d0092067400b81d70fe61cec06880a91ffe11ec2409001211a15448f98fa703a605620ebc19d018a160400b90b10ef621fc2bb8fa7035e3f12068c3a3082201242c0801723b60fe41fa94312006173c06884bd200216648038fc51a2209cc51c8ff904ee0ce47fb4199943a03b469841559cd2005c0414015a27a1d4c1fa801502a9063607e8017007a2874395872f234e1dec054911d117211ec2444185899a15eca749000829b39a400b80858e5a0212083c00508f6121c1818ee082033c4c73440c5820e3ffc06283ad0202341a062c0c5020e3ffc70c90cc820f03148028d6d2006105c080818115e104060628d6d020e0534080843b0ffe10042be4101818a40146b69003002e3ffc08081818a4630f20a6ce19219a112a083c0c5200a35b4801801716d20f5c3378ea10d163ff422a86cd01564a340838fe902be1b72083c5bd092626b2062cd6d2006001428b85131ffa031423d810716a6) (q (ReplayFast.packedGroup 6 0x6940878dad009e079c1398ff906e228e2022c0131ff6074402d900500de400404c80111e4e0afc0578ffd01523b8402280ef021e03cc059811180ce0442079c0a91dc2043c0578ffd00b64014a17841d1ffd02a60578ffd00b600146e080a9081a021480184c3171626bc25080f28153004c7fd82bf03a2016c802806f200202640088f27015239a4033803f01ea04468ab9536815302bc7fe80131ff60afc02d9005000a37040ac8fff00da02a480184c3171626bc250844501e70d2c0d6908b09e902a60e8806f2002026400b800501fa1614a3f8c6b0faa06740548db6819f01bc80083a500223c9c026801707861f8c3f487e106c2118c0a08551033a067c9648fa6815f016c0089380813f01bc80083a500223c9c02685eb078616f423d82eb1fd10196033842b01ea455c032401380b64014037900100223c9c002809f098624dc7fb80131ffa01341d280af1cd2019c21580f500ca1ca4395872d0fc21f941e184811dc2026c49890070e8e44240e681cf0aa23e9c88b8f6c815f004479380131ffa01bc8008017000a02bc8038f4d12623b8404e84811f46031608d8fa6815f004479380131ffa0134002809f098624dc7fb81d900de400415c80af123a027404d8fa703862f5c770887d090228f2057c6691ff1004e04f80b3013e016c8028013083e033a009c0f500223c9c01f8005013e130c49b8ff700b64014a9b872b234e004c77081a5014e198c1398ff9058a35da009c72b116a1ca43c8872d01ea0044793803f00ce001426189371fee0d3c0379001002e026c5c589af1262245c48e8273033a401c8d882ab1ff2098c3a382652156004c0e6813e813f400c002810f1dc2026c498809e810b40142068423082e3ff46848ffe80b70214062805b015e043c0948536815f0314002824680b703140088f27002e001407981111cd200fc07a807f0e56469c05784c30b2213d423d84a100b502be00b80111e4e0444734803f01ea01fc39480851ffe043c770811d1eda073c057411d81e6043c770805d0136031457880851ffe01bc80084b9074e005c0088f27022239a401f80f500fe1ca489e83f70d6601b42978099000a36f46df8dc1015e07341a981d11f4e3fec0958d9912620c7480383b10bb200e41008705023a047c342941c815f026c037900109720e9c89e83f700da026400287f9055603a426880ae822303cc06280050121043e0088f27034a035a079c00501e6130c062813109f503ce0379001010a3ffc25c83a7018a3ff409880f3021e0fdc0368099200603f408885cf0556192470a900682633ff4062806f200202147ff84b900223c9c00b85810b22400c07e847d002a138c7348809234e425c094c51d1dc1043e062806f200202147ff83a709721fbc8bf880b01e616042c8900301fa11f427140f3a30601bc800800501d6400c26184f508f6093423140eba30603aa062c0c5081a01bc80080851ffe0e9c25c806d00223c9c00b80050886111c8018e6901fa00fc03f9171029a1ca489e83f70ba624c47fd81d129ea23247fb40c580de40040428fff0972005c7fe80c5089239a407a8da3298a174a075c24d1cd503168019171000a19c43338ff91bce401a042c06f200202640088f27002e00143cf8ffd009a0e94042900301fa12cc23e80c5081a11047348015293e49ec2c087290b7a02243f08fe9030a19c47d38ff9248a046c0e686450b5e150412d8ff6818b133485b83b700221e7c28f4085899a1644638406f80223c9c07980c51f8a03ac77081a501ae52340758ee1018a3f140088f27034a035c0428ffd009a03cc00b806f08f635e473491b5033103ae0758fff018a3f1407980111e4e1fb47b7840d08823e9c73484750aa2431a075c0111e4e03147e2810f1f4e073404a84c901d61264801847b010a3ff4050800502520aac0744129881e12d41d1806d01fa01343fc91870fc645fc1e2410f89920912075c4c901d6400c0628fc501e60044793810f02523ffc84687ed23e615442208fa708ea39a2094c0c5002204a47348d9b27f20a4c2b2935a825303ac80184b5010a3ff41d1806d021e03147e280fd00223c9c0268457002e36f46df949f1b461ca489e808914761acc09485810b0615ec7d38095023607340cf8873031619143828c5b0a020bbc2d690dc8253005c0759003096a01b40628fc501420044793800501d20aac09482451f4d04a604a81cd033e2e1a087c0851ffa103420787ed1ffd03ae03780f2818b03cc264833c810b03cc0088f27018a3b8404280d7034a068c7e282c91f4d021604280f2818b03cc0088f27002e001424d805d017606740878e69007e0314206844301d6400a062c05d000a126c05d915b01e637041f48071018a400c25f859d09e90316002849b00ba02ec0088f27021e39a401f819d01e603147ff8017083603ae07c807f0e5622d4075410f80ba001484c80f3802203cc7708ccb0ac2004428d41078b3213e2080c005299103ce00880f31eba1482079c0111e4e035c0ce81a31f4e159444e803504bd035e0088f2701ae040408380f308f650f2079d00301e600447938045002e2e0a083d00301e600447938045002e400423f8b828203400c0088f27008a005c7fe8d010e721d3c075c14100223c9c06bc11902361ad2062c4390fd9021624b806f897e00142c884f880b7) (ReplayFast.packedGroup 6 0x281c093854913162bd4578813b178e20b4881920f159104a609390fd15662a6c503898b23161eac82e8aff262e2bea093c15d15f9047e3118afa823b0d24831411b826e039208cc6bb105d044684d8b5681e31ae435385c8809b08a42d4862905de0964469821d24ae1ec43d5804d0bca20e48dc828104fa186c30f8d0501e2068c24082bf097607548c8410f87ae13ac8c68c311db2141c459930e820f0b6457641018b3e3ae207fc8a315b503f628e808f2806326a07cc6db06f60e041a790ff026e141c28c87a702fa159ca3583af0f1d03ce70b85490d4903ae61f89bb02a22f6a06cc15d167d035e3218af281a326ac65b40cfa0e64362062c13b14d502ee41c8dca808b05742a5804513b6151c2978983294e27cc4fd862d0ade4cb2022c04502ba152c05d830713f102ee2a5804507ae05744f289fb0b5218ac4fe8b710d5e4cac890887508ae447ca0689a3072901160ae854b0a8e27944bf804513f218ac34f89fd16e2348a022c15d0a96151c4bf89f313ca14bc05d89ef0dae14044c186a11826276c022862313f5011636b8ca1008a2d3a05dc15d0a96151c4bf80bb1062260c35089fb0daa4a9a05dc3db1c0a141c0ae854b0a8e25fc4f9852f01764c2c4c181470d42049430e856713b6115c9658b3f1b1a27ea05dc3db02ba152c2a3934b167e27ec4bf89e51306188c3508cc313f902ce1a48ba2815f0f6c49e854700be02aa054c30d02c1027e72b808b82ce3912042c5b30b95020e5ad8b9306aa2d8203fca9514f608a455e407d9a8e2cea037ccab1329017626a91ed0a3d016e12c831b22a501462ae8ec0809f390482084211d11011e1a7881e808b134c22b90d080870d2c05b81c911d1006600c8ded00520cc401482e30c162b9455e8ef10d56265458a853b203648342a384ec80330b8c11b8d8928f20cdc7f7401795521a848b48ad4802b301c17d87ab0f6e46e41a08aaf130e439456540119ece39840b68fbe801734648fb40058dda1ba46c88dba800300147fe8001002a10dc0219002800b005420680111e4e0064734803f002e00143958082800b00447938017003239a40379001074a005401f840d063e3fa40058fc5000a1f9445a83c308f6120477092f9033a06c406290f6802b002c7e280151002400a00ac06f200201147fe80191cd2005ca4f80150e56160407540459a12000200cc0010202006400885208033000400280188003002c7e28001008e496c6e9812f0b2a0112023c001002237048e58d170a3501169ab857880033ffc0058fc5000a3db402280010a4640141ce819d0eae3b846bc80d680033ffc0379001074e12e47b68001009e0ff402385cf0cad011e7ff806f20020e9c25c8f6d0002013c1fe80470eaa460c23285ab148e50c4206804500223c9c08c806d013200146de8dbf200e177c30882611fd2012c384820700a2154c7d3405180de40048c18a470aa21034002944116b1011e03790011ffe3db4000804f286210341d384b9008a0044793811900da026400b800502ae21fca5083011f4e3fec1308fe90096011c23287fd0e1a08146e48ff6808f001404e893100de011a027c0111e4e01bc80083a70972005c00287ef0fe6460c858846502ae21fca5083011f4e3fec04e8931008f37248d840459eda3ffc037900100223c9c00b8e69007e011c02780452861013e73484211ffd011e0278e6900023db47ff800b1f8a148c8028047081a200429b404780163f142ca80111e4e00fc03790011ffe0e9c25c8017008e400c07c807f0e5244f43f09459148e014423240479ffe002c7e2806f2002005c84380470aa212845238ee10ffa1cb450e404f80223c9c7348f6d00de40047ff84b900163f1400b8ffd236a013c29190050b2a016c6b6900280b701bc80084b9002e527c07c87291b461f841f58e6b00a319042a891eb200d011e0058fc50b2a011a000cf6d00163f14002847b0002400c2618106809f013468a80458fe61fdc858873301b24f6a000c47b00223c9c08c806f20023ffc1d3806d00163f1404c8017000a11fc23e8ee11ffa0174081915b0a4e06747d381d3008a03e407f8e691ff21f4c1438295200a3fdc7f4852300020814388404583a63ffc0058fc500de4004022916b1dba0aac49984d1200e0acc15c8ff9050e3fda022c1d309a60044793806f20023ffc25c806d00163f1404c801727b6148c80287d31cd214dc01f807f024e03443944013807e54dc8e686f0801701bc800800b097212cc7ff9003015e2932005c05b0016004c04290028027016c802800b086a39a403e805b200a10a4005c045200e004c7fd81d100b640140379001013200447938005001639a401f80f501160442005c045200e004c7fd800500a2002c027808b9192306a005c05b00de4004034800b00da3db47ff808b200605647fe847d019d022e0368fff002250bc21f802b19f10146268805b0022370407e80ef01f6400c7708ff9144a147470f9142809f011480384d100263fec0e8805b200a01bc800809900223c9c00b8005230e492c3fc87e7234e1dd40548ee101360144027819d017611ec07482c71ff20dcc0f685810b0a022c8018829088a3ffca168ffc809f074403790010132492c8d387f90eea02a477091870fce005c635804f19ee16047fc90031486111404f8ffc815307440088f27002e))))) (q (q (q (ReplayFast.packedGroup 6 0x6746b6857d0992133408b81a1092a0efc0328d9f1bca366c7494117822e05546cb8fbd190a3eea0aacf95190a3e4208bc52322ca3eec08b819280eb005c31684dd0036193432585810d5e15c40aa85791ada15440e481e103b615f426484cd1c26382c04c806d074e01d20e4c581002e35b426e819d05aa367200dc5710d5e160400d41558c86006e5978d6d118e387200bc1d7002e006c0aa8b9503ee21d49958ce5039233520ebc017003615c435781d70c46190c9958b2f10ea1a7c35086c128322eea0ebc017003615c40eb862b199a060ca0c884726f21bdc36083bd06aa19944168c772582161a0ebc6d31552075c350832683af27b44fb81c98d3e053200bc1ed0ae21abc36980170d3e18ac0eb8727165e20b41aa8643178e07244e140178036055400b8ce5265621e44188bc713f1005e00d81ed0ae21fec57b84e10a62035c2c387a1105a0d5463b8e911712005a0fbc1550ae21b4c36081d72832333a00dc01b135207b400d92cb02aa2cfc919887910622f1c43a86c1283227bc0228716803707b42b881f709c214c406b8587105a440c0ce8aa90036483a0fbc1f706aa0d6c0aa820d10ea4cac62e8be924ca325a106c1ed22061d7c2b8818d03be48ec554419fa82e067c90741f7841a22ba0f6c1ed03ee15c40ce86d3043e088c5e9887510f2075c41889d6844715c436982230a6a077c933926517e1088e93289b2843f15c4369821f0c2a318c0eb882d178e26fa10fc5710da621d443d81d70fbe313c63142158a62336a0f6c1f7033a08540f685b10d7216043fa911a842b26a40fbc1550ae2276c65781df24750556369815483db07b40fb8c832466083643c8831178e06320fbc1ed0ae21384304853101ae32b20f6ca570c1229220f3c5351e15075e34f8bde83ab153437e86c716a21b3a055c0ab0a4106b6196840283531a8415183c70dc20b5c11287c927d20a82078c5b101e104c65628ab515722afc8958ac10c9e14aa00ac199002a04c45848b0f035226a43008b0683532c24581818d01fe2c042808e6f0a5104c600a856b1652220c5888b250c861abc2b586f310ea440c41780e50d7604dc8c48ab8802b152437e8507026216ec00a8c17109618041e740158a0e04c40d485491c321fac08c818d1c2e47548f181af1bf61bf42a4805302ca05f409b85751ac60cbc0d681d5152e2b5460380150e1e0d3c4268a7c83ab0bc41ad87a7153d06b60be86df152a2abc560801505fa0d3c4268a7a826306a470b81370a92141c70c818d0fd603cc0d68ad1162a04c417890fd157906b670b85491c32141c3f591e30dfa47540d7922f289204942ba8e851ac61b6c4d4807107aa34342e184f718f220bc06d868d0d721aec129822282632a9458a8ae5241e1abc1aa81310f5506a637e85491c2e014c70c86db031a2c3c2b98a19028606a459d89a900e203fc549925b163a14e44a086db0dfa06dc0d791e3259e28cc2e185e6835318040d686b91681063608a81d5031a26540d4898d0ade18043068993132e4e3c07f41a983aa06344ca81d70352073a0ebc1d7031a265454c81ce83af04540ea818d132a264c2b489910ff635120eac1e70a5e06344ca81d5022a18044cb86b9035a075c36341d5831a26540f6818d03ce14bc4ca81d5131a18c434f88870c02265c35c8e95041a26244ce8207130a18340d681f701fd08360c689950c02265c35c81e70a5e49820fbc2f51d4e274a0f3c115031a26540ea898d0c621a7c4ce81f703cd081e369883310ea361a0fbc18d132a1ae4300899683cf06b40f3899283db182c4cd41e7977e336a0ebc99312fa1bfc0eb41d5822a07244c48983031a265434f899d0da607544c3835506ea25f44358dd883ab26740ea8993130606344ca898100de18cc6a68119130907560e481d512fa075e4ce86d3131206344ca869f0c563c3c1aa898683ab06344ca862b133a07244c4818d130e1b4c4c18355078e288403741c9831a26540e4898100de18cc0ea8982839305744cd81c912fa06344ca869f1d2226444cc8625130e05344c741c9930606344ca89990c4a072403781d5878e261a0e4c18d132a07244c984e7039f183407f41c9831a26544cc86250d3e05744cd92651d2226144ce89911056261a0d6c60d08b603fa0d4c04512fa15cc2b691011319063608a818d135203fc304899703331ae4417418d93262674369818d022a26a407f89830d4218244cb85b1261a304c4c6418d822a26a407f89930a62263a0c4caa50c0a2a9a0c2d0111d7904b61ed8ea2815304b405441818b7231fa0adc1d328d905669a18baa82af1b5c5d741558a6617a2029c05316d9053636b855882831af460a413f8da60e0a093c62f1bbd047e09d8571035103fe54d80ff15b6049c5788ac905de262c57f8f0324ca2aca07fc98b01fe2bd45648af103ca3bf457f40ff95fe2b24578811f0d5e03fc0ec81f315b60d543ca93ca826341743d740ff823e049c09886fd01fe2a6c57886af15922bec32186f310ea1b1c64086bb06b62aca098c549024d03fe564811f06922b6c1a58af101fe1ea2097d1cb1ef904ae1b481298db600949f5411f823e1a8454d411f82562bd40948adb140e078c57f8af10d5e15c4467811f0dc2162c59787df06f104ae4c58aff02522b6c503812b1566359454d412b8232049a094c1291536) (ReplayFast.packedGroup 6 0x2afc59682ed048e07cc00a806721d501960128137031a001c29c80ff135214d403286011655019e6af81791a05019603286ff009a43f401291cb0e9a41dc310818d000e14e407f89a9048e00543008aa5183e2cea032c025031a001c29c80ff135243f402bc60115790136012818d000e14e407f86ff109626a487e815100932af4020c601157d001e1a4818d004a1bfc87e8007249a26a48e586a901fe01040a88609157d0106724840908423e4a01fc6b30d6e2afa003c03f000e2c1c37f86010d8e1ae4584403b8472062400ecbf91669001e87e855d00ca00740268349033a087c0c6802521fa0dc47b08041069e0dfc7bd80fb00ae001c7b580670eae392405982911eea119c11687dd19021ee2003c37121fa087c01f801d06fe01347b08f7b01f6001c139819d16d630947b88e4901660abc14e8072800f09cc7bd819d01b602b476080671ed622dc7b882af14c60b6c01d8007009200f43d2823b1f1e475c66981a10485019e7608f7b044a2ba45dc829e80af007403384d3046e3dac020834f031a009402b8e290ade083403e4057803a35cc01f863d061d010600e804d069201e402080670226015c3ab8b530395015e00e804d00f201041a4916f00ce04d47cd803f13c2083c8a1938f022608dc7b5818d126a02cc02b871280cf08dc7b5863f1f321374714405792f2474c7ba81b504f23b02020c04d00f200747b08d73033a09cc16f804100d23dac03380571c9202cc07a829905123b047ba80a7040a2242033c04d00f20b7c02b801d009a35cc03c80691ed60b7c02082731ec23e2c0e88d7103b606741b88e4900ce03d4059829905123b047ba8093014e0adc39e87390e6a1cec39687f90ef6286c22c81eb07821232059c01d1ae60472034c6ff052e41da020c03b213a3924020803d1ed60a547604065803a01341a490fd152a2af4034855d1ae602cc03c806504563dac14b90628167007487e855d23e22b0456286431f35019600e804d21fa0d242ae8f611ae601a41398065157a067403c906305323b040e580ef014e2d4c39c8e490e5a183450d4069846e01fc8e58f6a80cb007487e91cb00ca08dc03f8f6a80cb037406d90fd069201348b786ff00d100761a4804d22de1bfc87e801d046e019406d80dd00d30dbc6ca4065803a08dc11290fd004a06340a88a950692013437f8c250f9a41dc679948f052e05f41cd834f10be2aba00ec025031a0d24026916f007e1bfc87e801d0c7e2fbc0328069016601e416e890509ed02ce10f90fd004a06340a88a9523f203e455740658dfe18fc1a490fd01b6044c52a401d807e43f4012818d02a22ad40a4804d1d76019403c801d02160b7c03f8e66803b01340ed8025031a054487e803f156a3aec0a5837109ba00746d08c2a803b06749118057003a3a6202bc05716a61482034c151029201fc7338fc316a6059c0b44065869e15bc87e802509ba1e84562404d843e076c01f818d004a1bfc87e837103b20e041c791cb03de07cc026806502a23aec55a8ac10daa30aa032c273033a35cc7c58f7b056201947b587071c9201a4039ced51d8101a614e828e80cb0ac46b9819d031a29d47608757037606c414782911c923d4407b8e72809b472c0ec819d031a08dc0268f6b1f163dec1588a751d8206ec8ad8520809b08dc0ed81511d762ad403f8db5185500fe1a4821f031a009437f90fd06e2472c0598e11225a418c11b806507020e3c0f9803f00d2054454a8abd117a2b045578a7b00fe16a40268ff30cd2203201fc237033a06347b58f8b1ef638a41588a751d821d5c0dd81b10946129424e8e4902d23d445148f9900e600fc630819a80cb1bfc0598e11225a076c11b834920c643f401291cb031a09140b48c5304b6096435b81511ed63dd40328a7915162a3c60391890b521eac38c84ff0d024d9a032c2051ec2087c0c6827504f23dec760837f243e128c8f184a5093a2d547248a291ea23e3c15b82d10082019212cc23715822abc53d807f04b23fb212dc70b27c601e2122c13727b21d5c0e54169846e3c34792815100fd02ce1a486ff0e6e143c1224025804a26a458a86ff1096180458b402582d20d2437f80ff004a097c39b8691280d009607f816906922a7c37f80250c1a2c54926918f162e02cc5428b190c8216ac09b880d159505a637f924d162e2a7c87e8ab71416063409d91890f6620c412d8b1302d2098e30480fe84bf183458a4169a71e05a212dc25b15e2212c0b4c9a902d1096e29f84e108bd00ae2038cfd0055091e0f9919e80ab3c2467e8596804b0d2410f90fd0db60094094824508ee1aa48e583810f26235402a42458d521f3211cc15107e614e42048f9309aa3d02111c49f09e5038e0718b3a843f1bfc36741e78a02079a106c5350f4107de48990b683db2d4441741e1a4862aa20edc69f1c7d075e1f08dec839300949ea40a38b162d3c0ec852f03961484051885a82af2084067855502ad06867248f710876175c7c941938c162cfa0b4cb170c022c52070c0e11b8e1be20aaca051895045e54182d915b901d69aa8a8880cb073404a80651f3239247cb84b3212101960e6809500d205b40908e991d2e0e949be401b9eb639540b48f18802f15c435786d30b02005c31684dd0036191c325864d00ea304c393886917ba162c29a853106ba20140f08dcf08f6)) (q (ReplayFast.packedGroup 6 0x26404b80a9109e480c07bcd251bb502a603d80a881eb1bf40d8944917de235a054c0f701f202a44d4863c815303e407b938f11ea153404c8093012e4b3c08184e90b32042c0db81b91ba603d421f857f0aca3b9c92380a8821715349c7810b03824fe4707801f24b603d649a80f51305042e47a80950126025c76385bf108a0ce476285d51da5040e96788f50dfa02540498097289207c414781b31d8e16fc46488451da63b142f1943f1d9903e607b86fd186103de04a8093012e03dc47688db11d6049c3cc91b91c0623f207bc54901f203dc48486fd0c12493447a40f9812a026446f88dd11ce03a43e38137104a385c2af88e081ef024c04b88e70f8a179409388c481eb024c04b888f1112223447387c50bca049a03dc07b00fa03ce2a4800681df4b445af40b38f8a20e404b897b013237bc4b940ad91ce23e203dc07b015a02cc4bd807b015a02cc4ae80950132156c4b98099213502ce04a80b301de03cc44b88d1104e1f24473888c81e703bc2b4827f013202542ad8095104e1dcc3e4811f11ce001c07a854b01e62bc207ac40d121a03ce04c80cf12021bfc455834920ee1aa40d640ef800e14bc04c854b11e2084c47740e99be2239a059c89911e6001c37f8095012e152c497891111ce08743e187c50f8e089486d880310721dc4907811f026e22b405994b312b2381c4ab40b38132024c49c897709b207f413f83bf1c0241da056c07b12a6252404a809915462b3c47387c7104a157a03dc07d117e01ec45d80950132025c473821d0f861f1411290db100620e49078dcf026e02b46f78e07128e52cc4b640ad844a250c74894b31bfe25aa03dc099012e2a8c4b4807b12cd02a604c809319f63b8a03ec099012e25ec47c8973123e01ee473896f0f8901e60f28e0880e70d940744065913e3ada017d25d055100b6017802d00c901a6984823a80cf259407f40658072150c0a34057938a29b2028d0eb05de2b5a026cb95280a00dc5c8403fa4820e7a01dcdc5169500ae9c9866d19810096714806f03be196200ed1ed01521a6a00ac0db24c5001e01286ff21fa063400380150a6a14e407f89a91096076c01f801d16d2440434888f718622a8c01d8aba803b00940c68015003a1bfc29c80ff10962a9c4d486011549007687e80250dfe063400a853901fe212c01f89a903b6001c00e82ed0056013409d91890f56014459a8b23167a1b5c2808b9880a300940c680150a7203fc4d486ff109618045908b37176a0102026ca6105da28445098a09141a28542d3845d181d010636b847280770bb45078b1f165a2cac09d91890dae14042d38c288057019c87f401d804a063400a8535000e43f455d801d01e6141c3f58e18803b43f4012818d002a1bfc29c80ff109626a40984015800e063401286ff21fa00541a3801d026e1354142802b00ce00ec27f8691231e11dc0ed804110222ae455a87231581010654a81e1191500ee00e86ff000e0a143bf802521fa13540c6803b109609440208a95154e05440348f708083007401d89a90dfe212c0268015068e00ac0338a51004a43f409b8fa910ba4d34098403b803a005437f83470056019c09b804d031a009487e803b00822aec54a8ab9156a1a8436b8c12808301041699189163e1eac407895b166501060a88aa11546077c86c875d02f500ee00e8a710f9a1bfc00a83470056001c7138c168057419c34887cd0d0229c200ed0fd1d9e43fc00a8347009a001c0c680250dfe43f400e815100763c346b9813b20ce2a8401581a31d82040c290402b82a23d444108aa3032a1e2a00ec6ff003a212c87e8abf0dfe00940c6804d152a04ec0158056803b43f410f86ff004a06340268a95027600ac55e8015068e35648338ab51e1a053c87f8ab904e60dc407f83c11e7a500c49a8e3903b20e041c7807b0ede334479882b106be0b6a00ac04d031a009437f90fd003a3b3c00a8a95027605a4015d24d13522afc07f802b2551005687e821f004a001c026801d1d9e063437f8151002a3c3409d803b071e0e2c7bd80411d82358498340419ae6029413d8a9d18723daa01dcf0d1ec224d40d2875700a100560c6815114f204ec00a401d809a001c0c680250dfe43f409b84d50efe0a144288065008205447b5801d01fe493401d401d8efe214426a818d02a23dac1428065109601cc00e8aa680e713540c681510efe212c1288f71050a01a62eb85d51f2626c47cd4041a1fa1bfc012818d009a1354003877f050a21440328abd00d2212c0204069a1fa001c37f8025031a013426a877f050a21440328abd01fe18149268abe80cb04dc92689a919ea03fc203850d00ca2ad453d8ea9157d01960a8823928a63b02026c007031a009437f90fd14060544026813709aa1dfc03288511ed6196492689a9142608e407f4065800e00940c690fd1406054402684d51ae604dc50086ff068e419c03380651419019e003832280cb1404408404d800e280435090fd14060bb4012818d21fe2834026813d027201940728a0e80cb054435b88a9114e43640ab80cf102e0eac39290e506120aec105871504ba1744121404d831a280c0a880158aba3c32003c6ff256e00940c680070a7203fc37f884b135214d400a8053165618045964015826e013487e802523960634003853901fe1bfc42585350e9a41dc3108065154e) (q (ReplayFast.packedGroup 6 0x3de1ea83e7150103c60e383430549030e550811903da03dc061858102062ca435080f102a2046c98982d90c5e0d5442a949881e3046407b818d0186079459481e905da1ac41ab812b060a2d94112823f196626a4078411b823207b45ea41198206030c0c68b2903ca08a49fe8acc81ef03dc3008b2281ef063406181e5165203dc1768357237a2d943eb905d226e2c5a07bc1ed03d2054460289a904c5030e0f480f703da030c0a88c0113521bf42a480ff249a0462061c103165207a40cc80c319d2046c8c440c3818633120cccb290206066416c9305198d06660cc81e88233182460240f7963e040c11485bb04e60dc408c823701ee0b8c1978fee82a307b4601412b85da0d5c38f410382062c7c0c681e516522c4477e8acc8207040c0a880ff025618340f6415183d2040c0f0812b825607a41b8832f1af504ae0e78b29031a333460181511965040e1b881e9034a16ec0f681030dfa07c4038803703aa04aa0f8c18d0b7607b45948b4d05da2d341ab8b6516ed06a61aa81a883db07b408cc11903d107b60f88b210207040c58f81a5006e2ca410280ff274a2c0c316856f0da61a84981821513b9040e0f481ed16fa2ca436986a106e206944cf81030a7e30ac1838b6e83e307c459081fd01fe08164d481e883fb18bc59481a503fa1a8458f84e1042a2c420fec307174d07c60f4837102ad02a66b780a88087010c1a241eb89b603fa0d2c18d02ba06920f0c6bb08b506960d28bbd165207846378a67027607743ed8c46834b07840ab8b2903e206940f08c211482005c63341a583e2069451381eb173506960f88a0d040a2ca40f181fd0c42188c6228efd05de0d540d288ff0e3e0894659929d13d507f635086d303c615c40fe420583c615c4350862b165221740fec1ad159907c655181e1159e31b452f8b2906aa23fc4f341ed935203fa0f0c1e103da00a459341eda4ca07820f5cbb1002e2ca20f0c1e103d3057459341e1800e15245888aa1163e07840c6813b141907860c68a0d05a62f1c4169103241e2f52087c10f1c5d07463d5910320ba1f6446186fa838318243078b3e8373108c07f41938c02064a0d8cc550c8631420d6c3550765010e09b804283570bbc2ab40958c8e1ab404a41a785b250020d2d3a910d621ea04ac355012a4ea20a8c151259a1eec6fc4133a95a240c09941a38d42081a0d0c6a125f6436c0a7410b827a1c044b1807114fe0bac085419b8696215a020c80f0f6e0bb402081510612177429640fb81f600320c4ca2b01fd03160628aa28307153c27989c908d240ea0bdc349181251aa0b4c18d0117022c07f404f809e03fa0afc1df030619520abc1ed0e41053e36b8d2c810b0f54042408b80ca1d142198419011638d20a5c5090da104f61dd8e26826b0ad4a0185ca801b003489d4131801a441a093cf171335041e0838a9280af057402b411f9c7a163208ec6430de9042e31c83bb17d9040e5ae935f16f903e683384f28087010c87c8ba481ef4d7454340978c5e078c04b40f584ee09ec7f540cb868e1bfc8d491ab000e4994344852f01960e7c1cc82df069e03d407c8d7b02be524c0c680e30c0203da07cc26129260af207ac3470dfe49948e580cb07320d3c1cf80070a5e46ac07a80f7031903d682880010baa063432b87508197001c29791a90d121a1c93291ab0dfe0d1c07a8397069e032c0c680f70c02182407180ff0c72171432b844301d103de55f8b41162e05445b28683270503d68d4868701ea0a5c6ad40f5a35646a43448007292603be2a582bc81d303a4759901c81d3199c6c740cb800e153471382bc81671ac491240ad94e6190c53b4099826e010a04bd4a926dd02561ec939081272eb451680a5169501f61c081fa80f720f430c40138d0e1a3c4db815d0bee1d643e7400f8dda1294626400d82ba003c00688b100f624b40098961012a026404989510a0206ac0ee88a48027003c490800d001e22c4007807d012e25a470b81370025025e00780971b9a1db48dc88e7001e23f204bc07b1259003e0598099012e37bc42087c9001a02540078e03015a22aa007c07b001d02b604c80971bde21043e48773012a024c70188eb031a077405640b380f6025404b8919124e380c1aa87c9129621ec45740ad8276069a054c54719110036006891f001a02cc056400d80f6003405440c385b20cfa054c8c5012a025c45f88d91c060d543e087d9119643d4442401381d223f2007c90711ce23b2006c19d00f6030c00680cb012a026404b85810dfa02a41a580ef225a4b3c007829101ee3ebc0da81b11e563f242a480f5202616942068175002607a47388779088a1d3c258900e81ef03bc37e912d26b61bf4077912d25e20d2c9678291012a025c30385610aca50f492d8f4b1f5a025c04a8fab231a025404b945f1f6214742078e4b112605c42a48fb2801f1bf4077912d001e26e46d7856526b636ba007c0930132003c2df834b01de4b3c14682891dda09cc2c0819d01ee3bd427e8edb03e216644648eff0cd63c0207bc5630596429435d8a4e801f0d2c07786fd225a003c04a809325e203dc0e38ecd03e2491c7628595119250f47688ed314ca3b2a07bc56525a22d62077c0990126025c36d884f01ee34cc0778d3e81ef213c90086db016e03dc9eb8271010e039c69e40f7909e026404b80f68153) (ReplayFast.packedGroup 6 0x1a610b8068842b0bbc176821481fb2fdc07e42779fd63b7c13b8ff083b309f41148a82834705ec0c381a304a906460bd8255040e2f7408740f18322030a03cc03901fe02dc09880f1047e2b3c146853103b220b443a90c105721af403c80c30db6141c1e88cb9123624ec96e933f0322370c1f2407980f204520ecc03901fe02dc31286d5106615a406186db0a0e0f4465c92dd1502064449f860501b103c605b834b059e084c14483550f523bf430a82d703b221d43e080f0859f00e41a5862510ae0bbc021822d044a0f1c92b8569077e4f3c0614295a2061f0402042618ade2f72006c5a90c4a1b5414a824504f2098414082870d5e15bc09f822105de0f1c39386530ca204dc0259071044e0d7405185050a06137c00642cd807203fc306830702bb057459c40d182ba03420d2c15d034906c60ae81b0859705745e041d582ba07520c1c15d0305024e0ae80928077057401d412782ba049a056c15d015900ae0ae802a80a3057402840eb82ba03aa041c15d01050b260ae871a858f057465a42c582ba2722161c15d16090b060ae8b74857f057457742bb82ba296a15cc15d16910ade0ae89b4856705746c4428382ba0a0a158c15d12bd0aae0ae8974854b05749a942a182ba2e4214fc15d17290a760ae89448537057447d429782ba253214ac15d12510a460ae892a851f05745fe428d82ba30fa145c15d196d0a260ae8bb6850f0574613428182ba31ca13fc15d17e909f60ae8bac84f7057464e427982ba3192139c15d194509c60ae8a1684d7057452c426982ba29aa132c15d144509860ae8b9e84bf05745ce425d82ba2e5a12dc15d17cd09660ae8b3084ab05745a3425182ba2e12127c15d1725091e0ae8c0c848b057463e424382ba32c211fc15d18a908e60ae8cc0845b0574670422b82ba307210fc15d187508760ae8b5a842b05745ed421382ba2f3a105c15d148908260ae8a3e840f057456b420582ba29da0fec15d161907c60ae8b7a83db05745a541e182ba2a420efc15d145906860ae8aaa830f0574575417b82ba2b0a0afc15d14b904f60ae8159027a2e520acc15d280904c60ae8b4282531a8404b404d82ba0132091c15d19522f3a085c507018503f617380fe819f350c28f4073826e208a035ce05018500be6ab869a805312b425784bf25de22044e7402180521b941a4802105521d5c01486e506920084150924711161b8c13983710f0a100c3b5806b055e00bc127839b2366470c1458130805f1b6c1c0935b010d0086372802915f20d2403986bf005e00849744073816e1d5c0ac402f8dca1afc90081c6805300a436d87070eae05ea014c4030db600a40678087218e03f403980ff005e09a41f489a6805f03f41a480870db61b9401782a525a236cc72d40fd86920e3c14a87bf038d01ce36d878500724d6469e879d099619ac3e74029806e00a40398087019f0dfc8aa8785136e470a039c6db26b24bc4988844e805300fc279879d00e604a41968029139101ce1bf91e6807f1c0401f8e2712c601cc5f5810b0a3a033c14a91e6819f00fc713868f292501ce01f9179025900fe38080cf007e1d5c9f7854700a500fe0918a7f019e03f48f8889522f251dc01f815f09e201ca0afc0cf01fa048c0f98a7f23e251dc01f889522f22074039403f83e603f444a8701069210042fc803f066501ce039833282b31b6c9ad866082470b7416f91790246245c31f41238a8e033a07ec54d000d033e0798dec818b1b4c65085e1165d02c6350886281572b943008ae68133082422680fe80b318ec07e404191a6483c1128098807301042a5800700720cbc020854b0d021a2c366404182ba0314020863703da0f5c28c8e1f01561a548ec4041818a4b2c59f803902b2048c06181ed00b2266c0af852f016229ac6068cb72316140402087aa816314bc0628123018607b402c899b02be329401c80b1019e115c41b84d308e2161c7168225092220b2067c0cf18d2077c51a40c58246030c0f680591336057c96a85b7194a00e41eb8b95018a18ec96f81e1016a14bc643415f954628b45ce815f176d03165ca899b030e07c4062803b0276068451a41f1972a1b5c9a68ac280b30164374863b18610166717825500b2151c64381ed9532048c2bc41e982ba51e20f0c6d7109220cc409882d10ea06948868a3514ba256c53b41a599c250dc66f41879792304466e8cbb05a629ba091d1010a8e048c1eb8e0523c615f42728c36824744042a38cb8821f057458d40bb8586352201cc03909d635b201cc3d7017618ec4e38757007220d40d2844e81632edc52e8efb187d00e601c80bb0c76271c1eb840b0eae078201cc6bd259602ec31d89c7016202d41eb93ff08164a3436d91011c0a141c3fd8d2b08d611b42a3891b0072048c821810f066e43bc0c3410f868e01cc833832506560e44923867681770f5c0f486db1ac6381428387fb021e07b496582cf1236163c62985071c0a00a4a4b8457171204dca3c81f115ae0bfc02887b1171a2e8405d8a5283e32aa45e48bcd178637da0f6c1e9021e07b441b846b0af907b60f487fb28ed07a6087857883c3431c22741d5976e04ec52e41a587ae10f4433410f9532043a0ccd25f24b6142c28f4151898207da095c79709824cda08dc1c101fd046635d86c88187030c570857901e607a2081c86501fd)))) (q (q (ReplayFast.packedGroup 6 0x30a0e8c6230261031631480c4838b0c2412841a386122a8a0cbce3706463cfa073cf83207605c40b78e81216a3f4a070c0e723ee03820cad0311d020ce4819418185620a720bfc6a104421b8410e8acf050e1f7c9a441678536214c11088c082a70c2469041478c5a087a096c2d71545049e1448adf03e20b6415140a18142030a082cfc11cc605b47b440f58c661a7c11481d9274e0a22066c10b0186146416f9330818308e40158c0e8173240c16740af89ba08b2056d4770c72046c1a380ad054e04b2056c11b28ee00fc057409f8462524a008d1cb022a1c0419988e30dda0d24008809f00a6060204fc0310216151c538851e80230ccc08a816504ea3c5c4288517002217340f4409b807237b2048c28f03e208e40a9828c807700143178265043a0ca40f8401b842a0bea009c1eb04f9001609b817f0026006c079811503aa0bf400281f5073a148428d8df501221a2c34a8027045d0016380813702fe03cc08a803b0026006c0ea80f50d5e001404d809f0342051c09d826a813f045407a82770582027c350813b015a2cba04fc27d012607ac779409b826e03cc009817f0036001408a87010076060404d8dfd1bd9026e0ca85111d924bac2548e5d04d500ee2c888010301001609b817f0026006c07981150a3a00140938c0b045d0016009817f0a3a100c09b801b01361c0492d8033003e142c73c8595000a0d1c05c80c1020a37f401d4005873e1bbc08282990009006e07993ef03e60d2428e81c51ba6049a009c0cd01e605fc00d91cb062e0c4c0cc94030026009c1318ded0b620362032c0651fc20c8c72c4065867e0c9c72b401b8e0204dc0798115030216440bf809f0a3e1a2c3488699080a065c032816700360cac1a18e5682cf05cc0b38e43068639120cbc17f026e027c28f869501e60ad42e48dec813f05fca01813702fe342438080f3022a06042c88065064e0cfc04f41818a4216944389463126905fe09b87011b52151c06681130b4903de3218130819b0334079811503e603d407b8130828f03cc098811105ba389c6f640f7822a1a84321862303aa1abc13b8b2e819b03cc0d0403b81e600ec08a80cd069e4b5431781d504ee4b9407ac2130276081205ecf8302ce3f4a00ec3db19fa044ca0180550a22013c00e869a809f1e3419f879c803b0f6c089940304c633f48b880f7003a0da44de804e803b0f6c089940300aa1a4c8b880f70a22145c67e83e107ce1bfc8d4907700e200742e1826f017a0cf40b440bd84c6037410780bd01ea2a32005c3db0d72002ca01817f0d4d002e8b8814707aa0f9c1ed81250d721a9c00590b713b22fca0bfd171028e0f841ea926501ee335c16e840322320b9c043400b8b6245c485b87ed26361a9c073820f02fe002a0a3c5150a22065a092c6b924324afc2d885fb04221b9437493250d3503d6712832301e9044e261806300921ae4417857c80c7018c1ee83e71bd9018e09283db10e2018c6b683330605018e1f083db0092018c27b81131d5e05042e185c6824b51540ae869f1ada01242699171077e073c01c8443079a10dc09281fd04aa07843699175040609c2092c15d039e10dc0248d6d079a110c14f9171024a31e401f8181005606840e7803903fa09540c381a302f60d5c0e8856b06c24622092c04902ba073c21b8443088a45c408a81251cf206041ac835c824b05740e780390a2a051c09280c3026207f412a8111021d080e63c8181040600621aec333045d0b26164824e86070d74181436d85d62bca024c04901b2098c02483db28ed0d9e9cc836d09f50126024836f000e0d9c34f81cf0c0218ac01c8ae716822c24596818d0da615bc0f281ad15a50d9e1b7804906ce00e41ed837100722cac7d48b071676076c323813f16290dc600384d3194e33646718c750c5a15bc36989f5178a0794350858a86cf01241b3436f8092152c1b3c4f307c20af21b0c13706bf042c28d404986c20f6c024835f154a1804553435fa8ee116c351835f01ca04dc079836706de1eac8c4436f81e6417459d8ff515c90d9e63a8ceb19c50d7e072813701e618041af404986c20f6ca3b845b0d7601221b0c11b01e620bc07286a30d7604dc1b0836584c62afa1b0c26306bf2a9c5738b4106be46220abc0f302ad0d7e1ab81d086bb1c848b8859f0a2e21c408a8f170806098c06c942f06b237b432e91ca86b300cc0c08160860721c41818e83064650bc81a430390e20c0c18c942f1cfd0d4e2b4856b04e503fe1f680fe868b0fbc07f4343881e03fa19fc41901fd0cee20b80fe8673105407f4331883e03fa195c42701fd0c9e21980fe8647108407f431f885603fa18ec42f01fd0c6620e80fe862b109407f430f882603fa186c42d01fd0c2627080fe860b104407f4303886a03fa17ec53901fd0bb61f980fe85d714c407f42e78aa211da061c56701850b9623780c285bf15d406142dd8db6030a101c0f30405052e1ea814a8017002c2f742db83c60dda088c45d022108361068114834f00dc0ae405b834e0d5433a867d00b50b5e26e827c85a7153c67342d18ade0962167cbe30a3109de0e082710ae607f213ac0330efe058409341c1807203fc0e08c9481eb09dc07a8ee504ea3baa07ac0f51ca5070601c80ff2626070215cc039039d04263ab808f14e2042430942179d7e03fa02ac05501fd) (q (ReplayFast.packedGroup 6 0x12e0ae827b0c6200140148207007600441a5907f02ba1a7c56f823904f60a2c2b781ac80530954103803b00220d2c83f815d022a016402580290325012e002802b17021ebc43a91031902483c2ca91c8805301b402c8029040e00ec008834b20fe057434f809105ba246c15f81ad030202a4025810e8123081c1aa802920fe0bbc01d801106960a940ae869f01221b9409882bf035216a42b5827b0d5e14042ab409180b200a4103803b00220d2c83f815d0d3e246c15f81ad030215ac054804b04f50166014815d0d3e0502014c2070076004483f800500720a540cd87b9022a2b7c1c282ed04b600a406c404b86aa012a019cb8106d2001419a80eb025d00a6019803b002202dc31d834b0d7e00e40028059066e08ec619840300520322019c6bd000a00cc1798337049101ee0d890c080db00140c3405391a61eac82e8355115e043a025c7a90d5e01b41a280ff0f5e21d443d91030f821f7c469920f1a0a505c9e58227009604e415681cd01f500ee152809b04ee057434f82bf10c6417401d81a1007e081c0ae869f054a1b844358254808f1b843e4884921b6067c1d9403f82be081410486af06aa09d201dc005057e09dc152820b050e068400cc2ef003243aa010c1dd26e1006609d8114802f0c241174011803200160d081310076008408582dd002e0014029803f04ee0d240f991790022246c0548235046100fe31182728077005c00281a1007e04f413b82728043005c0878021034200fc09e86a1026209dc69c82548043008400b810f049e07b4002821d241e1eac1e98130804300ec02980210262068402382250ec207a2023c01703e6043c380800505fe1eac82e91b9008e4cac11f404785de011c2d14021804207f201dc01704ee1b5c00281a100a200ec00b40218ad618d436b8017000a01440d04017802e01ec04880ad00420a241458239051e0b2c35085691056048c317862b034e07c2010c09100f6005c010822d045615a418481e702290086056809100f60a9400b802b01821a8405980c5048e0d6c5e98c8f10ea09a43e0802103a221648bb883302fa095c1a98ba907be0e4c89640c585d615a418480d702610306551825d03460bac2b48ae28167005c048807b04b20854350850100560bac2b480b3018a04c2059c2c9038a0aea056c09100f62b3c146823f061215a40d8836c812300e403d801700a604c40ac8091034246bc0ae85a9042a1a840988353054a20cc07e887508ba069433d80c0812304c41a982a503421a84370886301fa1f24871845d18b6024203dc017021602b401c811501660b0409881a1042a01ec09b851f077e0f6c0ae925702f608a410e81f105e2093a03dc215054a01ea069c10b035e07bc06980c2816702b401c8053235e0afc0b1811a80f743ac10a82c7016a0bec32187ab0166417403d40ad829609dc056414b802e0b340a540b3821602cc0be81479766030a069d0f104cd02d6567856f043d02b6085933f03ae005c16280ad0d42051c10940ad802e02d4160810b054a03f437080ad0f6a034c00d41478d420a24551825f04ba0d6c10640b5816a005c13b814702970ccc0c14147806e37b205ac01700a6046c091829f0ec252b405a4123858a08440a3862d04f6090c13f82eb1ddd046e0d086a1002e064205ac0390466153c51840298c7600e41f180b5095e00a425f82a90f7a042c98440a3858209dc67740999546084c14481310246035c088811b0a5e042c5bc40178132188415280170c6e04c40b181a10d4220cc43a810f2656095200bc0990dca18840298017007218ec8b8823704da052c2ff82d304ed005e0b3809902c64b543768621054a07f40d0825504b2081c1108017026e028a0b3c09b02cd058e16881fc828313fc085816303f9005e1388017021d026604c814102cf07f426e825882c741d4098402f80d6042c16e86bd005e09420a0c09902820afc029824d05ba042c0f0852f08d214641af8e85079a04dc0b18167107609420f0c09902820afc96a81fd04aa09642b78cda82c7042c8d18d188283014c8d685b1026a026402991ad058a13cc3ce81408133014c01c809b0ec20f841078c9f07c200e42a78d6d0131005e12c8017040d052e0f4829882370a24109836d154503f6121827b04fe2f7410f40ad8512084c551825f04c2097203dd32b051d014e03d947700a618e49fb8d0e80f751dc02980ad02360f6c2da80390c720d1c12682dd00d6463c03d917d02c62c2a03dd47700a6046c1ed810b00d600e40ac8743026216d4112823300f6075404e8e2a80f704dc06c85ab28ee06840a5845700f502be057824280a751dc08d83db03c21c042a3893d1bba142402980fc83c30784a3b811b07b61d0c8b880390546172434a869d0b66147c1268250854f142428c42a381b204c42d582a5044a046c01c82c128ee0f6c126806b026e06840fe8e3b101a15bc567429983420f1c10342518216094213ace21026109ce1108206808f011c9f041ad86aa1b4c37081ad0f6a1f243b4405b830e09540f0864300b505fe56f828f06a2057a026c04d054a05fa128cef903a908c62e38dec805f36c4017422f85d63482108c62d04e507de85c81f6841f1fb409584a682c300cc48d8160825704ac279420386460cfc740415583f60552071c1cf01c507d634b868d0bee133c80541d5a6a2) (ReplayFast.packedGroup 6 0x1400591ce8043148c58b401b864e40ca00cc1af03f5004e53880548023001436386b900a900364178005838209540d080050da605640088287001a09dc00c820a801b09540068021000a004456f813104f204440098029005e03c4727801b279a02e2008c131002609540d0800d0c72004413b834b00560d54177831b0066095c13d88770ad605f4017403384aa1abc1aa82770262388443a87c1068205f4017811103f900be010800d002618e416e80cd0b2641e2015c01302620034010802904aa0a3410f81110216006c28d85191d0a050c1ea8d0d013d00460ac825503421a84369883310ea004412a801302b2068435086d3106621d4006863906aa3b5c94e8d82805309540d086a1000a00344aa8291052e060446082ab02621abc1aa811c8043001412a800d00422554148829b052e060414e88c10d4204c43138eac80430084002800d00264a7c41f402180420014006801304aa46bc06c833700ae07ec32386571fad00860108013001a00142a784690e0613cc1628e1b00e2015c0fd8fe48043004c00680390265006e006801305ba164c038401380260014143805b0261004e006801b021600ac6ee802103d600a413b802f001a00ac16080330da6006c0858ddd0042004c01d826a804300cc369802f058200a413b803f004209f401dc019043d008601f80330da600bc160802904ee0084052803b012500fe01986d3005209dc13281df0d4203dc339402180661b4c01782c1005209dc01081ed0077006410e402185b200cc369802f001a00ac160801b0216377401488cd04ee00140108d411a6a36041704033805e0b0401482770426093c10286a1054a0082015c02904ee00bc00d810b001a0b04015812d050602bc16286a10da60f6c37085190fbe01141618ef6805700340148277005e00ac04c827c805700bc152802b026200a435080330d5e028a015c029005607c2019c029049e08b404b82048053006c019800d021600ec002802901e2393c01f86ed036e06cc2e583db022a374c0298046807f006c014817d005e068416080050096014402c8137022a00fc026405980d6072c99c857c80a3006c006804b005206bc1af86d900d5012e014801b05ba012c37780510b4206bc1af40518036042c01d800d005203c47278ddd0096014c16e86ef00a2164c1af4053826a0032028c033001a006c085803b005203c472785cb0a2e374c08a8005066e0592025c01b021600a4374804b0a320d7c6c580630b49012e2ca802f000a00a40d082a50582012c0e581370a2e014c15982e303fa014480b848b1dd1014e00283368097374c08a802f000a4fe40da8047866e3c5a014c01b005e00cc006810b0076001406181d525e20b94a1e8023010a146437486ed067a071c8e893f91c1e036c6a98bcb005100fe02c80b4807702740504033844a09541038053034100be006830700360b74006810b280e00141a687370b260014381401b8542006a010c021022900ae144828b0252057a00dc255005600bc00d828d04be1abc35081b1165d006e36b800506aa049c75686a1003500be01581f1043a07b43508eac8057001400682770ad600ac0f88a83043a020c0f686af0cfe1ebc1778225250d00ae13b856b001a00ac183821e805715ac13b800d0036014c112867f0fa209ea00dc7d1051100360ae809b00da0954006801b005615ac0ec821f00a609f2015c25500560a7c036815d0d3e3ab4103402b80360a7c006806d04aa026c0ae827b007e07c414682890ad603d41e3401b8342006c14f800d0076057434f801b053e0954369806d04ee218c871800d007e011c5ab813080370d2c0d0800d04aa026c0ae869f026216a400d856b04f6011c10f86af0a0206aa00dc29f00da0954369815d0d3e02c40d6905d002301ec146400d81360afc0088005021609546f6809b001a006c13b81811ade00cc0258073015232240988643005600bc03c8bd9066e40da03cc2550262190c0368355022a003400290451b2607fc7ec81e504b100be1ff8439005d00ae12a806d06aa001408a802b06d20cd48e593911efa0794068407384aa01b41aa800502160b7448d816106d20cd415b8f7c8097036412a806d003609dc1a58033012a0682019c10b1bda09dc04d818105ba057405a80a90066246c0c94033800a00ca00dc10b1bda012c03c8acf00e6006a03cc04b04b201b412a815d0d3e01e41a581ad034101e66f6810b231a0f34411809b04a1006e025825502ba1a7c36986e10f6a042c6f6809b11822b3c411918d079a180406c82511bda042c8c683cd0a8e3a1416e8e950342346400d404b84aa026c0ae869f0096087c14681b1027d012e03682550da60d5408a806d02ba1a7c9bf404780da026c1218355043d00fe11c8355051900ee152827702ba1a7c419803b10ea00fc023823f25ca0a3201dc15d0d3e001456f820b029a0a1a014c33702050036002803b20fe00441038029001a00e414a882d0122012c140886d0612161a025c03b20fe00441038029001a012c31d834b000a150c0ae869f00f1024601d907f0022081c014800d009618ec1a580050a86057434f8079000a0a042b482dd17a1012e14a8875000a06745c0817f06ea22bc122400d8052057483f803b0d3e012c0028011069604c400682bf040e09540b181ac80b308843d38355058d))) (q (ReplayFast.packedGroup 6 0x1608c8004813b000c05d409b80063b0a03ac00300e902660018116812f000c080409580063aaa049c00316a102460018eb88113000c3a0408780060352042c0031d0d020e711800480fb000c6ae407b800637a203cc219000901de00189bc80e7000c2c44071a8920012036c00323f901ae001854280c7430c0024061a142001202fc6cf00090176363800480b71bf400240598d76001202bc54b0009014e0018ae480a3000c1b5404f80060da2026c00305d1012e00189c0808f000c171404580062b9a021c6cd00090106365800480671b14002402d800a00b401d80330a96001400186bb08b602fc03b845508a6018428a83ad01be3a1c0208a810d3620ec9b140418006063450290c503f63f940b88f5e805b0014001854b017e01dc01d845508a63a841e6851500661aec22d86c7031a1bac01682f50d3601046b4883b02a901060018c43136247f417c8179189500fe001832e807b000c502403b800a00ec2a5835f01ca093201dc03d00763cbc01f8f3b061a52fc71b403f807a00ec79780031d0e33c201ecf3f032e0c641878f4500623cea01dc03b1e760c342478e3680773a743348f46806b26a4002403380060cbc00d40198006006200dc18d006600ec00d823d01ce00d43f68517032900d6002803b003600cc11e80e70a92000c01e8fd30076006c019823d01ce07ec8fe8513035e35d4061401b8006001401e8fd300663a0401d925f24b63ccc01a8177207615248fe90b7003500f60198e8102e600fc745403b800a00cc740803b1fa605e401e403b800a000c02080331d02374c92f8f3302ee40ec2a681fb000a000c0198e811e6605dc81d854d0076245408c4041800a00cc7408f8302e200f62a5903a806700cc7e9803d207605bc0ba8f83007f497c799403d800a152c0198a71011a3ccc00f925b017900ce002803d226200fc2a68032807f000c00292210eae07ec75a8118807b0014001922108f244c47998f8302d640ec2a69442807701dc01f8fd30076010401e8ef28083000c0fd81bb037e378411e403f80ee05cc74584d51e6500f601e91cb1f0500f600181fb007a03b403b8149047a06bc7da80030e8240640fd819d23fa2ac416c80a70e6a02246ba815a807700142a48033800a40ec53480331e6613547c1816f02e23a049108fd2806705d40bb816b1fa63a0423c8f82802f000c576800f16662ab400b8c53006604dc56c818d03ca041c95e40338006005c5498aed155a1a840078b3300660d7c035852f031a079401d8b0f05720f8459d403b8ade18d49b94033831a000c58e800f166615a400b8aed0a6a041c1c440178006314c5a28b1d15da2ab4350800f1666188c01d8a190ae2078c019801700722c3a01dc003000a2b646298b1d15da2ab4350800f166600ec16e810b031a079429a8e3318562b1458786bb008600dc034403b95b22d143118c53163a2ab4350800f166615a40a785010dc241d486d87c900822c3a019c56f05b500ae2a48004804b500c538806a801f055c00240078dca100c6f9851d10e204345b14003801e044c0028025065a472c002802b001e001c2a580250d860cb4288800301e600cc03e90b913e207dc0e491f7246d00ce002800f000e152ca0185170f3e05a2015c00f02260014003854b0006003c28b8025065a33f48e5940301e600ac0fc8168805700140798d52804b003c0898005000e003c2a59403000a003c003854b2356080c67e802a801f001400180070a9603cc29780330a3a29c40469131056a01ac00f94610a3e1a542e480e30dae076c5c4803b004a003c714403b9c1a073c5084033800a001c2a5800300661a2c34486b90d86032c28f877f10a2172415e4033800a03cc003854b000649948d4803f068e0e2c02e803302a213cc01d930d290a38b434a805f019d00ee10b8237004a01140c64033806600ea01fc00501e6001c2a5800324ca4a7c37f803f2172011c4d2839b01f2292a023c005000e03cc001803f2172499402e854b00671334019403f800a001c932805d0a9600fc19e803a807f0014932803e808b0414186830f1cc900fe0028003000e152c07986ff09f625c44e78bfa807700ec6d38033803a011c014c30d061e3a4a00ec327062a0cfc7464003800a007401980070a960d2401486a90d8649948e58003008a011c193833f007e3a32023ce8f1f1a3f7c0b6818c808b0014003854b00060d2401486a9003a00ec361926501e60c3418783151d26011401a80230a12342c070857c808b00142a58d06807f00ec1dc8d0680771e2418a879c80670014079824d000a000c07980d300d500a600286ff06924994471800500061bfc364868b0a3e03cc12680d2803b00140798d6c801f15a40a94003800a0d240019063000e152c93286a90226013c3f68db9134a021a001c005000e145c28883490a961bfc372926500521b0c00e80030c7216c439b86a7024a374434d821b06220bda001c005001e001c2a5834900521aa4361926523961b9428b85110dfe01a4019912d094a09bc0c68003039e2a2a019c005000e152c07980e30c790076002800700521b0c00e800501de001a007c0050052001c28b8349071e003a00ec5c1003900be101802b803639fa014c005000e152c8d58cfd069203cc35480290446006e101801a805339fc0898202801f072c0078e5e8017) (q (ReplayFast.packedGroup 5 0xc94190824b000a3e7437487ed025600b425580c721a2021c01a401f8002007c02b8748803f000c00a8059003e020419080110806009a00fc007002200042f88057005d005600080570029006604480e8802b0054008818f005d005600a805080230044010801e800f000402b8003000e006400286eb00ce1aa4008401999fa001c01780310001001e024800309a6001c00a819900a201e2001d1cb0002015c014800300764c4c0148019039e2caa00fc01f0001006601480210612006c00c8001031a35e404881e51ca200046bc818d0052024478b830d1fa1008602b8000803f00c408440198002015c001802900764c4c0e780528007000402b8029007600a400182631659000e01483090036000c00a8253005201f400f8263057a0d9401b80191eed007e000802905aa015c008818d1e2e0a1428b8f7f007a085c0108e508023000416a80570a3a29c40478031011a35e401280dd003e008c00d946117ae00443de84a8806b08dc03780951fdd00b6000805709e61d2c00d402980560002010ccf90656006a000c0631ada000200cca8d05b20112000c0610002006402d80410d161464000801b2806010a000c063003600a401a8001008e005c11b809f03b62e2401c80211fde48ac03f4021813601d404c866b027d000601491cb009e000403086568003018400080a1099a00060168061000200842e9807680433df48159027004240a2021c4d300a900b603080430052017ca2390110059017e0428a36808700a4030818480530164021401980520064279831d0035006600c851d0052500c035805f067635b400d406b8fda324202fc019280600a481681b92a66006a00cc06100aa00a4a3e8049003100ee0c484f3003500a60308d5321e200a40268d6d207d00b633b805e805343c470a4019803239fc18f902c80330c141988e7c80230c244ea400b8036024c008800b00ba006c00c803f007629c43ce802d0a2e144c0098029002201ac0fa857c805342fc68340138052004a035c30b0be500b600d80930022002c02e803b0032342c53880290a2e004a008c02b0021004e7478323208d004600c803b00b629c4008400b807600640c6801b0066004c00d80330dd2073c0058b1501c6014c17e80471d62408a00cc057007600649108070803300b401d801924be391a00cc02d0076003c00c806b0eca3a6c6a990f1009a3542035c05708a5006602b8e99003239640b7818c803339b4007805700360b540de801900da06740a2806b1c9a00fc644812103a60c0404482011cee0abc1208787229635d40c540a186c6310c153407180e2354c5a9400380060d9a04fc0030155) (ReplayFast.packedGroup 4 0x400280590006015c02e4003800a01640068d6d000e001402c80010022042c012800f00162ccc02e818f0006145c009808b13be002402540139ba6051a004c6af0002016402e8aa3159e042c1aa87af10ea21ec3e0886b1bd605f40618009141d00460028059001a0932003c581049a001a004c3af0a2e070c24d9350800f005401280070b02063c032803d002200540128581031e004c28b8d53000e005c2bd82930012070a00bc011002a00942c0810b031e004c28b80070186374c0b440158b0235b2008c0050002016402e40078b02001a005c00100561692000c05b0002063400890f1049a354c005835f16a6013492f8671023d002e02d80011ada09341b0800a800300cc0004013889e000a007c00f000d004602d800780da15f2002c03f0001000e00e80128003000c041800100ae00140018011080601640038695004d001e003801505aa000c008840300b200042978017007a076c03486d31ca23efc19380e300e638a432c8b892389001e00385b1000a00442018018800b005400880210076063400180050dd20b540008f170a2e00f41078216802b000c00a80050dd601ea00cc00300b2009a00ac0070042004400a801f0036000404b80188037000c00080230ea23c5c28b8f7f061a0c54334801b013a39d2011c00300b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36895 : (runProg 6 (evenMask 217) (s36895,get4 s36895 0) p36895).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h47 h52 h56 h64 h76 h79 h84 h90 h93 h106 h107 h110 h111 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s36895 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R Z7591 u28 28),(R u1 Z3 1)⟩,⟨Z811,(R (R (R Z4905 u20 20) u84 84) u90 90),Z811,Z811⟩,⟨Z1797,Z5481,Z1797,Z1797⟩,⟨(R u56 (R u52 Z2667 52) 56),Z6600,(R u56 (R u52 Z2667 52) 56),(R u56 (R u52 Z2667 52) 56)⟩⟩,⟨⟨(R Z164 u20 20),(R Z3974 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1101 u30 30),(R (R Z5061 u20 20) u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨(R u57 Z2945 57),(R Z6843 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4315 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1341,(R (R (R Z5139 u20 20) u84 84) u107 107),Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z5960,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),Z7026,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z606,(R (R (R Z4751 u20 20) u76 76) u84 84),Z606,Z606⟩,⟨Z1638,Z5287,Z1638,Z1638⟩,⟨Z2454,(R Z6256 u28 28),Z2454,Z2454⟩,⟨Z3489,(R Z7250 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3737,Z7714,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z4931,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u52 Z1828 52),(R Z5513 u93 93),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2772,Z6700,Z2772,Z2772⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4042 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1124,Z1124⟩,⟨Z1963,Z5732,Z1963,Z1963⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6886,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4419 u93 93) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R (R Z5166 u20 20) u84 84),Z1388,Z1388⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6028,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3335,Z7083,Z3335,Z3335⟩⟩,⟨⟨Z654,(R Z4778 u76 76),Z654,Z654⟩,⟨Z1659,(R Z5352 u90 90),Z1659,Z1659⟩,⟨Z2499,Z6335,Z2499,Z2499⟩,⟨Z3545,(R Z7297 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,Z7777,(R u1 Z38 1)⟩,⟨(R Z938 u20 20),Z4983,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1853,(R Z5559 u93 93),Z1853,Z1853⟩,⟨(R u56 Z2826 56),Z6755,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z298,(R (R (R Z4136 u20 20) u84 84) u93 93),Z298,Z298⟩,⟨(R u71 Z1158 71),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),(R (R Z5816 u107 107) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6913,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z462 u42 42),Z4531,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1470 u30 30),(R (R (R Z5186 u20 20) u84 84) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2261,Z6081,Z2261,Z2261⟩,⟨Z3382,Z7154,Z3382,Z3382⟩⟩,⟨⟨Z695,(R Z4831 u76 76),Z695,Z695⟩,⟨Z1724,(R Z5397 u90 90),Z1724,Z1724⟩,⟨Z2592,(R Z6412 u28 28),Z2592,Z2592⟩,⟨Z3591,Z7403,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,Z5030,Z1044,Z1044⟩,⟨Z1888,(R Z5597 u127 127),Z1888,Z1888⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6796 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4223,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R Z5119 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u56 Z2047 56),(R Z5852 u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6961 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4647 u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1578,Z5245,Z1578,Z1578⟩,⟨(R u111 Z2332 111),Z6176,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3439,Z7198,Z3439,Z3439⟩⟩,⟨⟨Z773,(R (R Z4870 u76 76) u107 107),Z773,Z773⟩,⟨(R u106 Z1755 106),Z5435,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2631,(R Z6496 u28 28),Z2631,Z2631⟩,⟨Z3620,Z7469,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3690,Z7613,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R (R Z4910 u20 20) u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u107 107),Z5488,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u56 (R u52 Z2672 52) 56),Z6632,(R u56 (R u52 Z2672 52) 56),(R u56 (R u52 Z2672 52) 56)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3983 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1106,(R (R Z5066 u20 20) u84 84),Z1106,Z1106⟩,⟨Z1940,(R Z5662 u127 127),Z1940,Z1940⟩,⟨(R u121 Z2955 121),Z6851,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4375 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),(R (R Z5143 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5972,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3319,Z7046,Z3319,Z3319⟩⟩,⟨⟨Z620,(R (R (R Z4755 u20 20) u76 76) u84 84),Z620,Z620⟩,⟨Z1643,(R Z5299 u117 117),Z1643,Z1643⟩,⟨(R (R Z2477 u47 47) u64 64),Z6272,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3501,Z7258,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3756,(R Z7737 u28 28),(R u65 Z26 65)⟩,⟨Z882,(R Z4945 u90 90),Z882,Z882⟩,⟨(R u52 Z1832 52),(R (R Z5520 u93 93) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2781 62),Z6720,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z269,(R (R Z4051 u20 20) u84 84),Z269,Z269⟩,⟨Z1128,(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),Z1128,Z1128⟩,⟨(R Z1972 u110 110),(R Z5739 u117 117),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3021 57),Z6890,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4461,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R (R (R Z5171 u20 20) u84 84) u127 127),Z1392,Z1392⟩,⟨(R Z2210 u47 47),Z6036,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3351,Z7107,Z3351,Z3351⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4792 u76 76) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u1 Z1674 1),(R Z5366 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),Z6360,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,Z7325,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,Z7799,(R u1 Z42 1)⟩,⟨Z958,Z4991,Z958,Z958⟩,⟨Z1862,(R (R Z5565 u93 93) u127 127),Z1862,Z1862⟩,⟨(R u56 Z2832 56),Z6760,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4147 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5103 u20 20) u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u111 (R u71 Z2018 71) 111),Z5821,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z6922 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z493,(R Z4595 u107 107),Z493,Z493⟩,⟨(R u126 Z1542 126),(R Z5196 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u106 Z2280 106),Z6108,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3388,Z7175,Z3388,Z3388⟩⟩,⟨⟨(R Z703 u110 110),(R Z4838 u76 76),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1738 u42 42),(R Z5406 u90 90),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6428,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3596,Z7428,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1070 u93 93),Z5036,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1897,(R Z5618 u107 107),Z1897,Z1897⟩,⟨(R u56 (R u52 Z2885 52) 56),(R Z6808 u28 28),(R u56 (R u52 Z2885 52) 56),(R u56 (R u52 Z2885 52) 56)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4254 u90 90),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5123 u20 20) u84 84) u117 117),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2061,(R Z5864 u117 117),Z2061,Z2061⟩,⟨(R u126 Z3201 126),(R Z6982 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z548,(R Z4671 u127 127),Z548,Z548⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5252,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u62 Z2351 62),Z6200,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3446,Z7207,Z3446,Z3446⟩⟩,⟨⟨Z780,(R Z4877 u76 76),Z780,Z780⟩,⟨Z1761,(R Z5450 u117 117),Z1761,Z1761⟩,⟨Z2652,Z6516,Z2652,Z2652⟩,⟨Z3637,(R Z7491 u28 28),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3718,Z7669,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z4915 u20 20) u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z5497,Z1820,Z1820⟩,⟨Z2722,Z6652,Z2722,Z2722⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4002 u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1112,(R (R Z5071 u20 20) u84 84),Z1112,Z1112⟩,⟨Z1948,Z5691,Z1948,Z1948⟩,⟨(R u121 Z2959 121),Z6859,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4391 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1373,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1373,Z1373⟩,⟨(R u106 Z2164 106),Z5988,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3323,(R Z7058 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z632,(R (R (R Z4760 u20 20) u76 76) u84 84),Z632,Z632⟩,⟨Z1650,(R Z5308 u117 117),Z1650,Z1650⟩,⟨(R u111 Z2485 111),Z6304,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3517,Z7273,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3762,(R Z7743 u28 28),(R u65 Z30 65)⟩,⟨Z897,Z4959,Z897,Z897⟩,⟨Z1836,(R (R Z5531 u93 93) u127 127),Z1836,Z1836⟩,⟨(R u62 Z2789 62),(R Z6738 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z289,(R Z4119 u127 127),Z289,Z289⟩,⟨(R u7 Z1137 7),(R (R Z5089 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1977,(R Z5752 u127 127),Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z6894,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4490,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5176 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2247,Z6052,Z2247,Z2247⟩,⟨Z3357,Z7124,Z3357,Z3357⟩⟩,⟨⟨Z680,(R Z4800 u76 76),Z680,Z680⟩,⟨(R u65 Z1694 65),(R (R Z5382 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),Z6380,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3568,Z7338,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,Z7829,(R u65 Z62 65)⟩,⟨(R Z967 u84 84),(R Z5001 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1868 u116 116),(R (R Z5582 u93 93) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2839,(R Z6783 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4171 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z5828 u117 117),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨Z3124,Z6928,Z3124,Z3124⟩⟩,⟨⟨Z503,(R (R Z4619 u107 107) u127 127),Z503,Z503⟩,⟨Z1554,Z5220,Z1554,Z1554⟩,⟨Z2295,(R Z6132 u28 28),Z2295,Z2295⟩,⟨Z3417,Z7184,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4850 u76 76) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u106 Z1743 106),(R Z5419 u93 93),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u52 Z2617 52),Z6452,(R u52 Z2617 52),(R u52 Z2617 52)⟩,⟨Z3610,(R Z7445 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5047 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1919,(R Z5631 u127 127),Z1919,Z1919⟩,⟨(R u56 (R u52 Z2897 52) 56),Z6823,(R u56 (R u52 Z2897 52) 56),(R u56 (R u52 Z2897 52) 56)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4279 u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5129 u20 20) u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2074,Z5898,Z2074,Z2074⟩,⟨Z3229,(R Z6995 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z555,(R Z4707 u127 127),Z555,Z555⟩,⟨Z1606,Z5263,Z1606,Z1606⟩,⟨(R u62 Z2364 62),Z6219,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,Z7223,Z3456,Z3456⟩⟩,⟨⟨Z799,(R Z4883 u76 76),Z799,Z799⟩,⟨Z1771,Z5458,Z1771,Z1771⟩,⟨Z2658,(R Z6548 u28 28),Z2658,Z2658⟩,⟨Z3645,Z7515,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3725,(R Z7692 u28 28),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u52 Z1824 52),(R Z5502 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2740,Z6672,Z2740,Z2740⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4019 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1118,Z1118⟩,⟨Z1954,(R (R Z5704 u117 117) u127 127),Z1954,Z1954⟩,⟨(R u121 Z2963 121),Z6874,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4407 u93 93) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),Z1379,Z1379⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6004,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3327,Z7074,Z3327,Z3327⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1655,(R (R Z5328 u90 90) u93 93),Z1655,Z1655⟩,⟨(R u111 Z2489 111),Z6324,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3527,Z7283,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R Z7754 u28 28),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z4968 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1846,(R (R Z5538 u93 93) u117 117),Z1846,Z1846⟩,⟨(R u126 Z2816 126),Z6744,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z294,(R (R Z4124 u20 20) u84 84),Z294,Z294⟩,⟨(R u7 Z1145 7),(R (R Z5094 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1990 7),(R (R Z5803 u107 107) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6900,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z443,Z4523,Z443,Z443⟩,⟨Z1459,(R (R Z5181 u20 20) u84 84),Z1459,Z1459⟩,⟨Z2251,(R Z6064 u28 28),Z2251,Z2251⟩,⟨Z3375,Z7145,Z3375,Z3375⟩⟩,⟨⟨Z686,(R (R Z4813 u76 76) u93 93),Z686,Z686⟩,⟨(R u65 Z1701 65),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z6404,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3574,Z7377,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z5010,Z1032,Z1032⟩,⟨Z1874,(R Z5589 u107 107),Z1874,Z1874⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6788,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4187 u20 20) u84 84) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),(R (R (R (R Z5114 u20 20) u84 84) u93 93) u127 127),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2041,Z5838,Z2041,Z2041⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6939,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z518,(R Z4635 u117 117),Z518,Z518⟩,⟨Z1564,(R Z5229 u93 93),Z1564,Z1564⟩,⟨(R Z2318 u47 47),Z6156,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3427,Z7193,Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z4854 u76 76),Z758,Z758⟩,⟨Z1750,(R (R Z5427 u93 93) u117 117),Z1750,Z1750⟩,⟨Z2625,Z6468,Z2625,Z2625⟩,⟨Z3615,Z7454,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z156,Z3885,Z156,Z156⟩,⟨Z1082,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1082,Z1082⟩,⟨(R Z1923 u117 117),(R Z5646 u127 127),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),Z6835,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4307 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5133 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2080 u120 120),Z5926,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7016,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z564,(R Z4730 u127 127),Z564,Z564⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5279 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R u111 (R (R Z2450 u79 79) u107 107) 111) u127 127),Z6240,(R (R u111 (R (R Z2450 u79 79) u107 107) 111) u127 127),(R (R u111 (R (R Z2450 u79 79) u107 107) 111) u127 127)⟩,⟨Z3471,Z7241,Z3471,Z3471⟩⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z4892 u76 76),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1789,(R Z5475 u107 107),Z1789,Z1789⟩,⟨(R Z2662 u116 116),Z6572,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3661,(R Z7578 u28 28),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R Z7592 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4906 u20 20) u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u107 107),Z5482,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u52 Z2668 52),Z6604,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R Z165 u20 20),(R (R (R Z3978 u20 20) u76 76) u84 84),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1103,(R (R Z5062 u20 20) u84 84),Z1103,Z1103⟩,⟨Z1935,Z5658,Z1935,Z1935⟩,⟨(R u57 Z2947 57),(R Z6844 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4322,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,(R (R Z5140 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u57 Z2097 57),Z5963,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7038,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z609,(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),Z609,Z609⟩,⟨Z1639,Z5292,Z1639,Z1639⟩,⟨Z2469,Z6260,Z2469,Z2469⟩,⟨Z3491,(R Z7252 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,Z7723,(R u65 Z23 65)⟩,⟨Z859,Z4935,Z859,Z859⟩,⟨Z1829,(R Z5516 u93 93),Z1829,Z1829⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6713,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨Z247,(R (R Z4046 u76 76) u127 127),Z247,Z247⟩,⟨Z1125,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1125,Z1125⟩,⟨Z1966,Z5736,Z1966,Z1966⟩,⟨Z3018,Z6887,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),Z4423,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,(R (R Z5167 u20 20) u84 84),Z1389,Z1389⟩,⟨Z2198,Z6029,Z2198,Z2198⟩,⟨Z3337,Z7084,Z3337,Z3337⟩⟩,⟨⟨Z657,(R Z4782 u76 76),Z657,Z657⟩,⟨(R u1 Z1663 1),(R (R Z5354 u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2500,Z6348,Z2500,Z2500⟩,⟨Z3546,Z7300,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,Z7778,(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R Z4987 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1855,(R Z5561 u93 93),Z1855,Z1855⟩,⟨(R u56 Z2827 56),Z6756,(R u56 Z2827 56),(R u56 Z2827 56)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4138 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R (R Z5100 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u111 (R u71 Z2012 71) 111),Z5817,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨Z3107,Z6918,Z3107,Z3107⟩⟩,⟨⟨(R u106 Z473 106),(R Z4539 u117 117),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R Z1471 u30 30),(R (R (R Z5188 u20 20) u84 84) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2262,Z6084,Z2262,Z2262⟩,⟨Z3384,Z7158,Z3384,Z3384⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4834 u76 76) u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1734 u42 42),(R Z5401 u90 90),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2605,Z6416,Z2605,Z2605⟩,⟨Z3593,Z7407,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z5031,Z1046,Z1046⟩,⟨Z1893,Z5602,Z1893,Z1893⟩,⟨(R u56 (R u52 Z2879 52) 56),Z6798,(R u56 (R u52 Z2879 52) 56),(R u56 (R u52 Z2879 52) 56)⟩⟩,⟨⟨(R u71 Z328 71),Z4236,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5120 u20 20) u84 84),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2052,(R Z5856 u127 127),Z2052,Z2052⟩,⟨(R u126 Z3195 126),Z6965,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),Z4649,(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1579,(R Z5249 u107 107),Z1579,Z1579⟩,⟨(R u111 Z2334 111),Z6188,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3441,Z7203,Z3441,Z3441⟩⟩,⟨⟨Z774,(R (R (R Z4872 u76 76) u107 107) u117 117),Z774,Z774⟩,⟨(R u106 Z1756 106),Z5438,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2632,Z6500,Z2632,Z2632⟩,⟨Z3632,Z7470,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3691,Z7614,(R u1 Z9 1)⟩,⟨(R u1 Z827 1),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1817 u107 107),Z5489,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u56 (R u52 Z2677 52) 56),Z6633,(R u56 (R u52 Z2677 52) 56),(R u56 (R u52 Z2677 52) 56)⟩⟩,⟨⟨(R Z190 u84 84),(R Z3990 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R (R Z5067 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1942,(R Z5673 u107 107),Z1942,Z1942⟩,⟨(R u121 Z2956 121),Z6852,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4380 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1369,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1369,Z1369⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5976,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3320,Z7048,Z3320,Z3320⟩⟩,⟨⟨Z621,(R (R (R Z4756 u20 20) u76 76) u84 84),Z621,Z621⟩,⟨Z1644,Z5301,Z1644,Z1644⟩,⟨(R (R Z2478 u47 47) u64 64),Z6276,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3503,Z7261,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3758,(R Z7740 u28 28),(R u65 Z27 65)⟩,⟨Z884,(R Z4946 u90 90),Z884,Z884⟩,⟨Z1833,(R Z5521 u93 93),Z1833,Z1833⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6727,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨Z270,(R Z4067 u93 93),Z270,Z270⟩,⟨Z1129,(R (R (R Z5086 u20 20) u84 84) u90 90),Z1129,Z1129⟩,⟨(R Z1974 u110 110),Z5741,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3022 57),(R Z6891 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4464,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R (R Z5172 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2212 u47 47),Z6040,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4793 u76 76) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u1 Z1678 1),(R Z5367 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),(R Z6364 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z7335,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3835,Z7808,(R u1 Z43 1)⟩,⟨Z961,Z4994,Z961,Z961⟩,⟨(R Z1865 u116 116),(R (R Z5577 u93 93) u117 117),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u56 Z2833 56),Z6767,(R u56 Z2833 56),(R u56 Z2833 56)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4163 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5106 u20 20) u84 84) u93 93) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),(R Z5822 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u122 122),Z6924,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z497,(R (R Z4607 u107 107) u117 117),Z497,Z497⟩,⟨(R u126 Z1546 126),(R Z5206 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u106 Z2282 106),Z6112,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3390,Z7176,Z3390,Z3390⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z4840 u76 76) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1739,(R (R Z5407 u90 90) u127 127),Z1739,Z1739⟩,⟨(R Z2611 u122 122),Z6432,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3606,Z7439,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5040,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1899,(R Z5623 u107 107),Z1899,Z1899⟩,⟨(R u56 Z2888 56),Z6811,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z334,(R (R Z4259 u90 90) u93 93),Z334,Z334⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5125 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2067,(R Z5868 u127 127),Z2067,Z2067⟩,⟨(R u126 Z3203 126),Z6985,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z550,(R Z4679 u117 117),Z550,Z550⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5253,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u62 Z2356 62),Z6208,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3447,Z7211,Z3447,Z3447⟩⟩,⟨⟨Z782,(R Z4878 u76 76),Z782,Z782⟩,⟨Z1765,(R Z5453 u127 127),Z1765,Z1765⟩,⟨Z2655,Z6532,Z2655,Z2655⟩,⟨Z3641,Z7505,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3719,Z7674,(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z4916 u20 20) u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1821 52),(R Z5498 u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2723,Z6653,Z2723,Z2723⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4003 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1113,Z1113⟩,⟨Z1949,(R Z5698 u117 117),Z1949,Z1949⟩,⟨(R u121 Z2960 121),Z6864,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4392 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1375,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1375,Z1375⟩,⟨(R u106 Z2166 106),(R Z5992 u28 28),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3324,Z7061,Z3324,Z3324⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R (R (R Z4761 u20 20) u76 76) u84 84),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1652,(R Z5312 u127 127),Z1652,Z1652⟩,⟨(R u111 Z2486 111),Z6308,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3519,Z7274,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,(R Z7749 u28 28),(R u65 Z31 65)⟩,⟨Z909,Z4960,Z909,Z909⟩,⟨(R u52 Z1837 52),(R Z5534 u93 93),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u62 Z2790 62),Z6739,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z291,(R (R Z4121 u20 20) u84 84),Z291,Z291⟩,⟨(R u7 Z1139 7),(R (R Z5090 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1981 7),(R Z5790 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),Z6895,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4494,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5177 u20 20) u84 84) u127 127),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2248,Z6056,Z2248,Z2248⟩,⟨Z3359,(R Z7132 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z681,(R Z4802 u76 76),Z681,Z681⟩,⟨(R u65 Z1695 65),(R (R Z5383 u90 90) u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2541 121),Z6384,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z7339,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,Z7845,(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z5005,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1869 u116 116),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2840,Z6784,Z2840,Z2840⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2030,(R Z5831 u127 127),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6931,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z514,Z4623,Z514,Z514⟩,⟨Z1555,(R Z5222 u93 93),Z1555,Z1555⟩,⟨Z2304,Z6136,Z2304,Z2304⟩,⟨Z3422,Z7189,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z716 7),(R Z4851 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1744,(R Z5420 u93 93),Z1744,Z1744⟩,⟨(R u52 Z2619 52),(R Z6456 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3611,(R Z7448 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5052 u117 117),Z1076,Z1076⟩,⟨(R Z1920 u117 117),Z5636,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6825,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4283 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R (R Z5130 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2077 u120 120),Z5902,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6996 u28 28),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z557,(R Z4715 u117 117),Z557,Z557⟩,⟨Z1614,(R Z5264 u117 117),Z1614,Z1614⟩,⟨(R u62 Z2368 62),Z6220,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3458,Z7227,Z3458,Z3458⟩⟩,⟨⟨Z800,(R Z4887 u76 76),Z800,Z800⟩,⟨Z1773,Z5459,Z1773,Z1773⟩,⟨Z2659,(R Z6552 u28 28),Z2659,Z2659⟩,⟨Z3647,Z7518,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R Z7693 u28 28),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R Z4923 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R (R Z5505 u117 117) u127 127),Z1825,Z1825⟩,⟨Z2741,Z6676,Z2741,Z2741⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4022 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1119,Z1119⟩,⟨Z1957,(R Z5719 u107 107),Z1957,Z1957⟩,⟨(R (R u121 Z2964 121) u122 122),Z6877,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4408 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1384,Z1384⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6008,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3328,Z7075,Z3328,Z3328⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R (R (R Z4766 u20 20) u76 76) u84 84),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1656,(R (R Z5332 u90 90) u93 93),Z1656,Z1656⟩,⟨(R u111 Z2490 111),Z6328,(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3530,Z7289,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z35,Z3803,(R Z7759 u28 28),Z35⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4971 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1848,(R Z5540 u93 93),Z1848,Z1848⟩,⟨(R u126 Z2818 126),Z6749,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z295,(R (R (R Z4127 u20 20) u84 84) u90 90),Z295,Z295⟩,⟨(R u7 Z1146 7),(R (R Z5095 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1993 7),(R Z5805 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6903,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z452,Z4524,Z452,Z452⟩,⟨Z1461,(R (R (R Z5182 u20 20) u84 84) u127 127),Z1461,Z1461⟩,⟨Z2252,Z6068,Z2252,Z2252⟩,⟨Z3376,Z7147,Z3376,Z3376⟩⟩,⟨⟨Z689,(R (R Z4824 u76 76) u93 93),Z689,Z689⟩,⟨(R u65 Z1703 65),(R Z5391 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z6408,Z2560,Z2560⟩,⟨Z3575,Z7378,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3863,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,(R Z5023 u107 107),Z1034,Z1034⟩,⟨Z1876,Z5591,Z1876,Z1876⟩,⟨(R (R Z2874 u117 117) u120 120),Z6789,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4191 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1203 u20 20),(R (R Z5115 u20 20) u84 84),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u56 Z2042 56),(R Z5839 u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6940,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z519,(R Z4636 u117 117),Z519,Z519⟩,⟨Z1566,(R Z5233 u93 93),Z1566,Z1566⟩,⟨(R Z2319 u47 47),Z6168,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3428,Z7194,Z3428,Z3428⟩⟩,⟨⟨Z762,(R Z4857 u76 76),Z762,Z762⟩,⟨(R u106 Z1752 106),(R Z5429 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2626,Z6472,Z2626,Z2626⟩,⟨Z3616,Z7457,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨Z1088,(R (R Z5058 u20 20) u84 84),Z1088,Z1088⟩,⟨Z1924,(R (R Z5649 u117 117) u127 127),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z6839 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4308 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5134 u20 20) u84 84) u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2081 u120 120),Z5930,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3237 u47 47),Z7017,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4731 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1633,(R Z5283 u107 107),Z1633,Z1633⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u127 127),Z6244,(R (R u111 (R Z2451 u79 79) 111) u127 127),(R (R u111 (R Z2451 u79 79) 111) u127 127)⟩,⟨Z3472,Z7244,Z3472,Z3472⟩⟩,⟨⟨(R (R Z807 u76 76) u79 79),(R (R Z4899 u76 76) u117 117),(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1790,(R Z5476 u107 107),Z1790,Z1790⟩,⟨(R Z2663 u116 116),Z6576,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3663,(R Z7588 u28 28),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R Z7593 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z817 1),(R (R Z4908 u20 20) u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1814,Z5483,Z1814,Z1814⟩,⟨(R u52 Z2669 52),Z6616,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R Z166 u20 20),(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1104,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1104,Z1104⟩,⟨Z1936,(R Z5659 u117 117),Z1936,Z1936⟩,⟨(R u57 Z2948 57),(R Z6847 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4366 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R Z5141 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2099 57),Z5964,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,(R Z7043 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z615,(R (R (R Z4753 u20 20) u76 76) u84 84),Z615,Z615⟩,⟨Z1640,Z5296,Z1640,Z1640⟩,⟨Z2472,Z6264,Z2472,Z2472⟩,⟨Z3498,(R Z7253 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3739,Z7729,(R u65 Z24 65)⟩,⟨Z864,(R Z4941 u90 90),Z864,Z864⟩,⟨(R u52 Z1830 52),(R (R Z5517 u93 93) u117 117),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u62 Z2777 62),Z6717,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z267,(R (R Z4047 u76 76) u127 127),Z267,Z267⟩,⟨Z1126,(R (R (R Z5082 u20 20) u84 84) u90 90),Z1126,Z1126⟩,⟨Z1969,(R Z5737 u127 127),Z1969,Z1969⟩,⟨(R u57 Z3019 57),Z6888,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4425,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,(R (R (R Z5168 u20 20) u84 84) u117 117),Z1390,Z1390⟩,⟨Z2204,Z6031,Z2204,Z2204⟩,⟨Z3339,Z7091,Z3339,Z3339⟩⟩,⟨⟨Z663,(R (R Z4787 u76 76) u90 90),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5356 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2506 u110 110),Z6352,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3547,Z7313,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,Z7781,(R u1 Z40 1)⟩,⟨(R Z942 u20 20),Z4989,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1857,(R (R Z5562 u93 93) u117 117),Z1857,Z1857⟩,⟨(R u56 Z2828 56),Z6757,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4139 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5101 u20 20) u84 84) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z5818,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3116,Z6919,Z3116,Z3116⟩⟩,⟨⟨(R u106 Z484 106),Z4548,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1472 u30 30),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2264 u42 42),Z6100,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3385,Z7163,Z3385,Z3385⟩⟩,⟨⟨(R Z701 u110 110),(R Z4836 u76 76),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1735,(R Z5403 u90 90),Z1735,Z1735⟩,⟨(R (R Z2607 u116 116) u122 122),Z6420,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3594,(R Z7413 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨Z1047,(R Z5032 u117 117),Z1047,Z1047⟩,⟨Z1894,Z5606,Z1894,Z1894⟩,⟨(R u56 Z2881 56),Z6799,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4240 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5121 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2057,(R Z5858 u117 117),Z2057,Z2057⟩,⟨(R u126 Z3197 126),Z6975,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4651,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1584,Z5250,Z1584,Z1584⟩,⟨(R u111 Z2336 111),Z6192,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3443,Z7204,Z3443,Z3443⟩⟩,⟨⟨Z777,(R (R Z4874 u76 76) u107 107),Z777,Z777⟩,⟨Z1757,(R Z5439 u117 117),Z1757,Z1757⟩,⟨Z2633,Z6508,Z2633,Z2633⟩,⟨Z3633,Z7479,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,Z7636,(R u1 Z12 1)⟩,⟨(R u1 Z828 1),(R (R Z4913 u20 20) u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1818,Z5492,Z1818,Z1818⟩,⟨(R u56 (R u52 Z2678 52) 56),Z6636,(R u56 (R u52 Z2678 52) 56),(R u56 (R u52 Z2678 52) 56)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3995 u76 76) u93 93),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1109,(R (R Z5068 u20 20) u84 84),Z1109,Z1109⟩,⟨Z1945,(R Z5678 u107 107),Z1945,Z1945⟩,⟨(R u121 Z2957 121),Z6856,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4387 u93 93) u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1370,(R (R Z5146 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u121 Z2126 121),Z5980,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3321,Z7049,Z3321,Z3321⟩⟩,⟨⟨Z623,(R (R (R Z4757 u20 20) u76 76) u84 84),Z623,Z623⟩,⟨Z1646,(R Z5302 u127 127),Z1646,Z1646⟩,⟨(R (R Z2479 u47 47) u64 64),Z6292,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3505,Z7267,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3759,(R Z7741 u28 28),(R u65 Z28 65)⟩,⟨(R Z885 u20 20),(R Z4950 u90 90),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u52 Z1834 52),(R Z5525 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6731,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨Z287,Z4091,Z287,Z287⟩,⟨(R u7 Z1132 7),(R (R (R (R Z5087 u20 20) u84 84) u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1975 u110 110),(R Z5743 u117 117),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3029 57),Z6892,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4467 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1427,(R (R Z5173 u20 20) u84 84),Z1427,Z1427⟩,⟨Z2213,Z6044,Z2213,Z2213⟩,⟨Z3353,Z7114,Z3353,Z3353⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4797 u76 76) u90 90),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1689 65),(R Z5371 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),Z6368,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3564,Z7336,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3837,Z7818,(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z4995,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1866,(R Z5579 u93 93),Z1866,Z1866⟩,⟨(R u56 Z2834 56),Z6774,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4166 u20 20) u84 84),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u71 Z1171 71),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u111 (R u71 Z2021 71) 111),(R Z5824 u117 117),(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6925,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z499,(R Z4616 u107 107),Z499,Z499⟩,⟨(R (R Z1547 u90 90) u93 93),Z5214,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2285,Z6120,Z2285,Z2285⟩,⟨Z3413,Z7181,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z707 7),(R Z4842 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1740 106),(R (R Z5413 u90 90) u117 117),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6436,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3608,Z7440,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5043 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1902,Z5625,Z1902,Z1902⟩,⟨(R u56 (R u52 Z2890 52) 56),Z6813,(R u56 (R u52 Z2890 52) 56),(R u56 (R u52 Z2890 52) 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4263 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2069,(R (R Z5871 u117 117) u127 127),Z2069,Z2069⟩,⟨(R u126 Z3208 126),Z6986,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z551,(R Z4691 u127 127),Z551,Z551⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5254 u117 117),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u62 Z2358 62),Z6212,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3451,(R Z7217 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z783,(R (R Z4879 u76 76) u117 117),Z783,Z783⟩,⟨Z1767,Z5456,Z1767,Z1767⟩,⟨Z2656,(R Z6536 u28 28),Z2656,Z2656⟩,⟨Z3642,Z7508,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3722,(R Z7688 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1822,(R Z5499 u117 117),Z1822,Z1822⟩,⟨Z2731,Z6656,Z2731,Z2731⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4014 u76 76) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R (R (R Z5073 u20 20) u84 84) u90 90),Z1114,Z1114⟩,⟨Z1950,(R Z5701 u127 127),Z1950,Z1950⟩,⟨(R u121 Z2961 121),Z6865,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z386,(R Z4403 u93 93),Z386,Z386⟩,⟨Z1376,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1376,Z1376⟩,⟨(R u106 Z2171 106),Z5996,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3325,Z7068,Z3325,Z3325⟩⟩,⟨⟨(R Z647 u79 79),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1653,(R Z5321 u90 90),Z1653,Z1653⟩,⟨(R u111 Z2487 111),(R Z6312 u28 28),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3522,Z7278,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3778,(R Z7750 u28 28),(R u65 Z32 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4964,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u52 Z1838 52),(R Z5535 u93 93),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u62 Z2792 62),Z6741,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z292,(R (R Z4122 u20 20) u84 84),Z292,Z292⟩,⟨(R u7 Z1141 7),(R (R Z5091 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1984 7),(R Z5796 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6896,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R Z4499 u117 117),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5178 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2249,Z6057,Z2249,Z2249⟩,⟨Z3372,(R Z7133 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z683,(R Z4807 u76 76),Z683,Z683⟩,⟨(R u65 Z1698 65),(R (R Z5384 u90 90) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),Z6387,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z7357 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z5006,Z969,Z969⟩,⟨(R Z1870 u116 116),(R (R Z5586 u93 93) u127 127),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2842,Z6785,Z2842,Z2842⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1177,(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),Z1177,Z1177⟩,⟨(R u56 Z2036 56),(R Z5833 u117 117),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6932,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z515,Z4624,Z515,Z515⟩,⟨Z1557,(R Z5223 u93 93),Z1557,Z1557⟩,⟨Z2313,Z6148,Z2313,Z2313⟩,⟨Z3424,Z7191,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z719 7),(R Z4852 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u106 Z1746 106),(R Z5423 u93 93),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u52 Z2620 52),Z6460,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3613,(R Z7449 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5053 u117 117) u127 127),Z1077,Z1077⟩,⟨(R Z1921 u117 117),Z5638,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2933 57),(R Z6829 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4295 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),(R (R Z5131 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2078,Z5906,Z2078,Z2078⟩,⟨(R Z3233 u64 64),Z7003,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z559,(R Z4716 u117 117),Z559,Z559⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5266,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u111 Z2429 111),Z6232,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3469,Z7234,Z3469,Z3469⟩⟩,⟨⟨Z804,(R Z4889 u76 76),Z804,Z804⟩,⟨Z1787,Z5462,Z1787,Z1787⟩,⟨(R Z2660 u116 116),(R Z6556 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3649,Z7548,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,(R Z7696 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),Z4924,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u52 Z1826 52),(R Z5508 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2743,Z6685,Z2743,Z2743⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1121,Z1121⟩,⟨Z1960,(R Z5723 u107 107),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6884,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4414 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1386,(R (R (R (R Z5164 u20 20) u84 84) u107 107) u127 127),Z1386,Z1386⟩,⟨(R (R u106 Z2186 106) u122 122),Z6012,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3331,Z7077,Z3331,Z3331⟩⟩,⟨⟨Z652,(R (R (R (R Z4767 u20 20) u76 76) u84 84) u127 127),Z652,Z652⟩,⟨Z1657,(R (R Z5338 u90 90) u93 93),Z1657,Z1657⟩,⟨Z2497,Z6329,Z2497,Z2497⟩,⟨Z3531,Z7293,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R Z7762 u28 28),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4975 u93 93) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1849,(R (R Z5541 u93 93) u127 127),Z1849,Z1849⟩,⟨(R (R Z2821 u117 117) u120 120),Z6753,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨Z296,(R (R Z4131 u20 20) u84 84),Z296,Z296⟩,⟨(R u7 Z1148 7),(R (R Z5096 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1996 7),(R Z5809 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6905,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z454,Z4528,Z454,Z454⟩,⟨Z1464,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1464,Z1464⟩,⟨Z2259,Z6076,Z2259,Z2259⟩,⟨Z3378,Z7148,Z3378,Z3378⟩⟩,⟨⟨Z690,(R (R (R Z4825 u76 76) u93 93) u127 127),Z690,Z690⟩,⟨Z1706,(R Z5395 u90 90),Z1706,Z1706⟩,⟨(R u52 Z2576 52),(R Z6409 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3579,Z7383,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5027 u107 107),Z1038,Z1038⟩,⟨Z1879,(R Z5594 u117 117),Z1879,Z1879⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6794,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4199 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1210,(R (R Z5116 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u56 Z2044 56),Z5841,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u62 Z3182 62),Z6942,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),Z4643,(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1569,Z5239,Z1569,Z1569⟩,⟨Z2320,Z6172,Z2320,Z2320⟩,⟨Z3430,Z7195,Z3430,Z3430⟩⟩,⟨⟨Z770,(R (R Z4868 u76 76) u107 107),Z770,Z770⟩,⟨(R u106 Z1753 106),Z5431,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2629,Z6476,Z2629,Z2629⟩,⟨Z3618,Z7461,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3898,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1098 u30 30),(R (R (R Z5059 u20 20) u84 84) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1925,(R Z5652 u127 127),Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R Z6840 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4311 u90 90) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1312 u28 28),(R (R Z5136 u20 20) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2082 u120 120),Z5950,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3302 126),Z7018,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z599,(R (R (R Z4733 u20 20) u76 76) u84 84),Z599,Z599⟩,⟨Z1635,Z5285,Z1635,Z1635⟩,⟨(R (R u111 (R (R Z2452 u79 79) u107 107) 111) u127 127),Z6248,(R (R u111 (R (R Z2452 u79 79) u107 107) 111) u127 127),(R (R u111 (R (R Z2452 u79 79) u107 107) 111) u127 127)⟩,⟨Z3475,(R Z7248 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R Z808 u79 79),(R (R Z4903 u76 76) u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1791,(R Z5479 u107 107),Z1791,Z1791⟩,⟨(R Z2664 u116 116),Z6580,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3665,(R Z7589 u28 28),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7596 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z819 1),(R (R Z4909 u20 20) u84 84),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1815 u107 107),(R Z5487 u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u56 (R u52 Z2671 52) 56),Z6628,(R u56 (R u52 Z2671 52) 56),(R u56 (R u52 Z2671 52) 56)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R (R Z5065 u20 20) u84 84),Z1105,Z1105⟩,⟨Z1937,Z5661,Z1937,Z1937⟩,⟨(R u121 Z2954 121),Z6849,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4371 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),(R (R Z5142 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5968,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3318,Z7044,Z3318,Z3318⟩⟩,⟨⟨Z618,(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),Z618,Z618⟩,⟨Z1642,Z5298,Z1642,Z1642⟩,⟨(R (R Z2475 u47 47) u64 64),Z6268,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3500,(R Z7256 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3741,(R Z7734 u28 28),(R u65 Z25 65)⟩,⟨Z873,(R Z4944 u90 90),Z873,Z873⟩,⟨Z1831,(R Z5519 u93 93),Z1831,Z1831⟩,⟨(R u62 Z2780 62),Z6719,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z268,(R (R Z4049 u20 20) u84 84),Z268,Z268⟩,⟨Z1127,(R (R (R Z5083 u20 20) u84 84) u90 90),Z1127,Z1127⟩,⟨(R Z1971 u110 110),Z5738,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3020 57),Z6889,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4455 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R (R Z5170 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2209,Z6032,Z2209,Z2209⟩,⟨Z3341,(R Z7097 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z673 u30 30),(R (R (R Z4790 u76 76) u90 90) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u1 Z1672 1),(R (R Z5362 u90 90) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6356,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,(R Z7322 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,Z7798,(R u1 Z41 1)⟩,⟨Z943,(R Z4990 u127 127),Z943,Z943⟩,⟨Z1859,(R Z5564 u93 93),Z1859,Z1859⟩,⟨(R u56 Z2830 56),Z6759,(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4142 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1165 71),(R (R (R Z5102 u20 20) u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),(R Z5819 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3118 u116 116) u122 122),Z6920,(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4551 u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u106 Z2279 106),Z6104,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3386,Z7166,Z3386,Z3386⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4837 u76 76) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1736 u42 42),(R (R Z5404 u90 90) u117 117),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6424,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3595,Z7418,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5034,Z1049,Z1049⟩,⟨Z1895,(R Z5617 u107 107),Z1895,Z1895⟩,⟨(R u56 (R u52 Z2884 52) 56),Z6802,(R u56 (R u52 Z2884 52) 56),(R u56 (R u52 Z2884 52) 56)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4251 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1232 u120 120),(R (R Z5122 u20 20) u84 84),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2058,(R (R Z5859 u117 117) u127 127),Z2058,Z2058⟩,⟨(R u126 Z3199 126),Z6976,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z547,(R Z4659 u117 117),Z547,Z547⟩,⟨(R (R Z1600 u79 79) u93 93),Z5251,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2346 u110 110),(R Z6196 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3445,(R Z7205 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z779,(R Z4876 u76 76),Z779,Z779⟩,⟨(R u106 Z1758 106),Z5441,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2651,Z6512,Z2651,Z2651⟩,⟨Z3635,Z7482,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3716,Z7661,(R u1 Z13 1)⟩,⟨(R u1 Z830 1),(R (R Z4914 u20 20) u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1819,(R Z5495 u117 117),Z1819,Z1819⟩,⟨(R u56 (R u52 Z2683 52) 56),Z6640,(R u56 (R u52 Z2683 52) 56),(R u56 (R u52 Z2683 52) 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3999 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1110,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1110,Z1110⟩,⟨Z1946,(R Z5689 u117 117),Z1946,Z1946⟩,⟨(R u121 Z2958 121),Z6858,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4390 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1372,(R (R (R Z5147 u20 20) u84 84) u127 127),Z1372,Z1372⟩,⟨(R u121 Z2128 121),Z5984,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3322,Z7054,Z3322,Z3322⟩⟩,⟨⟨Z625,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),Z625,Z625⟩,⟨Z1649,(R Z5303 u117 117),Z1649,Z1649⟩,⟨(R Z2480 u64 64),Z6300,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3506,Z7268,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3760,(R Z7742 u28 28),(R u65 Z29 65)⟩,⟨(R Z887 u20 20),Z4955,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u52 Z1835 52),(R Z5527 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6733,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨Z288,Z4104,Z288,Z288⟩,⟨(R u7 Z1135 7),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1976 u110 110),(R Z5748 u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z3030 57),Z6893,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4483,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5174 u20 20) u84 84) u117 117),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2242,Z6048,Z2242,Z2242⟩,⟨Z3355,Z7123,Z3355,Z3355⟩⟩,⟨⟨Z679,(R (R Z4799 u76 76) u93 93),Z679,Z679⟩,⟨(R u65 Z1692 65),(R (R Z5372 u90 90) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),Z6376,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3566,Z7337,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,Z7823,(R u1 Z45 1)⟩,⟨(R Z966 u84 84),(R Z4998 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1867 u116 116),(R (R Z5580 u93 93) u127 127),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2836,Z6782,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4170 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5108 u20 20) u84 84) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z5826,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6926,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨Z500,(R (R Z4618 u107 107) u127 127),Z500,Z500⟩,⟨Z1553,Z5216,Z1553,Z1553⟩,⟨(R (R Z2293 u76 76) u107 107),Z6124,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3415,Z7182,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z710 7),(R Z4847 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1741,(R (R Z5417 u90 90) u127 127),Z1741,Z1741⟩,⟨Z2613,Z6448,Z2613,Z2613⟩,⟨Z3609,Z7443,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5045,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1908,Z5630,Z1908,Z1908⟩,⟨(R u56 (R u52 Z2891 52) 56),Z6818,(R u56 (R u52 Z2891 52) 56),(R u56 (R u52 Z2891 52) 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4267 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R (R Z5127 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,Z5878,Z2071,Z2071⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z6993 u28 28),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨Z553,(R Z4695 u117 117),Z553,Z553⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),Z5260,(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u62 Z2362 62),Z6216,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3454,Z7220,Z3454,Z3454⟩⟩,⟨⟨Z798,(R Z4881 u76 76),Z798,Z798⟩,⟨Z1770,Z5457,Z1770,Z1770⟩,⟨Z2657,(R Z6544 u28 28),Z2657,Z2657⟩,⟨Z3644,(R Z7512 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3724,(R Z7689 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z4919 u20 20) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1823,Z5501,Z1823,Z1823⟩,⟨Z2735,Z6660,Z2735,Z2735⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4015 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,(R (R (R (R Z5074 u20 20) u84 84) u90 90) u93 93),Z1115,Z1115⟩,⟨Z1951,(R Z5703 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2962 121),Z6870,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R (R Z4405 u93 93) u117 117),Z387,Z387⟩,⟨Z1377,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1377,Z1377⟩,⟨(R u106 Z2177 106),Z6000,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3326,(R Z7072 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R (R (R Z4763 u20 20) u76 76) u84 84),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1654,(R Z5325 u90 90),Z1654,Z1654⟩,⟨(R u111 Z2488 111),Z6316,(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3524,Z7279,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3780,(R Z7753 u28 28),(R u65 Z33 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4966 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1845,(R Z5537 u93 93),Z1845,Z1845⟩,⟨(R u126 Z2815 126),Z6743,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z293,(R (R Z4123 u20 20) u84 84),Z293,Z293⟩,⟨(R u7 Z1143 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1987 7),(R Z5800 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z6897,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,(R Z4510 u127 127),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2250,Z6060,Z2250,Z2250⟩,⟨Z3373,Z7141,Z3373,Z3373⟩⟩,⟨⟨Z684,(R (R Z4812 u76 76) u127 127),Z684,Z684⟩,⟨(R u65 Z1700 65),(R (R Z5388 u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z6400,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3572,Z7370,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5007,Z1023,Z1023⟩,⟨Z1871,Z5587,Z1871,Z1871⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6786,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4182 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,(R (R (R Z5113 u20 20) u84 84) u93 93),Z1182,Z1182⟩,⟨(R u56 Z2038 56),(R (R Z5834 u117 117) u127 127),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6936 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z517,Z4627,Z517,Z517⟩,⟨Z1560,(R Z5227 u93 93),Z1560,Z1560⟩,⟨(R Z2316 u47 47),Z6152,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3425,(R Z7192 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z722 7),(R Z4853 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u106 Z1749 106),(R Z5426 u93 93),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u52 Z2623 52),Z6464,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3614,(R Z7452 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1079,(R Z5056 u127 127),Z1079,Z1079⟩,⟨(R Z1922 u117 117),(R Z5639 u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2938 57),Z6834,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4306 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5132 u20 20) u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2079 u120 120),Z5918,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7009,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z561,(R (R Z4719 u117 117) u127 127),Z561,Z561⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5277 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u111 (R (R Z2449 u79 79) u107 107) 111),Z6236,(R u111 (R (R Z2449 u79 79) u107 107) 111),(R u111 (R (R Z2449 u79 79) u107 107) 111)⟩,⟨Z3470,(R Z7238 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z805 u76 76) u79 79),(R (R Z4890 u76 76) u117 117),(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1788,(R Z5463 u127 127),Z1788,Z1788⟩,⟨(R Z2661 u116 116),(R Z6568 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3651,(R Z7568 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7713,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z4926,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5509 u93 93),Z1827,Z1827⟩,⟨Z2744,Z6688,Z2744,Z2744⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4030 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1123,Z1123⟩,⟨Z1962,(R Z5731 u127 127),Z1962,Z1962⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6885,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4415 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1387,(R (R Z5165 u20 20) u84 84),Z1387,Z1387⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6016,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3333,Z7078,Z3333,Z3333⟩⟩,⟨⟨Z653,(R Z4776 u76 76),Z653,Z653⟩,⟨Z1658,(R Z5350 u90 90),Z1658,Z1658⟩,⟨Z2498,Z6332,Z2498,Z2498⟩,⟨Z3534,Z7294,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R Z7765 u28 28),(R u1 Z37 1)⟩,⟨Z917,(R Z4977 u93 93),Z917,Z917⟩,⟨Z1851,(R (R Z5557 u93 93) u107 107),Z1851,Z1851⟩,⟨Z2825,(R Z6754 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z297,(R (R (R Z4135 u20 20) u84 84) u93 93),Z297,Z297⟩,⟨(R u7 Z1149 7),(R (R Z5097 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),(R (R Z5810 u107 107) u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6906,Z3071,Z3071⟩⟩,⟨⟨Z461,Z4529,Z461,Z461⟩,⟨(R Z1469 u30 30),(R (R Z5185 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2260,Z6080,Z2260,Z2260⟩,⟨Z3380,Z7153,Z3380,Z3380⟩⟩,⟨⟨Z692,(R Z4827 u76 76),Z692,Z692⟩,⟨Z1712,(R (R Z5396 u90 90) u127 127),Z1712,Z1712⟩,⟨Z2585,(R Z6411 u28 28),Z2585,Z2585⟩,⟨Z3589,(R Z7401 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,Z5029,Z1041,Z1041⟩,⟨Z1885,Z5596,Z1885,Z1885⟩,⟨(R (R Z2876 u120 120) u127 127),Z6795,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4219 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1222,(R (R (R Z5118 u20 20) u84 84) u107 107),Z1222,Z1222⟩,⟨Z2045,(R Z5848 u117 117),Z2045,Z2045⟩,⟨(R u62 Z3191 62),Z6952,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),Z4644,(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1574,Z5241,Z1574,Z1574⟩,⟨(R Z2321 u47 47),Z6175,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3433,Z7197,Z3433,Z3433⟩⟩,⟨⟨Z771,(R (R Z4869 u76 76) u107 107),Z771,Z771⟩,⟨Z1754,Z5432,Z1754,Z1754⟩,⟨Z2630,Z6492,Z2630,Z2630⟩,⟨Z3619,Z7463,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z163,(R (R Z3903 u20 20) u84 84),Z163,Z163⟩,⟨(R Z1100 u30 30),(R (R Z5060 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1928,Z5655,Z1928,Z1928⟩,⟨(R u57 Z2944 57),(R Z6841 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4314 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5137 u20 20) u84 84) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2083,Z5956,Z2083,Z2083⟩,⟨(R u126 Z3303 126),Z7022,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z605,(R Z4749 u76 76),Z605,Z605⟩,⟨Z1637,Z5286,Z1637,Z1637⟩,⟨(R (R u111 (R (R Z2453 u79 79) u107 107) 111) u127 127),Z6252,(R (R u111 (R (R Z2453 u79 79) u107 107) 111) u127 127),(R (R u111 (R (R Z2453 u79 79) u107 107) 111) u127 127)⟩,⟨Z3488,(R Z7249 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R (R Z809 u76 76) u79 79),(R (R Z4904 u20 20) u84 84),(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1794,(R (R Z5480 u107 107) u127 127),Z1794,Z1794⟩,⟨Z2665,Z6584,Z2665,Z2665⟩,⟨Z3668,(R Z7590 u28 28),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36895 ok36895)
