import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s14760 : Store4 := (node (node (node (node (node (lf 155653) (lf 12685107373) (lf 16040911023) (lf 1130512367248523272)) (node (lf 1319057) (lf 127007083520195) (lf 3252619) (lf 1130511270018580522)) (node (lf 10625612834976808796176) (lf 14295916739) (lf 3506547) (lf 828743704692031500)) (node (lf 8707655931444491223180) (lf 14832803997) (lf 2080894) (lf 882793494874718240))) (node (node (lf 1409392645) (lf 1144019871287689390) (lf 2023651) (lf 1130525561656688652)) (node (lf 117108525670547) (lf 57730333745161) (lf 3227943) (lf 1130514569895690302)) (node (lf 15235080355) (lf 121510599237829) (lf 3359103) (lf 828759097855049740)) (node (lf 12819243183) (lf 811043) (lf 125355869110316) (lf 1071957877524906022))) (node (node (lf 109960827576452) (lf 869299194305052832) (lf 25233924200) (lf 1130491477735243802)) (node (lf 120409073885339) (lf 14631395522) (lf 3359035) (lf 5903624711100845686792)) (node (lf 1324114368627269666) (lf 729161) (lf 8486529180390187106332) (lf 108862389141536)) (node (lf 12953460909) (lf 61029942616135) (lf 9371927879724791709760) (lf 1071965575314260038))) (node (node (lf 1695919) (lf 97926681115941660810297348) (lf 1126034063100707004) (lf 1130534359092019232)) (node (lf 103914654638221) (lf 13893198023) (lf 3490139) (lf 855785093397463048)) (node (lf 102266259726498) (lf 12765570287955625001034) (lf 1572928) (lf 118760007204926)) (node (lf 16644571321) (lf 57731273498697) (lf 139652607492186) (lf 16644571321)))) (node (node (node (lf 548899) (lf 12684992669) (lf 1144045712428351662) (lf 137997836943368)) (node (lf 10403094675) (lf 126457663258823) (lf 3178761) (lf 138000118644778)) (node (lf 12886220956) (lf 981901281160872082) (lf 3424633) (lf 96766418878476)) (node (lf 1433647) (lf 69825364451407) (lf 139653412798566) (lf 828759099465662500))) (node (node (lf 9463472261) (lf 35738356162593) (lf 2056371) (lf 1130488178797658132)) (node (lf 116558232961156) (lf 13490512009) (lf 3457325) (lf 1130514570432561222)) (node (lf 1351717) (lf 9003002018649834406084) (lf 1277980) (lf 12349243412)) (node (lf 16040452267) (lf 15504007363) (lf 9371810782835944980538) (lf 972878685991010346))) (node (node (lf 1155085) (lf 13624713411) (lf 136905708437688) (lf 1130500273828397082)) (node (lf 119859250954395) (lf 1495245658788495372) (lf 3547567) (lf 118756383326216)) (node (lf 15436464295) (lf 8120901705) (lf 119858310889516) (lf 96768029491236)) (node (lf 12550824099) (lf 131407143526567) (lf 119860189937736) (lf 7969885260326791331908))) (node (node (lf 3288473613) (lf 125908377215173) (lf 210015244501054) (lf 1130507971080994852)) (node (lf 8117414157133615939732) (lf 16040714439) (lf 3375461) (lf 7453367386077380771848)) (node (lf 24741897609229) (lf 122610245001371) (lf 1638472) (lf 13288407110)) (node (lf 1531963) (lf 7449698347) (lf 139654620758136) (lf 1531963)))) (node (node (node (lf 1597573) (lf 69823350956091) (lf 15973843120) (lf 1130491476795719692)) (node (lf 14161240211) (lf 57729259987013) (lf 3211535) (lf 1130514568956166192)) (node (lf 2885984291) (lf 12544200349672429731908) (lf 3219847) (lf 7305604284502109274124)) (node (lf 7449485359) (lf 17047478490) (lf 102266124582956) (lf 972878685588357156))) (node (node (lf 10000375941) (lf 106115691421857) (lf 9224480056518695862450) (lf 16845717546)) (node (lf 5972860937) (lf 14564270217) (lf 3375413) (lf 1130534361910591562)) (node (lf 125905692565667) (lf 9003002018649834291348) (lf 8043618171436002656284) (lf 7231817312605183361044)) (node (lf 8781505959783715651750) (lf 1603338648727339044) (lf 8486484160886587736122) (lf 891817192172601406))) (node (node (lf 774704907479523460) (lf 14161600707) (lf 2056379) (lf 1130525562596212762)) (node (lf 18143888236565) (lf 7449731147) (lf 3293511) (lf 7305604282303086018568)) (node (lf 10994520702001000833058) (lf 16644776136) (lf 136350985551916) (lf 11006705700)) (node (lf 2523156) (lf 135805189808295) (lf 139651399532616) (lf 999906876395864132))) (node (node (lf 9731940489) (lf 1026937276696404162) (lf 140203773386943) (lf 1130500274633703462)) (node (lf 2214846491) (lf 13826064528) (lf 3359083) (lf 7453376393276635529224)) (node (lf 97318390292621) (lf 1810525) (lf 125358553464916) (lf 7305631313796454940698)) (node (lf 105015911276715) (lf 199018181902378) (lf 1130491476527284232) (lf 105015911276715)))) (node (node (node (lf 106663500726404) (lf 140200686117039) (lf 2056437) (lf 1130500272888872972)) (node (lf 237589) (lf 57729259986953) (lf 3195163) (lf 138002266783818)) (node (lf 12013838499) (lf 119311307530437) (lf 3441021) (lf 828752500785184780)) (node (lf 7449468967) (lf 6913040483) (lf 116559775957036) (lf 855785095410728998))) (node (node (lf 13221666949) (lf 106115557171377) (lf 17114800375) (lf 16845979722)) (node (lf 10404224882845128286226) (lf 6107553867) (lf 3522869) (lf 5682227753418909384712)) (node (lf 125355399856260) (lf 5973385289) (lf 9371927859933582409756) (lf 7305631310497920057364)) (node (lf 1369129474381430800) (lf 1099008066820260004) (lf 136351925076026) (lf 972885284000301124))) (node (node (lf 94568470126724) (lf 1613893) (lf 2056381) (lf 1130500274231050272)) (node (lf 88521223397525) (lf 1695947) (lf 3359063) (lf 7305631303900850290696)) (node (lf 102816082649251) (lf 51133398212635) (lf 119859250413626) (lf 12752191550)) (node (lf 2539582) (lf 1108012517094375590) (lf 136353669906516) (lf 2539582))) (node (node (lf 10805715081) (lf 1026937276696404100) (lf 1148555359906676926) (lf 137999850209318)) (node (lf 6375858207) (lf 745555) (lf 3482023) (lf 909801898499457032)) (node (lf 97318390243469) (lf 6241820701) (lf 139652607492186) (lf 882806692772347936)) (node (lf 9224227824150619963546) (lf 1957999) (lf 1130500272620437512) (lf 9224227824150619963546))))) (node (node (node (node (lf 286725) (lf 12685107357) (lf 17114718415) (lf 1130514566271811592)) (node (lf 1450129) (lf 113263121064130) (lf 3260675) (lf 1130512369530224682)) (node (lf 106113677893777) (lf 14295916691) (lf 3252619) (lf 7305577262904345001996)) (node (lf 8707709976289488486540) (lf 121510666338460) (lf 126459138850916) (lf 891800694129475616))) (node (node (lf 2483134469) (lf 139650863194286) (lf 2023635) (lf 137998105378828)) (node (lf 117108525670533) (lf 13490512069) (lf 3309863) (lf 1130525565012131902)) (node (lf 12013887651) (lf 121510599237781) (lf 3383707) (lf 792710507210866700)) (node (lf 16040468655) (lf 15504023779) (lf 136350985551916) (lf 828759099868315690))) (node (node (lf 109960827576452) (lf 869298094524989600) (lf 25233924184) (lf 1130493676758532122)) (node (lf 120409073868947) (lf 119860593516738) (lf 3391803) (lf 87970057289736)) (node (lf 11678310562) (lf 991321) (lf 102266124582956) (lf 118757993938976)) (node (lf 11879686289) (lf 61029942616103) (lf 136352327729216) (lf 972888582535184458))) (node (node (lf 13825851536) (lf 117111478853827) (lf 69826438225983) (lf 1130494776941264932)) (node (lf 121506840682637) (lf 14966972619) (lf 3277151) (lf 972878683709308936)) (node (lf 1417261) (lf 12765561280206010400794) (lf 125357211287616) (lf 118760409858116)) (node (lf 2031801) (lf 66527500755017) (lf 9371981937213971415130) (lf 2031801)))) (node (node (node (lf 1161964990027153412) (lf 864795044787617948) (lf 1958125) (lf 1130534357481406472)) (node (lf 12013707411) (lf 126457663250626) (lf 3227913) (lf 1130534359763107882)) (node (lf 12886220944) (lf 51133264076869) (lf 3449251) (lf 118756651761676)) (node (lf 3288719403) (lf 12913288357382577569822) (lf 139654620758136) (lf 792723701350400036))) (node (node (lf 10000343173) (lf 175926223028272) (lf 1859795) (lf 1130491477332590612)) (node (lf 116558702747780) (lf 119310502125705) (lf 3178801) (lf 1130525565549002822)) (node (lf 3020202019) (lf 9003002018649834406036) (lf 125354795368476) (lf 118757188632596)) (node (lf 12819226791) (lf 15504007331) (lf 109963645616186) (lf 855785096081817648))) (node (node (lf 3020136461) (lf 14161584323) (lf 136905573990584) (lf 1130507970409906202)) (node (lf 981886983818403986) (lf 1695823) (lf 3178821) (lf 9127657480)) (node (lf 126455515504802) (lf 136903762026697) (lf 1409068) (lf 12349374500)) (node (lf 12550824083) (lf 127008828350631) (lf 8486484168583169130568) (lf 891820485338775620))) (node (node (lf 2214731785) (lf 117111478853765) (lf 140204310388959) (lf 1130514568150859812)) (node (lf 8117414157133615939724) (lf 16040845519) (lf 3391845) (lf 7969876220142187741192)) (node (lf 26941055082509) (lf 9224371956933029675210) (lf 125357748158536) (lf 118760812511306)) (node (lf 34638576050203) (lf 6644391979) (lf 1130480481410842632) (lf 34638576050203)))) (node (node (node (lf 1335443) (lf 8523358271) (lf 811091) (lf 1130493675819008012)) (node (lf 945853788618653843) (lf 40136939708425) (lf 3244303) (lf 1130525564072607792)) (node (lf 2886000675) (lf 12544200349672429731860) (lf 3375485) (lf 828750301761896460)) (node (lf 4228243499) (lf 139652943790286) (lf 9371783753541599313964) (lf 1071957877390688292))) (node (node (lf 11074117765) (lf 106115691389105) (lf 2040053) (lf 16845766704)) (node (lf 5972959241) (lf 972888033719779464) (lf 3391797) (lf 138003608305758)) (node (lf 125905692565637) (lf 5973368903) (lf 8043645193033766928412) (lf 7305604288900155785236)) (node (lf 1450033) (lf 1603336999258325028) (lf 9371927876426256826426) (lf 972881985465417790))) (node (node (lf 85771571798148) (lf 15235342531) (lf 3113052) (lf 137999044902938)) (node (lf 18143888236557) (lf 6375989319) (lf 3490125) (lf 693629116385280008)) (node (lf 96218878664867) (lf 136354006204616) (lf 139649520484396) (lf 96768432144426)) (node (lf 20669825044) (lf 1108016365720846534) (lf 119860995244116) (lf 972886378143219782))) (node (node (lf 10805715085) (lf 954873085387358340) (lf 1148555360443678942) (lf 1130507971215212582)) (node (lf 4228128799) (lf 1728595) (lf 3441003) (lf 7969885227341442498568)) (node (lf 103915460059301) (lf 6241869909) (lf 126458065109076) (lf 882790196339834906)) (node (lf 105015911211163) (lf 1941733) (lf 1130493675550572552) (lf 105015911211163)))) (node (node (node (lf 872488965) (lf 140200551866543) (lf 2007267) (lf 1130507969470382092)) (node (lf 696341) (lf 57730333745221) (lf 3277083) (lf 134704671424600)) (node (lf 15235063971) (lf 119311307530389) (lf 3473789) (lf 738667311682322444)) (node (lf 7449600047) (lf 827491) (lf 119858310889516) (lf 891813892429758502))) (node (node (lf 13221798021) (lf 106115288670369) (lf 16712130791) (lf 16846094424)) (node (lf 10404369013426501156891) (lf 119860593516738) (lf 3359031) (lf 5903588682303826657288)) (node (lf 1026915284114751620) (lf 8120901717) (lf 125354795368476) (lf 7305793440084505690132)) (node (lf 11879702701) (lf 9003074083391570215076) (lf 139650460008506) (lf 107764488405060))) (node (node (lf 1216014783430770704) (lf 5704851525) (lf 1941725) (lf 1130507970812559392)) (node (lf 88521223397517) (lf 1695943) (lf 3408215) (lf 720650714149552136)) (node (lf 95669055742114) (lf 52232909905995) (lf 125356808634426) (lf 13154844740)) (node (lf 2539558) (lf 1108016365720617126) (lf 125358956118106) (lf 2539558))) (node (node (lf 11879456905) (lf 1630279) (lf 3162371) (lf 1130534359494672422)) (node (lf 1318945) (lf 6107586627) (lf 3359091) (lf 972852293282758664)) (node (lf 130303739076749) (lf 761885) (lf 1867876) (lf 909828290536620064)) (node (lf 9224218816401005428890) (lf 8523735143) (lf 138001058430984) (lf 9224218816401005428890))))) (node (node (node (node (lf 548869) (lf 12953559213) (lf 17114718383) (lf 1130522262853320712)) (node (lf 1204243) (lf 1035941177416278210) (lf 3318163) (lf 1130514568553513002)) (node (lf 105563922071696) (lf 14698569923) (lf 3375481) (lf 90169349013516)) (node (lf 8707709974640019669132) (lf 1826911) (lf 136354743648356) (lf 828755800930730020))) (node (node (lf 4630618117) (lf 139650796044462) (lf 2023603) (lf 1130534357749841932)) (node (lf 85771907383428) (lf 119310502125765) (lf 3195179) (lf 138001460822078)) (node (lf 15235113123) (lf 119311307415701) (lf 94568469331996) (lf 855785093665898508)) (node (lf 11745452199) (lf 15369789635) (lf 139649520484396) (lf 792726999885283370))) (node (node (lf 13422895236) (lf 5033746499) (lf 136905775325369) (lf 1130494776270176282)) (node (lf 102265051635858) (lf 5033730061) (lf 3408193) (lf 12349145096)) (node (lf 126455515504802) (lf 66526426865737) (lf 105564659515436) (lf 10738270240)) (node (lf 12953460881) (lf 57731273252903) (lf 116561655005256) (lf 1071975470918910040))) (node (node (lf 1187857) (lf 125907571876035) (lf 210015244632158) (lf 1130496975964553252)) (node (lf 6936696433977169445004) (lf 16040714443) (lf 3318163) (lf 101164197412872)) (node (lf 26941055131685) (lf 122610379350171) (lf 139650862661696) (lf 118760544075846)) (node (lf 16644571321) (lf 66527500738633) (lf 136354743648356) (lf 16644571321)))) (node (node (node (lf 1204357) (lf 1564735) (lf 1958065) (lf 1130484879725854732)) (node (lf 14161191059) (lf 1646665) (lf 3195149) (lf 1130507971886301232)) (node (lf 1335331) (lf 51133264076821) (lf 3539321) (lf 828747003226963980)) (node (lf 3288719399) (lf 140202699612367) (lf 7084387488397454164012) (lf 882806693040783396))) (node (node (lf 11074084997) (lf 175926223028256) (lf 1859763) (lf 16845586458)) (node (lf 2214764553) (lf 14564270277) (lf 3211569) (lf 1130534361642156102)) (node (lf 3020201989) (lf 9002984002601856041108) (lf 126454307012636) (lf 9932963860)) (node (lf 16040452263) (lf 1035953273856082082) (lf 116560715481146) (lf 972878686393663536))) (node (node (lf 9887652997286160605188) (lf 15235326147) (lf 2089211) (lf 1130512368456482842)) (node (lf 119859250946194) (lf 5302214727) (lf 3162439) (lf 5903651732698609958920)) (node (lf 1400875) (lf 14564360392) (lf 125355869110316) (lf 107763145932836)) (node (lf 102266595197074) (lf 135805726941351) (lf 126457259802696) (lf 909834883848290372))) (node (node (lf 3288473609) (lf 125907571875973) (lf 140204310388927) (lf 1130534359360454692)) (node (lf 8117414155484147122316) (lf 1695945) (lf 3424613) (lf 8191237149027105013768)) (node (lf 1351106279510458404) (lf 9224371956933029675162) (lf 139651399532616) (lf 828750302701420570)) (node (lf 172627486793770) (lf 199018987405386) (lf 16845438984) (lf 172627486793770)))) (node (node (node (lf 1597587) (lf 8523341883) (lf 24831082578) (lf 1130494775330652172)) (node (lf 1220629) (lf 57730333745223) (lf 3260687) (lf 1130534360165761072)) (node (lf 11208532131) (lf 12544200348022960848916) (lf 3391869) (lf 7231844329804901122060)) (node (lf 7449468971) (lf 17047478478) (lf 7822320301741961707564) (lf 882795693897973796))) (node (node (lf 13221601413) (lf 106115691389089) (lf 2007269) (lf 16845881406)) (node (lf 1269787) (lf 1663051) (lf 3424565) (lf 1130534363252768862)) (node (lf 94569074278532) (lf 188022797303890) (lf 116558702215196) (lf 828750302298767380)) (node (lf 11215908654132681342992) (lf 125909316706469) (lf 125356808634426) (lf 104465953521726))) (node (node (lf 94567664820356) (lf 14161633475) (lf 2056429) (lf 1130534358689366042)) (node (lf 15944730714125) (lf 7449731143) (lf 3424597) (lf 828750301493461000)) (node (lf 102816082665643) (lf 1794139) (lf 105565599039546) (lf 118758665027626)) (node (lf 20669825044) (lf 1108016365720846502) (lf 125358553464916) (lf 20669825044))) (node (node (lf 11879456909) (lf 1026930679425286276) (lf 1148555360443678910) (lf 1130514568285077542)) (node (lf 4228112411) (lf 696403) (lf 3457387) (lf 8191246156226359771144)) (node (lf 95119232770189) (lf 761947) (lf 136353669906516) (lf 828753601639006240)) (node (lf 9224227824150620029098) (lf 1941677) (lf 1130494775062216712) (lf 9224227824150620029098)))) (node (node (node (lf 1409359877) (lf 105565935583406) (lf 2007219) (lf 1130512367516958732)) (node (lf 5704491029) (lf 48933166948361) (lf 3178785) (lf 1130511271360757822)) (node (lf 11476983971) (lf 121510330785989) (lf 3506557) (lf 828755799320117260)) (node (lf 11879702699) (lf 843875) (lf 8486484153190006341676) (lf 972878685722574886))) (node (node (lf 1188989885118226436) (lf 869299194305118384) (lf 17114783975) (lf 16846143582)) (node (lf 10404369013426501148690) (lf 13826089154) (lf 3408183) (lf 81372987424776)) (node (lf 125355869642884) (lf 729173) (lf 136349911810076) (lf 118757591285786)) (node (lf 12953460911) (lf 1099008066820014244) (lf 116561118134336) (lf 972886383511928902))) (node (node (lf 1433745) (lf 6778593349) (lf 1941693) (lf 1130514567882424352)) (node (lf 103914386186389) (lf 1827023) (lf 3490135) (lf 7305649318299359805448)) (node (lf 102266259734699) (lf 52232909840411) (lf 136351925076026) (lf 14497022040)) (node (lf 1573049) (lf 9076870067985174806694) (lf 126458467762266) (lf 1573049))) (node (node (lf 1187977) (lf 6912811079) (lf 3187075) (lf 1130500274902138922)) (node (lf 4362346525) (lf 6107586579) (lf 3391859) (lf 999873891047030792)) (node (lf 6936768500368374268044) (lf 14832853205) (lf 1884262) (lf 972878685319921696)) (node (lf 9224227823600260169882) (lf 17114718439) (lf 1130507969201946632) (lf 9224227823600260169882))))) (node (node (node (node (lf 286739) (lf 12953559197) (lf 140203773452463) (lf 1130525561388253192)) (node (lf 1812111379) (lf 126457260597442) (lf 3383707) (lf 1130525563669954602)) (node (lf 10805805200) (lf 14698569875) (lf 3408249) (lf 93467883945996)) (node (lf 8707709976289488437388) (lf 8523604059) (lf 139653278580836) (lf 765702103586127908))) (node (node (lf 2483200005) (lf 1581121) (lf 2056419) (lf 16845537300)) (node (lf 116558702747794) (lf 14564270279) (lf 3309867) (lf 1130534361105285182)) (node (lf 8338730055520019054755) (lf 121510330671253) (lf 116558702215196) (lf 87970862596116)) (node (lf 12819226795) (lf 15369789603) (lf 8043645209526441345082) (lf 855785095679164458))) (node (node (lf 13422952585) (lf 13356277955) (lf 136905708437720) (lf 1130496975293464602)) (node (lf 119857237680274) (lf 182525104832580) (lf 3522881) (lf 108860778528776)) (node (lf 15436406946) (lf 8120901717) (lf 116559775957036) (lf 93469494558756)) (node (lf 864788446912544912) (lf 61029808136231) (lf 9150539933640156676168) (lf 130854232637544))) (node (node (lf 1140957193) (lf 125908377182403) (lf 210015244632126) (lf 1130500274499485732)) (node (lf 8117288054694580748428) (lf 14966972615) (lf 3514795) (lf 7305793433487435923464)) (node (lf 26941055131661) (lf 122610245066907) (lf 116561655005256) (lf 122059079008326)) (node (lf 16644571321) (lf 7449894987) (lf 136354877866086) (lf 16644571321)))) (node (node (node (lf 1335429) (lf 4362592315) (lf 1941681) (lf 1130488178260787212)) (node (lf 12013756563) (lf 48933166964805) (lf 3162383) (lf 1130512369932877872)) (node (lf 2617548835) (lf 51132995510293) (lf 3187075) (lf 7231817308207136849932)) (node (lf 4228259887) (lf 14967062734) (lf 8043618180232095678508) (lf 909828290805055524))) (node (node (lf 13221568645) (lf 106115691421881) (lf 1728691) (lf 16845684774)) (node (lf 5972959253) (lf 13490495625) (lf 3244337) (lf 1130525565817438282)) (node (lf 6778363941) (lf 9003002017000365523092) (lf 136349911810076) (lf 828747003763834900)) (node (lf 16040583343) (lf 1876069) (lf 119859250413626) (lf 882809992917844030))) (node (node (lf 95118293082253) (lf 13624729795) (lf 2056411) (lf 1130514567479771162)) (node (lf 1286173) (lf 6375989323) (lf 3227975) (lf 7231817306008113594376)) (node (lf 3959791659) (lf 16644776148) (lf 126455380754476) (lf 118758262374436)) (node (lf 2523172) (lf 131407143297191) (lf 136352864600136) (lf 972885278631592004))) (node (node (lf 3288604689) (lf 125908377182341) (lf 140204310257855) (lf 1130496976098770982)) (node (lf 8117414157133615890572) (lf 1646737) (lf 3457381) (lf 882780300735184904)) (node (lf 97318390292645) (lf 9224362949183415074970) (lf 1736788) (lf 7231844337501482516506)) (node (lf 172627486793754) (lf 199018987405354) (lf 1130488177992351752) (lf 172627486793754)))) (node (node (node (lf 1597603) (lf 140200686117051) (lf 2023669) (lf 1130496974353940492)) (node (lf 5704425491) (lf 48933166964745) (lf 3293455) (lf 138001461477438)) (node (lf 11476967587) (lf 121510599237843) (lf 3416479) (lf 7305631306099873546252)) (node (lf 4228243495) (lf 139652943790286) (lf 109962706092076) (lf 891802893152731172))) (node (node (lf 11074183301) (lf 106115691323553) (lf 2007253) (lf 16845946950)) (node (lf 50031738724379) (lf 745547) (lf 3473717) (lf 5460866824533992112136)) (node (lf 125355869642914) (lf 1777753) (lf 119857237147676) (lf 7231844334202947633172)) (node (lf 1369121227842879504) (lf 1099008066820260036) (lf 126456320278586) (lf 1071961177267748926))) (node (node (lf 94568470151309) (lf 15235375299) (lf 2056413) (lf 1130496975696117792)) (node (lf 18143888187405) (lf 7449862223) (lf 3490133) (lf 7231844327605877866504)) (node (lf 102815948431523) (lf 52233044189259) (lf 109963645616186) (lf 118759067680816)) (node (lf 20804255782) (lf 1071983720075411622) (lf 126458065109076) (lf 20804255782))) (node (node (lf 1187981) (lf 1026937276495052932) (lf 1148555360443547838) (lf 1130525563401519142)) (node (lf 6375596059) (lf 6107603027) (lf 3285391) (lf 891787499989942280)) (node (lf 130303739125901) (lf 761941) (lf 1785946) (lf 828759099197227040)) (node (lf 9224227824150620029082) (lf 15906676909) (lf 1130496974085505032) (lf 9224227824150620029082)))) (node (node (node (lf 4630585349) (lf 139650863194298) (lf 2056439) (lf 1130514566540247052)) (node (lf 5704425477) (lf 57729259970569) (lf 3162407) (lf 1130512370872401982)) (node (lf 12013854883) (lf 117112149942421) (lf 3539325) (lf 765688909446594572)) (node (lf 11879702695) (lf 811075) (lf 9150566939844758159404) (lf 101166210678822))) (node (node (lf 9664798852) (lf 869299194305118368) (lf 2039929) (lf 16846274670)) (node (lf 120407060603027) (lf 14631420107) (lf 3506487) (lf 5682263782215928414216)) (node (lf 1368103) (lf 8120901705) (lf 139648446742556) (lf 12349341728)) (node (lf 106114751766673) (lf 1892455) (lf 119859653066816) (lf 108864000032838))) (node (node (lf 1695889) (lf 6778691653) (lf 1810621) (lf 1130525562998865952)) (node (lf 88521223348365) (lf 1958095) (lf 3359067) (lf 738665112659066888)) (node (lf 102266125508770) (lf 50033349713947) (lf 139650460008506) (lf 1507432)) (node (lf 16644571321) (lf 66527500755045) (lf 136354072559706) (lf 16644571321))) (node (node (lf 11879587985) (lf 12027736546106405347394) (lf 3195139) (lf 1130507971483648042)) (node (lf 4362346513) (lf 14698586323) (lf 3424627) (lf 81373255860236)) (node (lf 8707709976289488486564) (lf 14832853149) (lf 2031736) (lf 7305793446681575456800)) (node (lf 12953559227) (lf 16040911055) (lf 1130511267736879112) (lf 12953559227))))))
set_option maxRecDepth 524288 in
private def p14760 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x109c20f844d04f60f7447d86770cf6118c33c85e291f72124227844d08a218fc1e385b1042a178a47cc19d00c523de227844d08a21aac35684630b6607ac34188f5833a11440ae81c38386018a479c07f020d23c6424844f089a1aac35688ef88c615e2337c66f02e21852476c61b02e219fa472c01505812126424844f089a23941cb48eb884e107c2268189118923a6226845101e2089432d48e7889e0b0a472c2dd1091238e34581710c490f3e0d683ce91c30efc28b48df889e0b8c15f48dd878e145a338c27b059a231c3424197831e065c33848cb8352232a46dc44f089a18aa0b8c19d02e119e61e0867891b30b6415f4849890a212246bc2d911ab020c03146a7908e1a9a2ddc44d08a216ea438c2e510e1234e03682cd0901234603680670c31233e03682d3078a1202466c2df081a232c03186910d0a083422c845508a2020403b865d0482187c0c1858d82ce1632465c45908aa11440ae816100c6045c03b8186919311440d48161002e113c17282c2918f0b7c213841f089a227c0d488c587b21022461c46310bd2306231838a9093230431e41958d6a0d74424419383260652424c44f1091065633f81950d4d23061ae86389097221c32a4539889e1134231835d0a71064e0c9884a879f11341e744818532120245fc1650b2522f640486ae88fb11f435682cd0d61163611481eb0b1922ee455818f0cfd22e602d884d091e143c25584e50cfe0594334448d889e0b3c169848c916f113c16782d30d4221ae404869e833721ac0cc819b0ce521ae33d81970d4d214643586ae8a2f21440a044fd8a2e13f420a48b5889e113422888b3841e084c2d948b1889e113422885c1042a169a457c037014912be0e082408917122c25748ad889e0e42455c19303161a321e7c3cf0811217e1f486ae9097066c34544e5845206e216bc2d71095129e228885e892f125c0a884e5094d22a608b8182914f0674337417188a205c40ae482f905e073a452c43f03c50ffe031814507fe109c20f88a4906f20dc04480ee914b0b6c1e948a388b211542288187030a06740b0489f88a2227a261c5170985228616d82470505227e08e81a502c12276227844d0721226e0cf81429133110428ac4530a0e145c28a40cb801a00a407780ca912f13dc24a4895833e20f2449c3f90821142628585089123084c0dc488f8d420b44353488d88a2057c445c013106d222614f801f0079221e32383e90c9d1fce3f985ee908b0b7c031462b85d60e4a314c665108d183631586290c1a0344307462981ae034c314462b8c56190406a86108ccb06bc42246138cca184c30b4885889e1a144048682910701b403485ea8ccb05ac0b386648917140c2454881889e180c404860090ff0174085487d8102042a43dc06f00da17c243cc1cf105e110243bc4550821184e0b2861290df19d41e386a8909b21340db47e7882a114c3f384fa890f121c234405180ee00cc02844d185520102251c2e710dd127e22c8457005200ac076448585b221c223ec2d105aa1aa2002c49f094611f4242848909a20012240c05b091e124c23e84810912133c002c005007921d625184e509a121ce089814090e3113c15f486f889e11341cb486d8026058242ec85d0cb11a3e22782d105aa1a44404868e90d72024355448d8c9a2024327404d809a06d424684ad8a2212b2434c02b007d219e16c8062800b001413f486580520152431c1ab0285126e27b849a90c311442268233043d217e0d0822490bb036c42b485988b211542288183030e069c42c485b830e216608b8160899b143c266422188a211340d082370441215e228844f01912156038803e90a700a401f48518946016c2428496827b069c0ae4137826e003c09e484f836a213602d84ab0a1e123a425c44f05a60b3c424c6ad10121ac2423c455108a0684208484588a2210e226822490831144226883f80ba089241ec115028520ee123828690730044290c01702690abe01782ae890f148424385138a26114a41bc451106b113c06647fb85ce0e5a260c3fd08e904863fd84c0823f047c0908430906710cc1a58446906310dc2304825904a1302417c5070967145c259482d8a0e110a415c061072920a608d80188977148c25d47fb8a4612c225ac1d108a61fec25a44ff89fe105226ac50b09a9209e226843908e9137e29184de904b148c28248238866111a26cc52309b1208622881f703f207240ad481f903210c240ec50b0969206e0e281bd00c5206600980150759205e09288158352056a409c20708c1204621a83b708b60ca2407c00d002a09ca406c1a702b5202e03d803e90130b8412782c2900f000c402c18d100705040db849f0a1e12aa0fdc45103f5200602f838e8fff017c08347fd88a613b43fdc50b0a31046e08c811b08611fe617580628613023418447f780f200fa225c43308951fd603d80428fe7180c1ae86068fe30b6c142c2a3048e0a123f7c2dd07250abe03e82af00810aee16c82ba8fdb0b6c15482828fd7114c11585150a2e13123f4c20908c10d861ba82b706c2114c26f87e78a46144a3f2c1a902b913ae22083b10a0e12a628b84ea82db05b422984a909f2146a3f1c375056e0d8a3f0c4410fbf119c28287dd8a4614823edc091018d1f66215842307b20f4c3ebc1ad02851f5618083030031052e08e81a50295) (q (ReplayFast.packedGroup 6 0x66c0328001010a01ac16782d105a501ae446806b06b618ca000c0010c59007605d801d113e1332042c4a70c7d007600e800705ba021200ec62f017601940cd82bb00d609ec23e801d0c6622341adc1631099007615d806b04f611f400e86310c7e044c4378516857709ec20f842707ba000432a8645078e0004226889d0ca2118c2c440bb8002113c22882df057602ec0d683cf0c9a215c066806301120d6a05dc2df010a0b7c227844d072e02ea1f5c5450a8608442a940bb8c5e019416f82bb0176215c035844f08a2033404483eb035200540cb86310c6e0a2c31c811311c20b3c31e43eb80c60d6e22c845708fd02ee0cb8001089e113432783970002232c32383eb0c9201b4227844d08a2001c328848d017621340a785b306b60d5c3f342bb85be116422b844f08a2122442b80cd01120aec0d6806308ff020403b80ee85770b7c244808500ca01ac15d81a9003a18e2042c44f089a0e5c003406b80d601b442e88d0803b0914166819700b61244288847f0c6218bc2278451019a0224042811300160074313448985be0194000844f089a1924327818f091206b420483bf0ca6234c3f78006891301940008649089e11341cb80010c8a063c0038651119e194a15dc27b084e107c22688c480cf22ac45d867c80cb00042278451081a019c32586a7019a005403283e905761a82032c06700ca067433f4067890a1034033849509120674266449591f21252244c45908ae113c2288488892b0004425406780c2019c44f84f7092a19e227bc061081a227c27b844f08a203340098145084e107c13d83d289ef000432a88d7110d019e00082dd00c2113c22880670cf213dc066801302c2125624a83e911ae0b6c35444f785b61932033c06111ae001c206819b00c2113c2288067019a004c0b084cc80cf0b2c030800108a21954322888702e20584307810d00ce2372266c63f0c72129e1f486308913215c066808900c601d403f80ee81f3133424440658002113c228864b0cfe21b4066400781f218f2000c00100ca001c4238499835e2112003c4a7000e1264353848509ed1266228844f10921264253c849000201b4003844f089a129c44e868d0d2a23bc34944a7909200040338007089e1134471889d11da129c44f88ef0d0d129e00080670cde227400388e31092113c22684a711de23d2253c849000e113c213841f089a0b6c1ee88f1078e178c253846305321aca253c44f05da172a003c2df081a00040368451089e212400384990d19000600088470cca00020c9c2290b4d000600082cb089e11340c988b7072e1a8a24cc1eb0ab1064e0c981eb08a2212422785588903059c2c74221916a22c20c9c00103260b5c16982d505a20884227885085a7113c22687ef0d6906e63478694832700040c980bd0372221416788db0d0d06e6169867111be1a1a05ec2cb1195001e465867c80030004003884680a3018411240078cca000602885b1094e064c000889f1176016c2488511094a126422681ad0372001c16f8409079e0efc34f84810d49001e0d68849089a07ac05e800702a2059c16f88710812018c46683bf00ee188c1e788d30c3906e60d6889f089a0b7c20483cf077e1a0c240868880030004028c19310ed00062d8819300020144455805b091e143c24481b90d3e19cc08988e10fe21a7444486a48373129c424844f089a11440f585b30177016c247850f09562242028c2df03260144465867e80a316c416f84a70326063c02d848f0a1e12ac46581b909ca089c43e8656800300040c988ab094e212402d84910a22126425288090ce607ac05e80bb000e033c0a8816302ce059430a80510cc5202624985030942123c28784ab10e60f140dc88b50d49000613d84a705be231c475867f01ea000414c86888d5b118c1e385e2894f064c319400180b612442888499091e143c2558489109219fc01e8001017a083c0dc4193894e067c0c982cb11a9088625188a68327129c0cf819301ea23a411085b1913a16c233dc44f089a11440f584630b6519e616f82db0d59125616d86828327129c0cf844d08a20894253819f113e19e420688090cf6129c44f840d0326125233cc85f05be129c44f82dd0cf1217e253819f113e0b7c0c98495101319fc35388d709ef0fa4350449580b6125427b84e31092230431f46ab889e1aac34386b51012217a33dc4a7113e113c22683970cf31ad4343848510bd16c607a80f70d45129e22684a71092113c33c80830cf60b2c206888f0b6221aa33dc679089e113433d87ef0d4519ee33c80831092113c07b867b081a1a9c2d8869f10121a84031819d07d219fa2d8c6a70ce6113c213841f08a209ec1e383dd0b62018c0ce867f0376053c2ce467b8cf219cc16c82db05be1a8434f819b0d4e09141e3805b0926140c267827f05321a9233cc849089e113433c82cb072e19ea453c44f05960afc23e467b8596113c20682d70d6a0b5416888bd11ed19e644e8849089e11342288679081a230c33b867b08c6020c2d9806303d6229a461c0f50cf210340cd805b092a13dc2718849089e113422888fb101218fc47f81eb118616ca47fc8ff11e923e604188f891ff03d442488c091fb034c29c48fb9092113c213841f089a11441ee88f70c7e0f1c2d885e303d6118c47ac8f50d0d19e616f867905b623c233cc849089e) (ReplayFast.packedGroup 6 0x1cc00085f908b2113c22a8451035a1f5c08a85f302fe05942c787f90fe501be00085f90c061164227845508a2060c2f5816708f901ae00e8041113e00042fb80790d0a00fc014802f0c2e0b14340405b803a0104206805b113e019e000844f089a182c3f7810080b701fc0cf805b001e0ffa02dc07f007d0076020806b01761a8443b868d0cb601bc07880010bfa227c033844d035a02dc00e869f048a016c2498503099e0b7c20483bf0d4a09fc14882af0d3902ee22c806b0482010444f80bb0d221974342822903d622741cb40bb808201ac22c82410176227403e84590482227c429847e8177227c000844f08a217dc2fc84890be101ae22688ad0082227c05d86a10cfe103403540bb8082227c05d868503d61abc22784510b760e1c2d740bb808210340b8807b033e227c22c8457084e107c07980eb017609ec1e982cb028903ce03d8852816f0ba41e74041808202dc07988db1096000408385ee81e702dc02081050c96065c0798649000217bc22c844d08aa11441ac81070c86191c0bf816507d503ce32580070c92194424680010bde089c1ac86430326019430740b78082193c082864b032e192432080f50c9602dc16684a30c9902de03780f3016d03d608280410c96065c324864100de03cc328848d016f016c247850f09561392020c105089e113405b86a100821fbc351835d000217f41ac81070d1a19a422c844f08aa19fc0bf81650a91010605b81050d4221dc339889d008102f60d484088083196c07880010bfa114435182cf00fa02f40d488c702c20aa40078040817b00042fe807d0d1a01bc0c6805b0926140c250867f0d4a21cc45c83c5005a134434f40b7889e11343f780b7017a041400080f50c061ac43578463020e00043018359037103d607a80b7020a0ae407f410780f211441ac8107007d0ae615c810b80e6042a15cc87f0571040600085f70fe619ec30340f5816e02f4082819701ea000411381010c061a44357835905ae19ac0c980650c3d06e6335869108b2113422a84510d0a05fc0f588be8203041405b80bd01fe04040dc83e700021fcc3038463089e11342bc41b988b2115422882b900ba066c1ac81870596057a080c101044e065c07a80010c161ad41ac82d70372019431241b98cda064e034816b109d040600084510bf201e41ac8101020f003c01488a302bd0406000803f0bf103fe0828107016f11640828241017a065c227844d01fe1a4432e822900de120432e86b101ea113c226845105ae118c02d85c10b52123c05b850f093a040207fc105017a064c0dc889d08b2041412080bd01fe0194000844f089a182c2f887f30c0e08a423185c081ff1164120845701d60ae402e80ff08b2115c07582d30cc2197c29c88690c1903fe227822907120b4407f862101a60aec2994389889e1ad4312835d01a614ca169c0010c1617c4169860683731164120844f089a19640dc869501fe1fbc34942b988b21154228885b02b903fe0cb80f5089e11341ae84630b8203fc1c5805b112e138a0c9c89d032502f622a8459020a0ae40d4845102ba058408b8187017a01cc42240bd857211440d4815d02c604140cb80f507121a4432e822900de02f44274389820a0ae422a8459035211440ae8161022e061c0078163032e03d400080bd07120bac031807107ba17e21c4c4590482065c07a838910aa0f7600085f110f608a44274389889e1134228869306ba22cc2df42b9820a065c07a80010572180c33a8685022607ac1ee83e70d0a1a4422c844f089a115422881830c3e059c034858f02a2164c25285110922016c1c484818fde1aba1eec68503d61a4422c844f089a090432e82290c560e5e22784510b4e11342d483870d5d0ae6082844f089a0e5c3f78107820e125415c83e703350ae60f58105032e03d422c844f08aa11440c1848107ba059c034858f06ba0ae433b805b0226125a240c001089e11443f984810bd512560f58081089e11343f7800108b2115422885f90d260d741ac817f0cce163c0b488650c31041e00085f70102041c24f87f6891307ac11482b70b4d0e5e16f844f089a0e5c0c9c459020a09040c9806508ff116422b845508a2060c075847f03d6122424a835d0cbe16343104495889e11442d3858f0452059c3084489889e114432c86190d26034c1ae853088ff113c33e86170cae1a1c069822906ba14ca0c9c001089e11442fb85f90be21fcc0f5819288fb0adc2c743e780521fda1eec45908aa060c22784510c3218841ae858f0c260d6601687f6832b00b440540bb889e11441ac81eb032a1aac33d8531017619820cac3e903290d6634586170cae23f434341718002116422b860b0fe6181c2f8867b0bee05c407582d391fa17aa082c10500020d642fe4105820a0674169808305b6018a1acc10508a206741ac816085a71144082819d02c210341ac82d306bf020c1adc2dd00c50d6603d82ca85a7107c21383dd0002113c22685f50c1618043f986ad0c0d0b2e007803e820b10342664085810a041215dc35f06b20f9c3f3419b800217b205dc0d30c49021624f803e80d70fa4353406580522152000c00100ca06bc423406588a2210c000401d85960b341e7869e800318d400e844f08a2000447280cc803b18e405d801d113e021200ec01d089e113403280070ff618da032c6390176))) (q (q (ReplayFast.packedGroup 6 0x9242f5462586ee14d61bd85348c4701dc0c145158a2a074a284c5090579188616c82bc8c3f13042f2461d849e0b8415e461b85f21f9a30cc435099d0ec61cd87fd07610f6e1ed84428c2f1f540fe82d10492028400c44cf88a2133a243c387090d1856102848889bb0cdc26e461381120292308c013002a058403082c28c1f005400880a88c1b13e406680ec8c1720940f6450984ae092415c44f38a1213ca304c3a30c0f10ec1e943db87b6141a302c4390949180e0088138882f105c23041bf837e061a300c11704f517fe0d484108bfb0a9c1eb429d88720b4a026c06900990a5e14b829c8beb0df42fa450380ee140a071c07301c517ee15f82bd05fe09240fc45f985d606a403145f783e60902284c509088117d606085ee8be7108c411419f833e05222f8c013001a04e202bc115028d000e0368002800b01dc02b4003800600120c0c25f09f501c603881808bdf0bfc16743ab875600622f6c33d068617620ccc3c7033117ae09a827a8bc7208c21182d085430fcc1364295852a0a6c373429d853a1f2415087ca853b0a7414f87d2852f0a4c14c82970f9d0a3e37b828f0ddd172e1d1832c87b712cc0ea43d787b610841eb45c18b821dc406a87168b83035c068871081f310d413c400980121b0435b80d30d7d002600486bb01aa1b32004c0d701a21ae2001c009000603e22ddc3f30571090e10281c1048516ce1fb8460891712040e741b7891606da2d8c73f015a1ca22d4c4b303a1169e230838104e5164e10b81ff048105061d183d8800b00140a0458f86fe03ba0ccc199028115e61c081fc805300a42bc458d823e050a2c4c257086115e603880428ae310e4411455988a207fc230447d87fa10f416b42b388fa0aca2a9c02b008909b61d182b884cb0994136801880cf00340334545806a016229cc39d0fcd14ce106832f887a0cba298c16b0e39148e21c81f4871310ec0fa431187120f9c188451f86ee130228ec12f039d146e1c7832a8a331cd439780d30e01145e0e884150a1a110a28ac3bd096d144604c81d08a1f0e6c1d844c7898e0fba189c313071513b62768310824b15c412e85668247048c09284308a1710c409281fa8a0711dc104805280ff01fc11d81c68a0301fc03144ff85d20a2227dc39b076513e601b80a889ef068410e41b58342071a0a8c1a700c5016e0c581b500b6054227ac1f3034e0872278c3ef041a05340c940ab81120312053c0ab001a029a277c2ff03f909e61f9846084e309c4008827889db0f9c1db44e786fa0bfc16844e585fe07e2271c129039d0fc61cb83cf07e11386215832d057200ec125827289af0dfc26b44dd84b207f226bc0c1059d135613488108627135418944d3874e0e9400c44d185fe0aea0e1c1bb0385133e100846086c70dcc1b144cd880a018a264c33b0981131e1e7839689831454221436385ee0d8a25cc1a703e6089213fc00d026903e613f80f9007912b6040835a803f007c036829f00790d9e1b387da80ab00d402a42b18562011a255c2dd0729129e1c0846084a7094c128843081c7038c02944a588060b5a251c013014908e611c84608943103c230449f838e127603082f0892f01d4019849686bf06841af449782f2015224ac2e70515124e1738288824304840f6449185b60a0a247c2db05e1123600b8274891310cc230447f88fe0872241c03300a512061b784b088ff06bc16b447d85b60a2a0c0c02900a505f60c0845d02f911ee039805488f301dc029447780ee0152070c0e101c61182126c24d049610c2011c069004605ac026447581020bc2239c37508c70e2c40e81ce88b321d413f400180021fca229c0370269112628584fe888f142c276436d8a1e0db220cc4c9098d105626484b887ff139c27043eb89ce13721f3c4e709ad0f7627384d2879f13e427a43bd89f213ba1b7c52306dd0eee29184f08773147c22943b78a3a114a1cbc51b08a50e2e28c84528713140420a436f89f61052005c48300150db623d800a86d7069c10b8160866310ec419432f889a1302196c43507710cae22684788653113423a41f788a207da16bc44d08e50b4e226847685a310dc19542cf889e0db2165c44f06dd0aee227836a857310d41db42ab886a0ef213dc435077508a621b8330844310dc19641fd886e0ca20fcc437065d07d62198448837311440fe419788a207e20c9c45103e905c60008880828b10ec4114107805a1fd2082c0010c150406000860481ff000430040f5800217fa079c0010bf103c600085f681cf00042f940e5800217aa065c0010bf902ee0008608810b08140bf406f81ce117c072405b895a1292020c06b10c2007600e86990082007434b4041803a010422c823d00b5007600e844f08a201bc066800d0fee066a037c459008209040ee4067802a09da020c01d0082113c22880cd001a019a035c0010bf5019e03f803f0335016e15b822080830074020880b0056116422b844f08a2032a020c00108a2180c206860b07d217dc0ce888b02c100763168041003a00042fe80790d4200fc014802f0c360b1434e4041803a019c02080790109010600e806700f2010402d8459047a011c01f800f00d61064213841f03c6051c22382ab07a501ae0338041003a01e401f800f0fad019e03581eb00b60074020889f00de019a05bc1150fad01be020889f00de) (ReplayFast.packedGroup 6 0x7840ea85de83c303a42d180fb0406030413c81e087cf04bc2544397872e0dca1efc12f0a290f3e19b864305a10b2610180c1059107861b9842f025e0724074802103c10ef61c085fa83c30e040e784b7077a13ec12c81f90146078409d874a86e70dcc2a54027819e009a1b9c373073603ec1c083b287570ea41d5437381d203ec1b085df0736075617c81d481f703ec0c0c347030103ee07d81810ade13041b983ce81f703ec17b82f303020e6c27e43cf8ba6166c097830a868f0d1c2b743b3825e122c179839f825e073c25b8415077a14341d984dd08850d86060820303ee10dc17f85f505ee11bc1cf418181d200842f2836106ee03a42d1812f03020d821cbc42f05ed0d8607485d881f70d8407d80210baa0ddc264436181f603a401085e4861f0ff423e835f08210c361ef857c83ab120431540fb81d203ec0ea839b06760bd427e430b861e0c2c186851483ab03a42d1812f05ea0e6c0ea87e681f717642cc839b025e13ac1ef83e50bae1714197847d043603ec1c682fd85de018a164c27905ed009e1ba84b505f2009a074c0e9004215ea130c1d109b60cd2074c0e907360e5c32f826105920be41c3836085930e6c2cd812f079e0bf404f81cf096e12c41de836f09f60bcc12c82c9069607f21e7c37107020f3c3f341d587360bd41b784e90962075217ec38b0fce0bf41e7c2f50ba509862f082610b490e5e16380e907360f9c1f783970b360dd41f8439781d20b1c1f78203025e11cc0978647039e027c1cb84b7096220cc19883cf0fba109423385dc87e3084c24343ef8bc20fbc2d243e78c7e0f9a1f7c39b04c10f9e30d85be872f04bc0e784b7077a13ec1ba82c984ba1722130c12f05f2122a116c659053907c61a6857081f7174c07d82f9090103ee28e859881d3030410180fb04f203a207dc0fb05fe0b1c17b40fb84c20e6c1bf80c104060b240e581f102160e5c0cb809501f608340e884b10966131411686310b790bf622482f3088d03a610180c106fe0bdc21782ff05fa07ea05ac0b501d10f760e581fa876f0e6c1f7426184c20bda1cfc4510a1607ea17bc37f01820bdc26b426185fe098203cc07901dd07c60e481f1073d0ebe41382eb05390b2610182c903f50e86129828a83031ff40c0439f902a209a17ec00f00260bf21cbc0e901d600c4054436d873a0c421b1c1ad0b190d5e15c803b02690d163ef8442862b0d5c27942fd815211ea130c0c106fe080c13040ed88f600d407642fb8076148413942f78cb60b2a164c00f00261992163c1dd0a450986217830703f6003c332402184c20084101866708a20fcc327832d06e20ade094846284c3194405a80c1013e098414dc09b0969098604f83b707fe174c17c87e2804309840104279842e1952130c37f04f1021e17182bc804300842ef8651013e021c17b838b103a0edc1ff80cf03d2168c0e7812d0256002c25a40878ca21762010c0210ca2027c32884c90ba5008601080870ca2027c26440f787e6172a05cc4250651009e1c5881d039e009c1db83ff0fce0e8400540878ca2027c14680cf075e07a42cc82b7076e0e2c1ee83ff103a07440e7812d0256002c20982fb05fa0fc41b6816909960984164400b86c211243f180f7073e021c005409f86ee15ca010c1e9019e194401080b906ee027c33185df0a720d841c2847c813f0ddc1dc8415076e0ffc28f83450b92165c15b82f706c612d40e783610fce021c04f812b01ee0e7c00540b98ca20a6a04bc3f305550086328829b019e0ddc0f483b707ba0f9c1ff82c70b9e198c2ef866b04b60d843f382b705920c5407b83a1073e008404b800b8172126c00542c786ee0ee420a84ed0a3e0d142e482b7072e073c2e683f30c4d0a6e2b985d90b8a174c15b84c1076e22641ee829b058d19ae33187e30bbd11ee074847b01d91746201838e8ae70dd42e944ed86ee17442f0866b068a13b22b3c57307c6159a335c25b0ba119a61d381348a73179c33185388ccf10b41d381fa8ccb02a408546638bbe0bdc2ec43158bbe17641b983148caf195c0c946618cc20cec19c46618bb20cfc2e243398672173a32fc439042e194c32cc659104d0b9617182e50b1119761a881fc8cb70b8c1ca410b8406042a32cc2eb071d195e0e481cb003119560fb84250ca9042e074810b01d9195610b8821032e06a41944653842e0b4a278c2490579119e1ce83fb09e2119a328c38104f3080c21a845104f1193e1f9848888cb108c18c882286af0f8c22088990a0a1f741ab846487db0f641ea82e905050e5e1f683cf06ea0e5a326c0950a2d046e08d813489b712cc26d44cf87ea133a284c3f305b2142231cc12f0c71192e097854a8c930dd42ef4647825e118a322c12f0aa107ee0fd880d03ed190e04a84b48c830dd42f0463f86ea16fa31ec3750bb518e61c58447903a111c0e98639076513ce1f184f307d9145628a84fa8c73096404a81f88c6f0dec29e463586f614a229dc37b0a7518ce01d8601806e07e22f5c3f30bd5056e0ad83a70c0111961fd846489db0bdc27644fd89fa20b2318c2f506dd18be094832c8c5b0d34411462b8a3a168a254c82f08850c3e2218507095212cc0eac4fb061e07522c4c43905ad0de604e83790969095612a85888c4f04a42e545eb802e00442f543ed873a0fec1f645ff82b606742ff45eb84ae)) (q (ReplayFast.packedGroup 6 0xb6c14440d1880e03540688714880f1c3c06b876e85ab1c0c39c80d30e65066638980d10e19044e08982d503310fee06a876c87e300b408d43e98d8a02cc3ae43e7840e03aa1efc355018d0f3615188a0822300341e6405b8222059402d43cd802a09d20f0c017002a0782158c07d0561069608e81a502850b8641e802d00ba00fa015c02b0151093e170824f051502161fa8084878f06b40a443b9813616a201ec06d036e00f21d4c3fd07a50e9601d813a84af10ac16782cb04ae021a19dc44f06750e7e3ea81fc87270814257437587ea15621b0c3c707861efa001c18d00050d5e0aa802086a70df42f7433b86fe1222087c2d5021e066219ac4cf00410c561c08812861f09a42dd42fb87ea070420842d987e609b6134826c857f113407c41bb87ee06ea15ac37d09dd06661e38459033109e61d4828284e710f4203832884570fcc108c30f065d075601c8272837f020442241a3880613320c2c1a30a0105e610c8062809f013c0df4131852e1bac1dc86fa81e70e9413382b881cb0f3421840bf85fe0c0c0664007817e05e410480f3000e0394098818502660e041cf41cf85820072003c007030a077c078806b070210d41f987e9017d06ee1d38131065903ce0c2838101e50616003812183ce0d4c330875c820b0afc00e40f3817e0fcc30c40e587e606140c3827b03760e9c0b040bf81ca0a8407983f30b9604a405f8007038e073c01083430b86162c0908104839316c4362410588e6167a05fc0bf01e604141f981d50bd2072417f81f905720aac051866883ab02fc07985e90392071c0e741c98c82130205fc00707e602fc2e581290391073e25583608393008425485c30242168a05fc57f017e0fcc22185070966138c15540bf8afe03cc1378267000e04141f981c703920bfc16580bf00320e9c2218507096618bc0e741c98886143420c8507098612cc01081c903aa09e4108822b039e05940f642798b5e16dc18a85aa83ab1644108834504f20dd426041c98c7e13020e3c2d909e1048609085b883031e8c298878481cb0394073c3f301cd05c6314801c82db00b40224117833a0572083c5eb0579002e030800a820b0e04079c0e507e6039c15082fb0b95039600380e481e300bc02240e785920cd420840e58106127a065c3f30659002e02f81c6800f081c113817907e610d400583810ab2118422780e502c607042048859030604cc098801d02c2232402282b505b2062408280f3019605c41c982d51106001c42740e5886a0fcc103838108c2113c314801d05b217ac161400b840e05e41f9843501ce002c2ac8461089e03940e0885903060074308860c81cb05b41a9810706b2040407980e50392059c078811702bd041e08383e882db081c07580ef07be114a005c1d50206002c1f983e68017075408183f30592002c0ea80e706e208ec22381c903020cec0b685ac823310b408c83568017075408183f307ce002a0eac0e7040e05e41f983fb03aa070409883f1030505b609481b3029e05b2209c05d09390756073827f09f2039c13f83fb06fe05e40ea427f802609fa1fdc3fb00170dc400540e7840e05e41f984350812104c2ac8461082a040c1a980470202039407381c902d605a407980f1037a057220ac83701d5104e209810306e20fcc2e584150302226419d8566882b1054223c3530eb910561f9823b0591104e0bc841306fe0fcc19682ab074a203c139803903a9104e1b883f302f2081c204800a87ff0ffc39544098382061a1ffc6c9015a1d0a1fdc1e304850fc612083ef834e05821f4c66102010f9e0e082c887bf004c41a43cf91ce00721cfc7d50cb909e61fd859c82f305e413c83f3073e00cc09a83a705710ef60d7840882f3013c13c83f302f20aaa1dcc2910de50e7e13c809686e70dfc18380bf06e60e5e04382ca86e70dfc16780bf003105e60bc82c88243053c090420f8abe083c2b2436185fe072a1a4c7ad0f2205943d4427984f20ce601a8476866b017402f8408839307240c042f785ba0bc213cc27902f2013c1f982c88427084c10a855485930bc416f841084f300d410483f3086a0cb421383a50b4d080e0ee844a83d30e043ea801901420b420f0c1cd0499023601c80a88117022c046843083ab033403741cb86fe0aea090c1cf042204820c0c3390301072619d833f0b2906061a085c6825b04bc43c412b8f0a1e4c1f4878e82170e1c17c833481d307740fa40278436101419440218042009c005837101d20cdc09583750bb60bfc060836109ce0b2c0e480a30c2d03a6013802100160dd42ed812d085e002c1b88021004e03a42f28517012a0304164810a825b0084013800b02560d8431e412b804e008400583770ba9002e0e58337004e008407485e5001610bc25a80950676175407dc38105a1002e013802103020d842ed85a101d217940f483b9082a144c26f838b0702033c07d84b5039e0bcc095812d001506060c081cb804e0084074861e81f70f3c260402786e6072c0e4842f01f60e040ea8027066e0b440fe8095014609641ef80190692098c2cb402783aa0e6c01383e70b360be427e4027872e07840ea80fb07360dcc21781e90406009c2cd420387020e7a0f0c1d501f60e041b9842f0182135c165838d0c9a0ef20eac0e906e610bc07d83810b460e6c31c864906e610bc17b80e90736) (ReplayFast.packedGroup 6 0xd1c1104281870e1772110c58b098106660cc856c835706ac0cc81ed05020cdc2b6830f04d208841d38453012d0a0631a84c083570d1c0d5425b81860f720d5c62509810686213806b055e16ea0ccc1ed061606840cc802106f20ff421e825b098a0f520ccc343061600840f681a105b20e040d585810886141c2618199029e152a0d5c543076616d20d0c34703560cbc1858021027a0ff411583bf03da0a341bc821d04b606841eb82810fda0a9c1a441d787e610d440941ab868e0c2c01081ed0356087c1078581087e077c1a284430f660fe428285fd097604fc0eb41ab861600841c5837b013e0dc40f682ed040e10fc40d806307360e54200861d0576108c21581ab07a90e6e103843f1036018c20083d7035706ac0f1823c869310fc0ef81370f3a1b8c3d6834900d90de61bc832e8717017402f8103044a138a1bdc3470981083e109820e86f3086417e430b83da0c2c16c80f702521894231430b86f20c2c1bd8524861714ec1b8812f07660c2c29a437989820cdc1f285250a9a0e2c289839b103a07441bc836f012a151c27382f90a910f961c58647103a144429543e38b0e05fa19fc1790779001e15f800683db07b41f142e78c460b220f6c56903da0b9c21f833f03be0844003849b06a204241a1877c867f16440f6c33f03da03dc10ac129095107b619f85990042110c28384c307ca15342aa8215029e151429981ec8b330f94295837b0981165e0f184988b2b08941204591914a126210ac56907ca15542a68215029e182c22140eb811203aa2b9c2e9092a0b5a230c3a30282091c1f6422f845e1182280c00d04de15cc0798435057210ac21384210a01163e05084068b170ddc2b743e387c615a22c3c483030515ce155832d04de134a08cc42d023115ae0b680f10555046608c832c8933090c17d849909910f8e1f1857c81172064045456384c607a2186c56b061a1fac2b1456d861a15ea171c35305c6159a2b5c30d0a75155e16882ad03f115562aa85568acf0bfc1be850b8a1602241654565840e163a278c20509e1158621b844f05fe10c2262c42b09f6131217ec2ed05f9157e22e84108ab7100403142e787ca15ea13cc3d707aa0b9c13c403382fe00cc0c1455587ca156a2a2c56d07ca161a1fdc3fb05a1140628081f88a73116c208415f8246057a274c11106090eee1c781ea862b10dc18a43b788b200821d9c39b076508de27483bb076d065e0d481828183040c1c785f90182065a087c245021d061611b81848a3f147c169447f88f611fa29bc1a3065114c616e832a8a43085c28f865284230fd4108451f8ba20ca20b0c1610352069c19444e58fa21f341ae8772899701642a2803103f110a611284ca86230bd418842cd86fa1392001c2cd00050d8e192808c809b10b42128429085e0f641b1804c8a3b0e0411444d58842108c1a584d48a330e9c08a832c8a1b14dc1c3853e82cb059438c430785ae08920c9c20103250c163ea81f880330c1c1828018861310ac28641b7863e0c22019c033027101b60c6806d100e00f200fc06d036e007a28bc2170a2b07fc0c943618f8e0d843cf418586520614169426587ee14540dd82648a2b0ae426981330555016e036805a8a1b024c1d540c5891a207c062450b818a0b2a24cc08109310dce0098372809f081c02744dd854e142a20dc41b09b902160e0808488130fd420444d186fa13421b9c00d06e51026102840884a3091c12881f88a170b6c23a4501806e20a227ec0a5014e00e415a44dd884210b421384dc89f7028c05083aa89f306ac0a4425b84b60cba279c16b030d0cd61bf833488b30fd422c44a5882222541e683d6871b0e3425244f187ea07040b58408816f10ec3048141016e172a05ac095016913be21a85b28993081426444af830e05f410081a880930124257870684a711ec12944ed829206ac0c944eb843e1eca271c81b079505ae09b813907ea22a2024c049095e1d1c0b5875282cf01240b3818088ff094c141425b83560872092c12508fe096c2b5447f84be04920f5c47f05a5016e0f5805a89bf02f41de819287a308141e84479806211e226ec253050d136e10b83ae89af005400880a4899b0b8c03143c987921c8c38d81650e3d132e22e823c81631d7439480b10d8913260e0823c87d30fa439f422184d2088421585ba898b0e0416882ad080d0f461fa8418835f06bc03143cb840e09021e4c3c90f4a05a43c543c982d6059c3c3402f805e00fa1b4c2e306d10246047809107960f4421840e58792039225bc2dd0949035e06b8518896b02c40598726895f12bc0b481650e1112be38281670e91129e34d8433086e0d3a24fc03b04ed0ba6174828a893b046409b449b8ac203f4294448d811e031203dc07b008d0a8e15182b8875310ac21183a8809b109421683d28037006c02642d58b820b52245c3f30821121e1fa82010305065e0ff819688f7005c00a81cc88ef0fd42444473840217dc0c1436986d20e3a237c64b0af5027629e809d0bb1119e20081be878f0f1c0cf841088b310dc10484a68893003c2464447835616320c2c2eb030903ae22d845d01d5106621b844f06fa118220ac58906be209a1cfc381073d0f3e1e7824900390fee01c81fc833308540f640d781ae0fec0cc4407870207e206bc0d703310a263d883c50f3106a60d4816081ab)))) (q (q (ReplayFast.packedGroup 6 0x2e605c81b8844300ec13a834b093d087621080e8842b101417e421185d211ec1d0420985121ed20f9c1f307dd07f628c87d68323078c0c841ef8132149a0f6c21705f60b7c1de4093885610b404941af851a0352082c00f094501461aa83908087138c0818062808319142c2401d802211442268043090a0074020884100a206bc43b4043889a1144021805f107e041207dc3a308760fb441e8061035a0a0c30440ab8702139c07d851d060602aa0aec02102b9079627d8406835706ac148829f0db1075623f828280bb017410e40af87fe12d40ea80af0d85075625a86bc836f0cf42b741ab8efe0a6436b41a9881a10520d2c3e10a59068640082f68323064411f419f873a131a0ccc41b10760ae209dc13b074a18020c8c8f30479054626b8250825b158c1cf40b58966130c05a410d883e105a072c0170c0502d60e880b503dd000e00180e5009f013c04b40ef86fa043203cc37d00f10316226831481831354419408990ae0312042c2eb018101ce07780890199013e042800300e606441fa804f03460bea039c073025a001c29d8898810b000c2c0808503220fd40e0815108b20f4446c801d041a224c3f041518882141c1dc856e810b0644039c43f010a10240f1824309921ffc03981508323000c003857b025b04b42a5412f881e0902061c47b04a90286097854e813f0df4061810c803f10ac0508406800f064404b801f040e10fc003401f8332027c00f419983220dfc04b844f03ad001e1c0804d000d02f616f80bc832b05e429b4191800618d444c418d88be061a0c5c2df0a61012e297804b0aa105fe11b850e82fb067c1e54123889a048c0b04173843209ca0b5c42d0611020e04182f08157033407640878a16021c05582ce82cf0b5414c800882af1f9409e832881fb03f429e411382261b2a0aac061044503f607e85c2820b113c082413186ba1be2089c745015a1cb2069c131052e0a5408940d185aa002414980d10dfe0554069873082ab1cdc149873882671ffc23a411d823a0f0c1e287c0823b1e6c1e087a0822b226c431824082270a5c147410f892613fc2c4410d85fe01e412482ca80f30bfc1cb8352808f011c014855300f1028605180a109a503960948878812f000c21f81e50ebd01c614986e480db113422c4069849606da02bc01506e5014e0d98166807b159c15e80ab05c500e601c8276804b10c4126831f03a9007e001889880330b7416f83068007007c0f680030356066421f859703da0bbc00f800303320fd40b1828d087e077c00c83c70ada09941878269009a00342108483007e0094019c40d06520d7c16b40258212126c012401983da0bb400f8053007a00cc0d98069032a07b4001826903320fd4079801f05660cdc00c403383da0bbc21f81df00a6120c00f8057000606640b1828d0ada09a40998109093600fc012c7770e261b543ba8779004a00ca01ec1ed05da06640e18199040207b41778053003e04a4176800307ea0f8c05e81570a7200f413282690a020c0c18281fd012a0cdc1ed4069841e0c32029c1ed000600f4026c269012d00f600f856c8067063401e402d88a20eda00fc1990422000c21f801f005a08241c08033089e23640f1801d0932087a019c3f5106100b600f81ed05de000c0cc83f504da00b410281c105f600cc007805309e100b60f682ed0332070c00f81990422087c00183f503da09b4107843f03be18d417783bf02c60a343d5806d09061c94034802d08be05cc3d384c103160cdc0268139021a04544018798809b09ac01b8228805b120c3d583f502c60f8c0b581a5005a0132036c01f0332084410f800307ea07b4107843f03be1eac31a82ef077e058c146806d08be157c260833700e2140c257817d0e4a043408e8069100a1e62038c00f04d612bc23c822880db1eac0b183e3030e0694038804d80da1e6200fc00308a20edc0cc81ed05da070c10082ef07ea0f8c0aa82fc8007066421f859703da0a040cc801f04ca005417682bd087e077c001804d068e07b40cc820905da0bbc1a1840d03da0bb40cc83f5017a08540bf404d8332007c0dd81ed04ca005417682bd087e077c0018147051a06441a3804d02de0a2c1a787bd0f861f143ce87a9048a044a026c28d012e1fc415687bd0f861f143ce810f0f21000e0d081bb086a0fd414683bf07460a8407b82a3055e0ab402687d90352103407283470f7a1f0c37187ad00061e720d4c3f50949007e0cc843f0b2e007c2b64191833206261fa8410803f07b41768199038607b417782ed03320a042ad801e806706a4019406d80da1b8200fc34707ea082421f81df05520b8410881630312083c10f82210f561b843db82ad0322007c3d7418985c20bb417783f502c60d1409c8017022a09dc2fe80630f5a1b8c3dc8189003d0d16104800f00660d5c03142a982c605fc0d285fd07ae0f34154834706910b8615482e107ad0a06140843f03ca0d1c1a7810909361df2140c5910331084e1008015001a195c0aa8062803316040f68199088614143ee843f03be087c1328015051606ec0a3800d04260d14234828907f20e141408019038614e431082ba86931f143d687b90dc6064400f434387ea070c185c1a308210b6620e804c8443083c27541ab854e15b20ccc1ed0356066411082a787e60e0418782690a0210ac2c784d28443) (q (ReplayFast.packedGroup 6 0x1643b3406380d6218405e405d8016015e1a6801480170fcc0748033016e002c0ee844b055a020a026c363039100ce019803d802a080a019c0330696006a019c243016e001407340318b1615bc17a809b062500be07180970afd00960718097058e15fa003c2c703bd0016002822b004a025c017800704b2162c2b782f506da15f2017c3370ae215fa012c005004a10e40f884b705de0272012c00704560964002858b0bda13042f381470ae9001e11583f3055620e415c84210ae60094002809507e60ae42108005000e00c425b8033005e009c17e8568806700841dd40318ad2001c00fc0a905f9001e11583f3055620e415c84210ae612dc0128005000e02542b482ef0329001e1f982b9084212dc083822b000e0b1c00f402587e60abc15c8421089a10d415582b908560fc2003c2c703be025c00283f3078e179c0128423084216ec142811d08d6001a012c2c7004a08541944025812e0014012805d004200c2012c3f3036a0c2a00fc0050241001e0e58030800b015c003804d061e10ac0318005089a10d4153810901560fc40f381c8800f018c00283f301e61884003837d05fe1064165835105fe0df415a83fb05a200f406e80a4800f018c00f80070afd007e1f98033059201f402b84b708ea018c2268435093a007c1da802500f1007e1f9849d04fe001402b81a1057210ac1d3801f09a618cc063845f03f607aa019c0570065015624b807500aa0aaa031c005058d016614c82910dd9015e0028097087215fa01ec09f00ad00160028269007a108402c83f3014101661f9803d08420cb40028269087209bc09a80c5020a0d440f180b0807b00141f980c504de016421a806306fa0e342ac881b007a055c1da80698092152a031c51f042e10d41f9800504de01a405980a90a3e018c05a80c5019202bc065809309a502d603e844d064e0c9411783e880c7006403140b3830a104420281be80d309a41f9846504520c7403482bf055e01e4118851e80f3078c0e4403d84ce01e42468560800b0fcc0628435000a0df417f82cd0ab2142c2f5803c815700dc05740058156100c1f980a902b602cc06280b501920a842268435018205e410882ef000a06fc03e82ab05720e9c229856901a214a2060c0b505a6174405540b587e6108415c40b38a2e109429040af889a046a055c5bb08420b5c054880106b502a60308219080a146a050c16d01e209ea038c7bb00e21efa04ec1790279026617882f70c090256146808d869a034a029c18100a605a43c440878872019e001857e80b70fd419d83e28063079c053810901fa00c2027c407059a0c04160403f9152061a01cc04f0212079c07e87790ef60b143894031813a1cd2017c44d070603e2015c36707f6184c1684015803600bc1a085690662030400a802b0a5215dc2be857b0132074417c8399090100ae00d802f068215a400a82b509ce098c015402f806200bc04a81d10aee12c417c84bb09b209840ec810b070a083414e8580806300c404c872a80630054294402f802a135c00d802b86fa13f417f82b5013e021a00ac015036e0e042f18197002a0d042b483310afa025400a83410ad2030401580d90af60e640e884b106de0bcc17c857901de15da015c19b062a028c00a83410ad20cc4060812d002e00bc17982f9066615dc015824f092a072a017c57b073202541b784b107ea11bc0e9402b8e8202cc3634015840e005400d8381018204040eb401b8ade0ddc14d40158c7600fc00a8459014602aa00ac03f002a006c015812504e21d8a015c011028a208c21082ef005e00dc0158031007100be0578065005e1c2c2b28763058a0b043b5403f802a006c01f805b011a09c405782ef005d016e31d801b028a03ac22c81370e9e208c212842100b615a40968021022e049a02dc1930142160a01fc01500361d8c01f85f30af100fe0548125007e02ba00ac1450026003400a81e900ce1d8c0b781248047076405a84bc8037112c2198227046a08ec0cc8163019e18ec3b08757031e008c3a783590d92016c00d870a80b705ec0704023831e18ec06780230e16019406d80e102ee1b2439e805b0ea9066609b846f0e9d04f60d18826822f04f408b83ca832f01f4434417d89e204da075c4f902f900e630782b300720234075832c8203115c0238100832709f41a081af0ec905460a8828282df0acc01fc2ef007d055617282bc80af015c10540fb813607ba07bc1ab046d03a610e82b88033018400c40bd889e00740e740b781c60fdc07480bd054203dc05b824701f503a606080e90b16108415b80ca817b038c0ee80bc828f0e7418840bd8376051c1fb80970afe112c29181f5084a108406582b9032e05540cc820f032605bc05e841082ab087c0aa820109be070a0ccc2090af9065e152819881c7091417d82df037608141fb81ed05de09940cb8213079e038c277421387ee06ec12281ed05de0bec16f833e832f0bec16f81bb09320fdc2dd81e3084e185419f80e3801a0b7c0e082050726084c071819683db0bec16f841308ea08fc1c9836b03da0892122c49907ee0a840f183cd016d090e0a283f3054202dc152824701f6172a11fc20503820b9a11ec6cf05221b4211bc7830f020a4c36d40ab840e0084055422985fe13820e1c1c30821088e14c873a81f3082c07c41b98026096a08ec11d06c1) (ReplayFast.packedGroup 6 0x81c00a834b008e01aa003c0670702081c0038489002a0d2c023800f0175001e0338015064a0c641c082070696115402984450046001c1fb83a308c2004c076802100f6021c04881cc800f019c22a8381040e0054192834b08ee00b400380ed022200ac0e382f70075008e033800b00ce00541a584490222014c2228455063200b404b802280a7019c00a834b0a460e041038455009701fc0168413085101261c4806680871e5c01f8794807b002c0334027816e009406c8103015a009c41584cc807702dc02140398f5e00fc3d840358dfa04c436940138876050430483a305b207f422a846500f5003e033800b00ce00e401e843b079a003c03082df0c0e0f5c2138084801f00d40078039070200f401d83ab09f6155c009403b80ce00e401e843b07a60f640d68143002e021c473817080731194033403580ce00f421d883300ce000c23281c7006a12ac0214035806a04441ef403580ce00f421d800310460f341928337001e05ac1ec813f0091003e033803d087609ac1e68389082600d401d8011001e050c0ee83d707da1024206881700950026004803905a901260ed84bd097e12cc1f58511021614fa021c025016100f6033803d00830104060857c8083002c2bd403d855a00f201fc2930ad100e614c8568806f0a442b44033853e15a2017c355058100ae1aa80cc804f0b2c2bb402586fa15da00fc44f0aed001e001838a800b09742b44003803e000c0038005004e0522002c003000e052c212800508ba13b2002c003000e0f1a001c00300c21014013821b08461084017832b071e0df4209804300ea0c3c2ab8005080a086c1958827033a02e409b804103be0da40954005804e1084017830f005a0df403a84230996101410d832b084a209c2af81b103ee06e40ac8369027600ac1b180388007001c17e8569008600141fa802500ea01241648411010201dc03e83f9090e01cc0a68129006e00cc06d800307c205fa019c12906e215a4003844d0872208c14e8493007e01540298365006500fe04d822c806f01d41fa82c900ee01cc0948487029a080401f841107f201f40408371004a15a4003844d08da019c27a8823021e014c01b805580aa067c2a04055834a05fa029c569019e014c13880d1011622ba029c32306420342024c1a900cd010e10b80550b26062c40d4005858e0012019c0c70fb6023c021400580420bf42b4800701b60014069800307c201041d84023839a0eb403d401f80ce10e40fa81dd0046019c21c801f00de00cc029838f05ae012420580c48093005421c81f5009215dc06482b1002a10e44198007021e07d416b805b0ad2113402c832300ad016e226832100af102c04f405380ce008c00f829d100210e44198098809704dc19c8068809308d428f401f80ce007c02b4043903201ea00fc01f0047019c21c8023071a0bbc0d1882702f20b1a011c0670872208c00380670872016c029804b071a002c0218827041a017429c855f013211d403b8137069a0bfc16580890092008c2a1405d903613da021c00700ce10e41a682ff00b613442388405071a002c1be82cb0112010c163405b88721134055815480a7019c21c8007089a016c02980a9050d016e033805b03820b1a02dc06705de012c02d8205058d014e0298067001615a404c827100fa0232029c0670872002c003806d05fe0df40448257059e01742b0404b80ce10e4050815702c20bfc0a9843905fa18b2003c3fd065e001c0b982fd042e10f423e844d05ba09e405283a90129001e1fe80650916062421e832f026e001c1c4804100960bf401381a70f0a030c0a780ca8097001c1c48041026e019423e82f7082601dc38c80c3009605740294065865e0d7c23e403782ea04e401b806481bb0fd427940038006179206dc0030bcd010600180408097000c02540d3800618da065c0030ab9030e001855081830f842b440b785fe15da05ac2cd0aed02ce0f2807a809b013422c40b1857615da056c3530aed01be21c84db00320eba032c18303e601ba026c04d08aa081c0e0818700ca066a026c19b08ae113c228835900ca0132009c01309d1016608980f700b20a7c056822280b302c402c835d0479016602c86f481631ba414886f0815f002c09b407388b60632019c073006502ae03980c2811701cc04540a980e6094a052c07303a902860398122813f01cc117409d80e6057a04dc073066902260398088812301cc048409780e6078204ac073088d024e0398374810f01cc08f408580e6163203fc073094101ee039843080e315a4038807985b6054203ac4cf00e701cc2538433086e17b2039c43303c5018e3c5807b0dbd00be0018063087200ba031c06308721792031c4390aea018c2c58439087a179c1cc825f062100be017800480c710e42f6405d885e123423d839680ab0154043865280ab015410b805d010a021c194405d842e07fc0c8405580aa148c11a8827080a12b202ac29d046a148a029c18100a60594390404d840e01cc1f34033889a030c161400b816e0014255800b0066206c1768569001600cc026823300a901361f9800b00ba00cc2b5801500c60c540e280b703ea108417880cb05721ffc13f804c80ab017400580150a12134405b83f3006615ac031831500aa090c06a8119037a001421a807f04720c8c190815b0a2a044c06481670a1a))) (q (q (ReplayFast.packedGroup 4 0x1dc1ef84b908e617c4034401f80ce00541a5803d08b6017c16f82c907ae0bec0d980af004611bc02180628013019c00c801506460d2c17880770226019c00a83230696002400285288033019c00a834b000a00042448019003e019c00a834b000a054401e84130126102c09b846f00420f5c0118750803f019c00a834b000a000403082db05be00841eb803d0126008c09b846f00861b7a00cc067002a0d2c00280010912007c3ff8019025d00860338149010a10ac303401f8006004a00ec74d006600dc36e401380ce00541a5841308ea020c2ca4001889a007c42b801d00a200bc0004007810e0452002c067002a0d2c1c08207008e001c0168005003a02ec07a8491006e03fa002c067000600141c08207002a0d2c209807f044a0f2a002c00300ce004c11a801506961114003800500420b6401380bd0165009e033842b08ce181a010c06709ba0052002c067002a0d2c06a802100a200140338381000e07e400a834b040e011c0168023009e02fc01a84e5007e1da2002c067004201440818013047600541a58381040e011c222800701460c6c06f80d9001600b4026817d000a008e0208066800b019c00580bb013a104c1e488670a9a00142724021800e009c05a401380ce0e0410381f5021a004c29180150696012a009c0670702) (ReplayFast.packedGroup 3 0x5439a401980721b8200bc22100cd0006000820e802b000424d40138696019a008c001043d003e00081088017112c033400981e2154c05a400583ba00060338001002a0cdc018400180ce000400a834b01e20c94002800f0266044a000c067002a0ac403380150696001400084210876111424c800708b60ae409b846f0e95001e01180708003019c00a834b0002001422f8079040a002c09b846f003a1d42000c067002a0d2c002813300ce005400c845b069600f4000849105b6123c00b801101ca020c03b80dd0bfe01a2000c067002a00641a58317000a00040038003007a009422d801f01060bc400980090482)) (q (ReplayFast.packedGroup 2 0x406a8018802b00f4001800704e200b400880010eb1003601e806b08b209c4006400f800e002401e806b001604dc0728459002e0036092875a80130ac4005400780160054009800f000e00a42a98045001200341ef80d70a51001e024800b002a004c00e83250646001a00ec00f03910056053800f01f6) (ReplayFast.packedGroup 1 0xa0124000800b0026006a000c009000e00f4007800d002a0004092846f0f190006001802d0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14760 : (runProg 6 (evenMask 217) (s14760,get4 s14760 0) p14760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h48 h64 h76 h79 h84 h90 h91 h102 h104 h107 h112 h116 h117 h120 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u67 := (R (R (R (R Z4162 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u69 := (R (R (R (R Z4164 u20 20) u48 48) u84 84) u112 112)
  have u12 := (R (R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84) u112 112)
  have u27 := (R (R (R (R (R Z5095 u20 20) u48 48) u84 84) u91 91) u112 112)
  have u38 := (R (R (R (R (R Z5141 u20 20) u48 48) u84 84) u102 102) u112 112)
  have u43 := (R (R (R (R (R Z5158 u20 20) u48 48) u84 84) u107 107) u112 112)
  have u53 := (R (R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112) u117 117)
  have u11 := (R u43 (R u27 (R u12 Z503 12) 27) 43)
  have u75 := (R (R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91) u107 107)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u54 := (R u62 (R u53 (R u38 Z2780 38) 53) 62)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s14760 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 Z1535 126),(R u120 Z2858 120),Z6004⟩,⟨(R u104 (R u71 Z369 71) 104),Z1794,Z3322,Z6464⟩,⟨(R Z782 u48 48),(R u121 Z2117 121),Z3840,(R Z6891 u28 28)⟩,⟨Z1125,(R u126 Z2393 126),(R (R (R (R Z5177 u20 20) u48 48) u84 84) u112 112),(R Z7466 u116 116)⟩⟩,⟨⟨(R u1 Z40 1),(R Z1603 u79 79),(R u121 Z2955 121),Z6092⟩,⟨Z473,Z1838,Z3501,Z6580⟩,⟨(R u65 Z853 65),Z2173,Z3880,(R Z6982 u28 28)⟩,⟨(R u71 Z1163 71),(R u57 (R u53 Z2525 53) 57),(R (R Z5292 u48 48) u112 112),(R Z7596 u28 28)⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R Z1656 u128 128),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),Z6236⟩,⟨Z635,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3589,Z6733⟩,⟨(R (R Z940 u3 3) u20 20),(R u43 (R u12 Z2251 12) 43),Z5042,(R (R Z7195 u11 11) u75 75)⟩,⟨(R u120 Z1223 120),Z2619,Z5631,(R Z7753 u28 28)⟩⟩,⟨⟨(R u71 Z332 71),Z1736,(R (R u126 Z3210 126) u128 128),Z6348⟩,⟨Z692,(R u71 Z2016 71),Z3739,(R Z6839 u28 28)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z2316 u61 61),(R (R (R (R Z5120 u20 20) u48 48) u84 84) u112 112),(R (R Z7261 u11 11) u75 75)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z2669,(R (R Z5822 u48 48) u112 112),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u126 Z1546 126),(R Z2877 u117 117),(R Z6024 u116 116)⟩,⟨(R u65 Z418 65),(R (R Z1816 u67 67) u107 107),Z3351,(R Z6488 u116 116)⟩,⟨(R (R (R Z807 u76 76) u79 79) u112 112),(R Z2131 u107 107),Z3860,(R (R Z6906 u11 11) u75 75)⟩,⟨Z1129,Z2415,(R (R Z5186 u20 20) u84 84),(R Z7512 u28 28)⟩⟩,⟨⟨(R u65 Z62 65),Z1614,(R u121 Z2960 121),Z6108⟩,⟨(R (R Z490 u76 76) u90 90),(R u104 Z1851 104),Z3531,Z6632⟩,⟨Z864,Z2183,(R (R (R (R Z4914 u20 20) u48 48) u84 84) u112 112),(R (R (R Z7043 u11 11) u28 28) u75 75)⟩,⟨(R u71 Z1171 71),(R u121 Z2547 121),Z5520,(R Z7648 u28 28)⟩⟩,⟨⟨Z247,(R u65 Z1692 65),(R (R Z3119 u116 116) u128 128),Z6252⟩,⟨(R (R Z649 u69 69) u79 79),(R (R u38 Z1949 38) u54 54),Z3620,(R (R Z6760 u11 11) u75 75)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u12 Z2262 12),(R (R Z5065 u20 20) u84 84),(R (R Z7204 u11 11) u75 75)⟩,⟨(R u121 Z1279 121),Z2652,(R (R Z5680 u48 48) u112 112),Z7799⟩⟩,⟨⟨(R u7 Z337 7),Z1752,(R (R (R Z3234 u59 59) u61 61) u64 64),Z6368⟩,⟨Z701,(R u71 Z2022 71),Z3775,Z6857⟩,⟨Z1082,Z2336,(R (R (R (R Z5131 u20 20) u48 48) u84 84) u112 112),(R (R (R Z7276 u11 11) u75 75) u116 116)⟩,⟨Z1447,(R u53 Z2735 53),(R (R Z5852 u48 48) u112 112),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1557,(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6044⟩,⟨(R u65 Z431 65),Z1821,Z3384,Z6512⟩,⟨(R u1 Z817 1),(R Z2157 u58 58),Z3868,Z6925⟩,⟨(R u7 Z1139 7),(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R Z5228 u48 48) u112 112),(R Z7527 u28 28)⟩⟩,⟨⟨(R u65 Z66 65),Z1635,(R u121 Z2964 121),(R (R Z6188 u11 11) u75 75)⟩,⟨(R u12 Z561 12),(R u104 Z1862 104),Z3563,Z6672⟩,⟨Z897,Z2188,Z4971,Z7060⟩,⟨Z1177,(R (R Z2582 u54 54) u58 58),Z5561,(R Z7734 u28 28)⟩⟩,⟨⟨(R Z294 u69 69),(R u65 Z1700 65),(R u126 (R u121 Z3157 121) 126),Z6284⟩,⟨Z653,(R u7 Z1993 7),Z3649,Z6772⟩,⟨(R Z1044 u5 5),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R Z5071 u20 20) u84 84),(R (R (R Z7213 u11 11) u75 75) u116 116)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z2659,(R (R Z5692 u48 48) u112 112),(R Z7815 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1759 u102 102),Z3257,Z6408⟩,⟨(R u7 Z707 7),(R (R u104 (R Z2078 u102 102) 104) u112 112),Z3801,Z6863⟩,⟨Z1105,Z2348,(R (R Z5151 u20 20) u84 84),Z7300⟩,⟨Z1484,(R (R (R u53 Z2744 53) u54 54) u61 61),Z5972,Z1484⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z1588,(R u121 Z2950 121),Z6060⟩,⟨(R u26 (R u12 Z452 12) 26),Z1828,Z3443,(R Z6548 u28 28)⟩,⟨(R u65 Z845 65),Z2164,Z3876,(R Z6949 u28 28)⟩,⟨(R u7 Z1148 7),(R u57 Z2509 57),(R (R Z5270 u48 48) u112 112),(R Z7588 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),Z1643,(R u121 Z3045 121),(R (R Z6212 u11 11) u75 75)⟩,⟨(R Z620 u5 5),(R u53 Z1885 53),Z3570,Z6715⟩,⟨(R (R Z914 u84 84) u90 90),(R u43 Z2244 43),Z5035,Z7075⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z2608 u116 116),(R (R Z5570 u48 48) u112 112),(R Z7744 u28 28)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z1712,(R u126 Z3199 126),Z6308⟩,⟨Z679,(R u104 (R u71 Z2007 71) 104),Z3716,Z6786⟩,⟨Z1060,Z2304,(R (R Z5107 u20 20) u84 84),(R (R (R Z7248 u11 11) u28 28) u75 75)⟩,⟨(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59),(R Z2663 u116 116),(R (R Z5772 u48 48) u112 112),(R (R (R u27 (R (R Z1364 u11 11) u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1764 u102 102),(R Z3261 u128 128),(R Z6444 u116 116)⟩,⟨(R u7 Z725 7),(R u57 (R u43 Z2095 43) 57),Z3830,(R Z6872 u116 116)⟩,⟨Z1114,(R u62 Z2367 62),(R (R Z5171 u20 20) u84 84),(R Z7445 u28 28)⟩,⟨Z1497,Z2825,Z5988,Z1497⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u126 Z1536 126),(R u120 Z2859 120),Z6008⟩,⟨(R u104 (R u71 Z370 71) 104),(R (R Z1813 u67 67) u107 107),Z3323,Z6468⟩,⟨Z798,(R u121 Z2119 121),Z3854,Z6894⟩,⟨Z1126,(R (R Z2396 u102 102) u112 112),(R (R Z5178 u20 20) u84 84),(R Z7472 u116 116)⟩⟩,⟨⟨(R u1 Z41 1),(R (R Z1604 u79 79) u91 91),(R u121 Z2956 121),(R Z6096 u116 116)⟩,⟨Z484,(R u104 Z1845 104),Z3505,Z6592⟩,⟨(R u65 Z854 65),Z2175,Z3881,(R Z6990 u116 116)⟩,⟨(R u71 Z1165 71),(R u121 Z2535 121),(R (R Z5296 u48 48) u112 112),(R Z7633 u28 28)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R Z1658 u128 128),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6240⟩,⟨Z644,(R (R Z1923 u69 69) u117 117),Z3591,(R (R Z6749 u11 11) u75 75)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u43 (R u12 Z2252 12) 43),(R (R Z5059 u20 20) u84 84),(R (R Z7198 u11 11) u75 75)⟩,⟨(R u120 Z1224 120),Z2620,(R (R Z5636 u48 48) u112 112),(R Z7755 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1740,Z3231,Z6352⟩,⟨Z693,(R u71 Z2018 71),Z3754,(R Z6844 u28 28)⟩,⟨Z1076,(R Z2320 u61 61),(R (R Z5121 u20 20) u84 84),(R (R Z7268 u11 11) u75 75)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2674,Z5831,(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z1547 u90 90),(R u120 (R u104 Z2907 104) 120),Z6028⟩,⟨(R u65 Z421 65),(R (R Z1817 u67 67) u107 107),Z3353,Z6492⟩,⟨(R (R (R Z809 u76 76) u79 79) u112 112),Z2147,Z3861,(R (R Z6913 u11 11) u75 75)⟩,⟨(R u7 Z1132 7),(R Z2425 u48 48),(R (R Z5192 u20 20) u84 84),(R Z7520 u116 116)⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2961 121),Z6112⟩,⟨(R (R Z492 u76 76) u90 90),Z1853,Z3545,Z6644⟩,⟨(R u26 Z869 26),Z2185,(R (R Z4915 u20 20) u84 84),(R (R Z7049 u11 11) u75 75)⟩,⟨(R u71 Z1172 71),(R u121 Z2548 121),(R (R Z5525 u48 48) u112 112),(R Z7688 u28 28)⟩⟩,⟨⟨(R u38 Z267 38),(R u65 Z1694 65),(R (R Z3123 u116 116) u128 128),Z6260⟩,⟨(R Z650 u69 69),Z1977,Z3632,(R (R (R Z6762 u11 11) u75 75) u116 116)⟩,⟨(R (R Z969 u67 67) u91 91),Z2282,(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112),(R (R (R Z7205 u11 11) u28 28) u75 75)⟩,⟨(R u121 Z1280 121),Z2655,Z5682,(R Z7801 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z1753,Z3254,Z6380⟩,⟨Z702,(R u71 Z2023 71),Z3776,Z6859⟩,⟨Z1088,Z2342,(R (R Z5132 u20 20) u84 84),(R (R Z7279 u11 11) u75 75)⟩,⟨Z1461,(R u53 Z2738 53),Z5956,Z1461⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1560 27),(R u57 Z2945 57),Z6048⟩,⟨(R Z436 u75 75),Z1822,Z3385,Z6524⟩,⟨(R u1 Z823 1),(R Z2159 u58 58),Z3873,(R Z6936 u28 28)⟩,⟨(R u7 Z1143 7),(R (R Z2451 u79 79) u112 112),Z5234,(R Z7530 u28 28)⟩⟩,⟨⟨(R u65 Z67 65),Z1637,(R u126 (R u121 Z2992 121) 126),(R (R Z6192 u11 11) u75 75)⟩,⟨(R u12 Z564 12),(R Z1868 u116 116),Z3564,(R Z6704 u116 116)⟩,⟨Z909,(R u43 Z2191 43),Z4983,Z7061⟩,⟨Z1182,(R (R Z2585 u54 54) u58 58),Z5565,(R Z7737 u28 28)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R u65 Z1701 65),(R (R u62 (R (R (R (R Z3194 u30 30) u54 54) u58 58) u61 61) 62) u64 64),(R Z6288 u116 116)⟩,⟨Z654,(R u7 Z1995 7),Z3677,(R Z6777 u116 116)⟩,⟨Z1050,(R (R Z2294 u76 76) u112 112),(R (R Z5072 u20 20) u84 84),(R (R Z7227 u11 11) u75 75)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R Z2660 u116 116),(R (R Z5761 u48 48) u112 112),(R Z7828 u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z1760 u102 102),(R Z3258 u128 128),Z6416⟩,⟨(R u7 Z713 7),Z2083,Z3805,Z6865⟩,⟨Z1107,(R u62 Z2354 62),(R (R Z5152 u20 20) u84 84),(R Z7375 u116 116)⟩,⟨Z1487,(R u126 (R u120 Z2809 120) 126),Z5976,Z1487⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1594,(R u121 Z2951 121),Z6068⟩,⟨(R u26 (R u12 Z456 12) 26),Z1832,Z3446,(R Z6554 u28 28)⟩,⟨(R u65 Z847 65),Z2166,Z3877,(R Z6957 u116 116)⟩,⟨(R u7 Z1149 7),(R u57 (R u53 Z2512 53) 57),(R (R Z5285 u48 48) u112 112),(R Z7590 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1649,(R u121 Z3046 121),(R (R Z6220 u11 11) u75 75)⟩,⟨(R Z623 u5 5),(R (R Z1919 u69 69) u102 102),Z3572,Z6716⟩,⟨(R Z915 u90 90),(R u43 Z2245 43),(R (R Z5036 u48 48) u112 112),Z7145⟩,⟨(R u120 Z1212 120),Z2611,(R (R Z5571 u48 48) u112 112),(R (R Z7746 u28 28) u116 116)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u38 Z1723 38),(R u126 Z3207 126),Z6316⟩,⟨Z680,(R u104 (R u71 Z2010 71) 104),Z3718,(R Z6791 u116 116)⟩,⟨(R (R Z1072 u69 69) u117 117),Z2306,(R (R Z5109 u20 20) u84 84),(R (R (R Z7249 u11 11) u28 28) u75 75)⟩,⟨(R (R (R u27 (R (R Z1365 u11 11) u25 25) 27) u28 28) u59 59),(R Z2664 u116 116),(R (R Z5817 u48 48) u112 112),(R (R (R u27 (R (R Z1365 u11 11) u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u71 Z366 71),Z1765,Z3317,Z6448⟩,⟨Z758,(R u57 Z2100 57),Z3833,(R Z6879 u116 116)⟩,⟨Z1121,(R u62 (R u38 Z2368 38) 62),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112),(R Z7447 u28 28)⟩,⟨Z1498,(R u53 Z2836 53),(R Z5992 u28 28),Z1498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u126 Z1541 126),(R u120 Z2860 120),Z6016⟩,⟨Z387,(R Z1814 u67 67),Z3326,Z6472⟩,⟨(R (R Z805 u76 76) u79 79),(R u121 Z2126 121),Z3858,(R (R Z6903 u11 11) u75 75)⟩,⟨Z1127,Z2401,(R (R Z5181 u20 20) u84 84),(R Z7502 u28 28)⟩⟩,⟨⟨(R u1 Z42 1),(R (R Z1605 u79 79) u91 91),(R u121 Z2957 121),Z6100⟩,⟨(R (R Z487 u76 76) u90 90),Z1846,Z3519,(R Z6596 u116 116)⟩,⟨(R u65 Z856 65),Z2177,(R (R Z4904 u20 20) u84 84),(R Z6992 u28 28)⟩,⟨(R u71 Z1167 71),(R u121 Z2541 121),(R (R Z5297 u48 48) u112 112),(R Z7641 u116 116)⟩⟩,⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R u1 Z1672 1),Z3107,Z6244⟩,⟨(R (R Z646 u69 69) u79 79),(R u38 Z1931 38),Z3615,(R (R (R Z6754 u11 11) u28 28) u75 75)⟩,⟨(R (R Z966 u67 67) u84 84),Z2256,(R (R Z5060 u20 20) u84 84),(R (R (R Z7200 u11 11) u75 75) u116 116)⟩,⟨(R u120 Z1228 120),Z2623,(R (R Z5665 u48 48) u112 112),(R Z7765 u28 28)⟩⟩,⟨⟨Z334,Z1741,(R (R (R Z3232 u59 59) u61 61) u64 64),Z6356⟩,⟨Z699,(R u71 Z2019 71),Z3756,(R (R Z6846 u28 28) u116 116)⟩,⟨Z1077,Z2325,(R (R Z5126 u20 20) u84 84),(R (R Z7274 u11 11) u75 75)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z2680,(R (R Z5841 u48 48) u112 112),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1553,(R u120 (R u104 Z2914 104) 120),Z6032⟩,⟨(R u65 Z422 65),Z1818,Z3373,Z6500⟩,⟨Z811,Z2149,Z3864,(R Z6922 u28 28)⟩,⟨(R u7 Z1135 7),Z2441,Z5222,(R Z7523 u28 28)⟩⟩,⟨⟨(R u65 Z64 65),(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2962 121),(R (R Z6172 u11 11) u75 75)⟩,⟨(R u12 Z557 12),(R u104 Z1855 104),Z3546,Z6652⟩,⟨(R u26 Z881 26),Z2186,(R (R Z4916 u20 20) u84 84),(R (R (R Z7051 u11 11) u75 75) u116 116)⟩,⟨(R u71 Z1174 71),(R Z2556 u117 117),(R (R Z5544 u48 48) u112 112),(R Z7693 u28 28)⟩⟩,⟨⟨(R Z268 u5 5),(R u65 Z1695 65),(R u126 (R u121 Z3151 121) 126),Z6268⟩,⟨(R (R Z651 u69 69) u79 79),(R u7 Z1990 7),Z3642,Z6764⟩,⟨Z1023,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R Z5067 u20 20) u84 84),(R (R Z7207 u11 11) u75 75)⟩,⟨(R (R Z1282 u90 90) u91 91),Z2657,(R (R Z5688 u48 48) u112 112),(R Z7806 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z1754,Z3255,Z6400⟩,⟨Z703,(R u120 (R u104 Z2062 104) 120),Z3778,Z6860⟩,⟨(R (R Z1098 u30 30) u54 54),Z2344,(R (R Z5137 u20 20) u84 84),(R Z7297 u28 28)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R u53 Z2740 53) u54 54) u61 61),(R (R Z5964 u11 11) u75 75),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u27 Z1566 27),(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),Z6052⟩,⟨Z440,Z1826,Z3386,Z6532⟩,⟨(R u65 Z840 65),(R Z2161 u58 58),Z3874,Z6938⟩,⟨(R u7 Z1145 7),(R (R (R Z2452 u79 79) u107 107) u112 112),Z5248,(R Z7544 u116 116)⟩⟩,⟨⟨(R u65 Z68 65),Z1638,(R u126 (R u121 Z2996 121) 126),(R (R Z6200 u11 11) u75 75)⟩,⟨Z599,Z1871,Z3566,Z6708⟩,⟨(R (R Z911 u84 84) u90 90),(R (R u43 (R Z2212 u11 11) 43) u59 59),(R (R Z5014 u48 48) u112 112),(R Z7072 u28 28)⟩,⟨(R Z1203 u20 20),Z2596,(R (R Z5566 u48 48) u112 112),(R (R Z7739 u28 28) u116 116)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R u65 Z1703 65),(R u126 Z3197 126),Z6292⟩,⟨Z657,(R u7 Z1996 7),Z3710,(R Z6783 u28 28)⟩,⟨Z1051,Z2295,(R (R Z5102 u20 20) u84 84),(R (R Z7234 u11 11) u75 75)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z2661 u116 116),(R (R Z5768 u48 48) u112 112),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u71 Z363 71),(R Z1761 u102 102),(R Z3259 u128 128),Z6428⟩,⟨(R u7 Z719 7),(R u57 (R u43 Z2086 43) 57),Z3806,Z6866⟩,⟨Z1108,(R u62 (R u38 Z2356 38) 62),(R (R Z5155 u20 20) u84 84),(R Z7413 u28 28)⟩,⟨Z1495,(R u126 (R u120 Z2813 120) 126),Z5980,Z1495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1600 u79 79) u91 91),(R u121 Z2953 121),Z6076⟩,⟨(R u26 Z459 26),Z1833,Z3469,Z6572⟩,⟨(R u65 Z849 65),Z2167,Z3878,(R Z6972 u28 28)⟩,⟨(R u71 Z1158 71),(R u57 (R u53 Z2518 53) 57),Z5287,(R Z7593 u28 28)⟩⟩,⟨⟨(R (R Z164 u3 3) u20 20),(R Z1654 u128 128),(R u121 Z3055 121),(R (R Z6224 u11 11) u75 75)⟩,⟨(R Z625 u5 5),(R (R (R Z1920 u69 69) u102 102) u117 117),Z3574,(R (R Z6731 u11 11) u75 75)⟩,⟨(R (R Z916 u84 84) u90 90),(R u43 (R u12 Z2246 12) 43),(R (R Z5040 u48 48) u112 112),(R (R Z7184 u11 11) u75 75)⟩,⟨(R u120 Z1217 120),(R Z2612 u116 116),(R (R Z5610 u48 48) u112 112),(R Z7750 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),(R u38 Z1724 38),(R u126 Z3208 126),Z6328⟩,⟨Z684,(R u104 (R u71 Z2012 71) 104),Z3722,Z6799⟩,⟨(R (R Z1073 u69 69) u117 117),Z2310,(R (R Z5113 u20 20) u84 84),(R (R (R Z7253 u11 11) u28 28) u75 75)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2665,(R (R Z5818 u48 48) u112 112),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R u43 Z1773 43),Z3318,Z6452⟩,⟨(R u12 Z770 12),(R u57 Z2102 57),Z3835,(R Z6881 u116 116)⟩,⟨Z1123,(R u126 Z2380 126),(R (R (R (R Z5173 u20 20) u48 48) u84 84) u112 112),(R Z7449 u28 28)⟩,⟨Z1499,(R u120 Z2856 120),Z5996,Z1499⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z1542 126),Z2869,Z6020⟩,⟨(R u1 Z392 1),(R (R Z1815 u67 67) u107 107),Z3341,Z6484⟩,⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R u121 Z2128 121),Z3859,(R (R Z6905 u11 11) u75 75)⟩,⟨Z1128,(R u43 Z2413 43),(R (R Z5182 u20 20) u84 84),(R Z7510 u116 116)⟩⟩,⟨⟨(R u1 Z43 1),Z1606,(R u121 Z2958 121),(R (R Z6104 u11 11) u75 75)⟩,⟨(R (R Z489 u76 76) u90 90),(R u104 Z1849 104),Z3524,Z6600⟩,⟨Z859,Z2180,(R (R Z4911 u20 20) u84 84),(R (R Z7038 u11 11) u75 75)⟩,⟨(R u71 Z1169 71),(R u121 Z2542 121),Z5513,(R Z7643 u28 28)⟩⟩,⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R u65 Z1689 65),(R (R Z3118 u116 116) u128 128),Z6248⟩,⟨(R (R Z647 u69 69) u79 79),(R (R (R u38 Z1945 38) u40 40) u54 54),Z3619,(R (R Z6757 u11 11) u75 75)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u12 Z2258 12),(R (R Z5063 u20 20) u84 84),(R (R Z7203 u11 11) u75 75)⟩,⟨(R Z1229 u84 84),Z2632,Z5670,(R (R Z7768 u28 28) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z1746,(R (R (R Z3233 u59 59) u61 61) u64 64),Z6360⟩,⟨Z700,(R u71 Z2021 71),Z3763,Z6856⟩,⟨Z1079,Z2334,(R (R Z5128 u20 20) u84 84),(R (R Z7275 u11 11) u75 75)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R u53 Z2731 53),(R (R Z5845 u48 48) u112 112),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u27 Z1554 27),(R u120 (R u104 Z2920 104) 120),Z6040⟩,⟨(R u65 Z430 65),Z1820,Z3382,Z6508⟩,⟨(R u1 Z814 1),Z2154,Z3866,Z6924⟩,⟨(R u7 Z1137 7),(R (R (R Z2449 u79 79) u107 107) u112 112),Z5227,(R Z7525 u28 28)⟩⟩,⟨⟨(R u65 Z65 65),Z1633,(R u121 Z2963 121),(R (R Z6184 u11 11) u75 75)⟩,⟨(R u12 Z559 12),(R u104 Z1857 104),Z3547,Z6664⟩,⟨(R u26 Z882 26),Z2187,(R (R Z4919 u20 20) u84 84),(R Z7058 u28 28)⟩,⟨(R u71 Z1175 71),Z2560,(R (R Z5559 u48 48) u112 112),(R Z7733 u28 28)⟩⟩,⟨⟨Z287,(R u65 Z1698 65),(R u126 (R u121 Z3156 121) 126),Z6272⟩,⟨Z652,(R u7 Z1992 7),Z3645,Z6771⟩,⟨(R u53 Z1032 53),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R Z5068 u20 20) u84 84),(R (R Z7211 u11 11) u75 75)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z2658,(R (R Z5691 u48 48) u112 112),(R Z7813 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z1758,Z3256,Z6404⟩,⟨Z704,(R u120 (R u104 Z2075 104) 120),Z3780,(R Z6861 u116 116)⟩,⟨Z1103,Z2346,(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112),Z7299⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R u53 Z2741 53) u54 54) u61 61),Z5968,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1583,(R u121 Z2949 121),Z6056⟩,⟨(R u26 Z450 26),Z1827,Z3388,(R Z6536 u28 28)⟩,⟨(R u65 Z843 65),Z2163,Z3875,Z6939⟩,⟨(R u7 Z1146 7),(R (R Z2453 u79 79) u107 107),(R (R Z5251 u48 48) u112 112),(R Z7550 u116 116)⟩⟩,⟨⟨(R u65 Z69 65),Z1640,(R u126 (R u121 Z2997 121) 126),(R (R Z6208 u11 11) u75 75)⟩,⟨Z609,(R u53 (R u38 Z1879 38) 53),Z3568,Z6713⟩,⟨(R (R Z912 u84 84) u90 90),Z2242,(R (R Z5029 u48 48) u112 112),Z7074⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z2607 u116 116),(R (R Z5567 u48 48) u112 112),(R Z7740 u28 28)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R u65 Z1704 65),(R u126 Z3198 126),Z6304⟩,⟨Z663,(R u7 Z1997 7),Z3713,Z6785⟩,⟨Z1054,Z2297,(R (R Z5103 u20 20) u84 84),(R (R Z7244 u11 11) u75 75)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),(R Z2662 u116 116),(R (R Z5769 u48 48) u112 112),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z1763 u102 102),(R Z3260 u128 128),Z6440⟩,⟨(R u7 Z720 7),(R u57 Z2089 57),Z3823,(R Z6867 u116 116)⟩,⟨Z1112,(R u62 (R u38 Z2365 38) 62),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112),(R Z7434 u28 28)⟩,⟨Z1496,(R u126 Z2816 126),Z5984,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1602 u79 79) u91 91),(R u121 Z2954 121),Z6080⟩,⟨(R u26 Z460 26),Z1834,Z3498,Z6576⟩,⟨(R u65 Z851 65),Z2171,Z3879,(R Z6980 u116 116)⟩,⟨(R u71 Z1161 71),(R u57 (R u53 Z2524 53) 57),Z5290,(R (R Z7595 u28 28) u116 116)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z1655 u128 128),Z3071,(R (R Z6232 u11 11) u75 75)⟩,⟨Z632,(R (R (R Z1921 u69 69) u102 102) u117 117),Z3578,Z6732⟩,⟨Z917,(R u43 Z2250 43),(R (R Z5041 u48 48) u112 112),(R (R (R Z7192 u11 11) u28 28) u75 75)⟩,⟨Z1222,Z2613,(R (R Z5625 u48 48) u112 112),(R (R Z7752 u28 28) u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R u38 Z1729 38),(R u126 Z3209 126),Z6340⟩,⟨Z689,(R u104 (R u71 Z2013 71) 104),Z3733,(R Z6804 u116 116)⟩,⟨(R (R Z1074 u69 69) u117 117),Z2313,(R (R Z5114 u20 20) u84 84),(R (R (R (R Z7255 u11 11) u28 28) u75 75) u116 116)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2668,(R (R Z5821 u48 48) u112 112),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1788 u3 3),Z3319,Z6460⟩,⟨(R u12 Z775 12),(R u121 Z2115 121),Z3837,(R (R Z6884 u11 11) u75 75)⟩,⟨Z1124,(R u126 Z2384 126),(R (R (R (R Z5176 u20 20) u48 48) u84 84) u112 112),Z7461⟩,⟨(R u126 Z1530 126),(R u120 Z2857 120),Z6000,(R u126 Z1530 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14760 ok14760)
