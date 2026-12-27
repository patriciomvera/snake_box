import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31762 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954863182198259723) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 9150539918246993887276) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564270277) (lf 1103464381204840456) (lf 14564270277) (lf 14564270277)) (node (lf 1693419988264583256) (lf 90169080578056) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 774704907479523460) (lf 15301927012) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8707655931444491223180) (lf 14630469684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406084) (lf 134702523645972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3490077) (lf 107761535320076) (lf 3490077) (lf 3490077))) (node (node (lf 10256777044238822162438) (lf 981870487788011548) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 105015642841239) (lf 123157785346106) (lf 105015642841239) (lf 105015642841239)) (node (lf 1008928926708908190) (lf 1103489671851704356) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375445) (lf 118757993938976) (lf 3375445) (lf 3375445))) (node (node (lf 121506572181645) (lf 1008922871206674472) (lf 121506572181645) (lf 121506572181645)) (node (lf 869299194305118368) (lf 8265123246295321624660) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693613) (lf 16845881406) (lf 7315693613) (lf 7315693613)) (node (lf 3506557) (lf 909835988728627270) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1335443) (lf 12483354682) (lf 1335443) (lf 1335443)) (node (lf 819750800901554310) (lf 8486529189186280128556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 182526178574348) (lf 1103490769484300296) (lf 182526178574348) (lf 182526178574348)) (node (lf 2056413) (lf 7305703361494888349704) (lf 2056413) (lf 2056413))) (node (node (lf 1433735) (lf 10469310492) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 7379562420672666271798) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882133) (lf 1130496975025029142) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 7969741118750436147220) (lf 3309867) (lf 3309867))) (node (node (lf 14564139159) (lf 819749693805658152) (lf 14564139159) (lf 14564139159)) (node (lf 1531963) (lf 1035933474257289280) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 1103490771497566246) (lf 1859683) (lf 1859683)) (node (lf 3539291) (lf 12349374500) (lf 3539291) (lf 3539291))) (node (node (lf 12819095703) (lf 1117015860944044072) (lf 12819095703) (lf 12819095703)) (node (lf 15235375299) (lf 136353669906516) (lf 15235375299) (lf 15235375299)) (node (lf 1007735) (lf 1130522267282505802) (lf 1007735) (lf 1007735)) (node (lf 10469212171) (lf 118760007204926) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 13221568645) (lf 13422878792) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 1008908577555300404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1130491476795719692) (lf 16040714443) (lf 16040714443)) (node (lf 3416479) (lf 7453376393276635529224) (lf 3416479) (lf 3416479))) (node (node (lf 10805715081) (lf 819740899860201500) (lf 10805715081) (lf 10805715081)) (node (lf 12953460911) (lf 1026920777310191670) (lf 12953460911) (lf 12953460911)) (node (lf 16711885013) (lf 1103512760656707606) (lf 16711885013) (lf 16711885013)) (node (lf 3522869) (lf 118757188632596) (lf 3522869) (lf 3522869))) (node (node (lf 972878685320413320) (lf 125351036878888) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1564735) (lf 136352327729216) (lf 1564735) (lf 1564735)) (node (lf 13134604253569890156580) (lf 1103500667370799146) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457383) (lf 891813892429758502) (lf 3457383) (lf 3457383))) (node (node (lf 12953329821) (lf 1008900880973856812) (lf 12953329821) (lf 12953329821)) (node (lf 954873085387358340) (lf 16643981398) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2056439) (lf 6493884492663606050824) (lf 2056439) (lf 2056439)) (node (lf 819749699241558060) (lf 118760544075846) (lf 819749699241558060) (lf 819749699241558060)))) (node (node (node (lf 1122313) (lf 126450683002891) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 13422362676) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 1103503963892465676) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 6125057699778824273932) (lf 3244303) (lf 3244303))) (node (node (lf 46732801122323) (lf 8265042150715703230492) (lf 46732801122323) (lf 46732801122323)) (node (lf 1387172460461703188) (lf 7379562422871689527354) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305051) (lf 1130514567882424352) (lf 15101305051) (lf 15101305051)) (node (lf 3440961) (lf 8191210135125922136086) (lf 3440961) (lf 3440961))) (node (node (lf 1286173) (lf 1008908577555300392) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 1008916274808094792) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143297191) (lf 138001461477438) (lf 131407143297191) (lf 131407143297191)) (node (lf 3506547) (lf 108863060230186) (lf 3506547) (lf 3506547))) (node (node (lf 12013854883) (lf 8412553061706957799468) (lf 12013854883) (lf 12013854883)) (node (lf 8486430125394151096454) (lf 126458870415456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040053) (lf 8191029983444245594120) (lf 2040053) (lf 2040053)) (lf 109955995041803)))) (node (node (node (node (lf 155659) (lf 1008906381149601846) (lf 155659) (lf 155659)) (node (lf 125355869642884) (lf 1026915279752052780) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 1103472077786349576) (lf 1663051) (lf 1663051)) (node (lf 136905708437688) (lf 7231871349203642138632) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 94568470126724) (lf 136347495776267) (lf 94568470126724) (lf 94568470126724)) (node (lf 1433647) (lf 1117015860944044084) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 1103490770289606676) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244321) (lf 111060070252556) (lf 3244321) (lf 3244321))) (node (node (lf 12282159251) (lf 8486511165991677591580) (lf 12282159251) (lf 12282159251)) (node (lf 135801968320663) (lf 12483117114) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018337) (lf 1130514568150859812) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490133) (lf 7305658340891777351716) (lf 3490133) (lf 3490133))) (node (node (lf 4228128799) (lf 1117009263874179112) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8412724220483030745172) (lf 1597507) (lf 1597507)) (node (lf 15906676909) (lf 1103500669115629636) (lf 15906676909) (lf 15906676909)) (node (lf 9060401163) (lf 13557497930) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1089541) (lf 1035933476472012864) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 1035922479409578028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302214727) (lf 1103500665089097736) (lf 5302214727) (lf 5302214727)) (node (lf 2007229) (lf 882806691161735176) (lf 2007229) (lf 2007229))) (node (node (lf 1695919) (lf 8412490002516081475612) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 900819986804178998) (lf 12819226795) (lf 12819226795)) (node (lf 53332287332425) (lf 1103486372377247766) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457325) (lf 96766955749396) (lf 3457325) (lf 3457325))) (node (node (lf 12416360585) (lf 1026915279751708712) (lf 12416360585) (lf 12416360585)) (node (lf 12819341499) (lf 981890278997311552) (lf 12819341499) (lf 12819341499)) (node (lf 6913024067) (lf 1130525563401519142) (lf 6913024067) (lf 6913024067)) (node (lf 3440993) (lf 108862657576996) (lf 3440993) (lf 3440993))) (node (node (lf 53330676293663) (lf 15301640232) (lf 53330676293663) (lf 53330676293663)) (node (lf 5704851525) (lf 1117012562409111638) (lf 5704851525) (lf 5704851525)) (node (lf 1007715) (lf 16845979722) (lf 1007715) (lf 1007715)) (node (lf 105557411561483) (lf 7969885260326791331908) (lf 105557411561483) (lf 105557411561483)))) (node (node (node (lf 11074183301) (lf 1008922873824018516) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654370) (lf 1026926274868150324) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 15101190345) (lf 1130494775330652172) (lf 15101190345) (lf 15101190345)) (node (lf 3383707) (lf 7969903241739952013320) (lf 3383707) (lf 3383707))) (node (node (lf 1319057) (lf 100066027552796) (lf 1319057) (lf 1319057)) (node (lf 12953460881) (lf 981884781439172662) (lf 12953460881) (lf 12953460881)) (node (lf 1117015867454554312) (lf 1103473178908606496) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522871) (lf 6125057705276382412822) (lf 3522871) (lf 3522871))) (node (node (lf 12550643859) (lf 864791188308672552) (lf 12550643859) (lf 12550643859)) (node (lf 11732412989545260630046) (lf 8486457146985404858440) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1099008066820260036) (lf 16845717546) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3441003) (lf 104464745218086) (lf 3441003) (lf 3441003))) (node (node (lf 12953329809) (lf 1116987273641361452) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276696404100) (lf 1026940568922259546) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2056419) (lf 76974940848136) (lf 2056419) (lf 2056419)) (node (lf 954857684640038923) (lf 8191327257303536304202) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 9740205152082650513412) (lf 1106006) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11068532859376786243596) (lf 1026937269984591924) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1744981) (lf 1130534357749841932) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 90169349013516) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046450943836164) (lf 109961632350236) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 34638307581975) (lf 900822187169611834) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304989) (lf 1130525562998865952) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 108861718052886) (lf 3547567) (lf 3547567))) (node (node (lf 156132597465100) (lf 12482723880) (lf 156132597465100) (lf 156132597465100)) (node (lf 175926223028272) (lf 9150611991234194735176) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108012517094375590) (lf 134704671424600) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424633) (lf 972878686393663536) (lf 3424633) (lf 3424633))) (node (node (lf 8338730055520019054755) (lf 864785693569187884) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 1035953265735155812) (lf 1646665) (lf 1646665)) (node (lf 8121147495) (lf 6272613635771236352008) (lf 8121147495) (lf 8121147495)) (lf 119852807651339)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12214255627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628003282983) (lf 8265123224305089069100) (lf 56628003282983) (lf 56628003282983)) (node (lf 119860593516738) (lf 1103475376321282056) (lf 119860593516738) (lf 119860593516738)) (node (lf 1007723) (lf 91268592222216) (lf 1007723) (lf 1007723))) (node (node (lf 385035) (lf 16643981323) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 15301640244) (lf 7449485359) (lf 7449485359)) (node (lf 52232641470487) (lf 16442884116) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227943) (lf 7305586274501646270484) (lf 3227943) (lf 3227943))) (node (node (lf 10134659209) (lf 9150611967044938924060) (lf 10134659209) (lf 10134659209)) (node (lf 9076626847213796245654) (lf 9150485886046581620800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 193520556769312) (lf 11006861348) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490135) (lf 828755800930730020) (lf 3490135) (lf 3490135))) (node (node (lf 6375858207) (lf 7114244136) (lf 6375858207) (lf 6375858207)) (node (lf 13356277955) (lf 1026937270387376212) (lf 13356277955) (lf 13356277955)) (node (lf 1648378493358686254) (lf 1130514570432561222) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 954848891969896476) (lf 15973417070) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 4630585349) (lf 954873081225707592) (lf 4630585349) (lf 4630585349)) (node (lf 26940786647049) (lf 136350985551916) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731143) (lf 16442785800) (lf 7449731143) (lf 7449731143)) (node (lf 1126034063100707004) (lf 7231979435594699227144) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 3288473613) (lf 85767678754844) (lf 3288473613) (lf 3288473613)) (node (lf 16040583343) (lf 954863182332723254) (lf 16040583343) (lf 16040583343)) (node (lf 103972048137830297584173128) (lf 1130512368188047382) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3211569) (lf 7305766418486741418004) (lf 3211569) (lf 3211569))) (node (node (lf 14563942537) (lf 11543085096) (lf 14563942537) (lf 14563942537)) (node (lf 9224227824150620029098) (lf 1008911876761583680) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15369789603) (lf 1130534359494672422) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 118758262374436) (lf 3375461) (lf 3375461))) (node (node (lf 10625756950164884652048) (lf 868392) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111478853827) (lf 1117015860944044118) (lf 117111478853827) (lf 117111478853827)) (node (lf 811059) (lf 14496522328) (lf 811059) (lf 811059)) (node (lf 123154362794024) (lf 8191327254005001420868) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 73735) (lf 116555346771979) (lf 73735) (lf 73735)) (node (lf 102266259726498) (lf 12885426228) (lf 102266259726498) (lf 102266259726498)) (node (lf 1646737) (lf 101164466003980) (lf 1646737) (lf 1646737)) (node (lf 3293449) (lf 8781623031379431981064) (lf 3293449) (lf 3293449))) (node (node (lf 3422740499) (lf 102265050841116) (lf 3422740499) (lf 3422740499)) (node (lf 3959857203) (lf 1008906379203444790) (lf 3959857203) (lf 3959857203)) (node (lf 1558312547387064394) (lf 1130500274231050272) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3473723) (lf 91269531746326) (lf 3473723) (lf 3473723))) (node (node (lf 14698143891) (lf 1008906378532012072) (lf 14698143891) (lf 14698143891)) (node (lf 106115691372719) (lf 1008916274136924232) (lf 106115691372719) (lf 106115691372719)) (node (lf 1099008066820014244) (lf 1130512369932877872) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3162479) (lf 111061815083046) (lf 3162479) (lf 3162479))) (node (node (lf 2617548835) (lf 8264961094718503436332) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 14630600794) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859763) (lf 7010429355525432049672) (lf 1859763) (lf 1859763)) (node (lf 1026915279751708683) (lf 130856380121176) (lf 1026915279751708683) (lf 1026915279751708683)))) (node (node (node (lf 106507) (lf 14630838362) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 119852807929908) (lf 103915728511141) (lf 103915728511141)) (node (lf 12544308436063486623764) (lf 1130491477332590612) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227927) (lf 8191120057635816423436) (lf 3227927) (lf 3227927))) (node (node (lf 10537312389) (lf 9150539909450900865052) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 116560715481146) (lf 105015777091763) (lf 105015777091763)) (node (lf 53332690034775) (lf 1103473179177041956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293511) (lf 90170691190816) (lf 3293511) (lf 3293511))) (node (node (lf 14832378013) (lf 12885426216) (lf 14832378013) (lf 14832378013)) (node (lf 106115691421881) (lf 13422641224) (lf 106115691421881) (lf 106115691421881)) (node (lf 109412288176133265261609034) (lf 1103489673596534846) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3539321) (lf 7969903263730184568880) (lf 3539321) (lf 3539321))) (node (node (lf 29139809902597) (lf 900814489246040108) (lf 29139809902597) (lf 29139809902597)) (node (lf 48933166948361) (lf 136354743648356) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798647) (lf 7305631303900850290696) (lf 7986798647) (lf 7986798647)) (lf 7113965579)))) (node (node (node (node (lf 1597573) (lf 981886979388424203) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 8486511174787770613804) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860593516738) (lf 138001058430984) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056379) (lf 93467615510536) (lf 2056379) (lf 2056379))) (node (node (lf 1302673) (lf 1008892084880736284) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 16643981364) (lf 4228243495) (lf 4228243495)) (node (lf 103367511432038939215151126) (lf 1103472078725873686) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3457321) (lf 7010501419716539875348) (lf 3457321) (lf 3457321))) (node (node (lf 12416458903) (lf 1116978477548781596) (lf 12416458903) (lf 12416458903)) (node (lf 136902151184567) (lf 954868681233039424) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305049) (lf 1130500274633703462) (lf 15101305049) (lf 15101305049)) (node (lf 3391835) (lf 7305703376888051138596) (lf 3391835) (lf 3391835))) (node (node (lf 14966595743) (lf 119853881704488) (lf 14966595743) (lf 14966595743)) (node (lf 13624729795) (lf 9150621005030519259220) (lf 13624729795) (lf 13624729795)) (node (lf 1958125) (lf 16443293766) (lf 1958125) (lf 1958125)) (node (lf 85769020735499) (lf 7969885257028256448574) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 4630814725) (lf 1026930675263766600) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1008906378532012084) (lf 1400875) (lf 1400875)) (node (lf 1827023) (lf 1103464381473275916) (lf 1827023) (lf 1827023)) (node (lf 3252619) (lf 7305793433487435923464) (lf 3252619) (lf 3252619))) (node (node (lf 9731940489) (lf 85769020932124) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 954863183674900534) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930389) (lf 1103503964563554326) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391797) (lf 7969876226739257507860) (lf 3391797) (lf 3391797))) (node (node (lf 972865490509791368) (lf 116553870114856) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559213) (lf 9150611986836148224064) (lf 12953559213) (lf 12953559213)) (node (lf 59930162520101) (lf 1103489672254357546) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506533) (lf 7305703377987562766374) (lf 3506533) (lf 3506533))) (node (node (lf 12953329823) (lf 864785690750517292) (lf 12953329823) (lf 12953329823)) (node (lf 117111478853765) (lf 1117018059967332438) (lf 117111478853765) (lf 117111478853765)) (node (lf 2056437) (lf 1130534363252768862) (lf 2056437) (lf 2056437)) (node (lf 136347495235595) (lf 8191264204709729747014) (lf 136347495235595) (lf 136347495235595)))) (node (node (node (lf 1122439) (lf 123154362794070) (lf 1122439) (lf 1122439)) (node (lf 24741897609229) (lf 1008916274136809524) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 1103492968776024076) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 7231799293808627335180) (lf 3244301) (lf 3244301))) (node (node (lf 14161207443) (lf 9150449837458353291292) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 125356540198966) (lf 12282388627) (lf 12282388627)) (node (lf 14967070931) (lf 1130511269347491872) (lf 14967070931) (lf 14967070931)) (node (lf 3277119) (lf 999900282413105174) (lf 3277119) (lf 3277119))) (node (node (lf 119857371906194) (lf 12214255656) (lf 119857371906194) (lf 119857371906194)) (node (lf 7084410014100092207262) (lf 13422477384) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 13208400242012121219110) (lf 16443113520) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 828759099868315690) (lf 3482023) (lf 3482023))) (node (node (lf 11476967587) (lf 9150404810258172526636) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 9150612004428334268512) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 991349) (lf 8191020976244990836744) (lf 991349) (lf 991349)) (lf 11543830572))) (node (node (node (lf 3020136461) (lf 15033491552) (lf 3020136461) (lf 3020136461)) (node (lf 103915460010125) (lf 704564) (lf 103915460010125) (lf 103915460010125)) (node (lf 117112149942421) (lf 1103475377126588436) (lf 117112149942421) (lf 117112149942421)) (node (lf 3375389) (lf 96766418878476) (lf 3375389) (lf 3375389))) (node (node (lf 954848892909928580) (lf 1035913683047989276) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 12482953274) (lf 135802505339063) (lf 135802505339063)) (node (lf 123710025195727) (lf 1130500274499485732) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490121) (lf 104464342564896) (lf 3490121) (lf 3490121))) (node (node (lf 12684861581) (lf 1117002666804314152) (lf 12684861581) (lf 12684861581)) (node (lf 106115557171377) (lf 1026937269984608340) (lf 106115557171377) (lf 106115557171377)) (node (lf 7315742821) (lf 1103500668712976446) (lf 7315742821) (lf 7315742821)) (node (lf 3391869) (lf 999903583229689918) (lf 3391869) (lf 3391869))) (node (node (lf 55528894275589) (lf 109962706092076) (lf 55528894275589) (lf 55528894275589)) (node (lf 119310502125765) (lf 1103458883646619656) (lf 119310502125765) (lf 119310502125765)) (node (lf 16577781943) (lf 828752500516749320) (lf 16577781943) (lf 16577781943)) (lf 425995))))) (node (node (node (node (node (lf 155653) (lf 100064618528822) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 116559775957036) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490495625) (lf 1130485978969063432) (lf 13490495625) (lf 13490495625)) (node (lf 206716307144792) (lf 6494001586253917896712) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 85771571798148) (lf 15301640203) (lf 85771571798148) (lf 85771571798148)) (node (lf 8707709976289488486540) (lf 1026943867054456884) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 1103486372243030036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3522845) (lf 7969885229540465754124) (lf 3522845) (lf 3522845))) (node (node (lf 10256777044239291965446) (lf 9150566931048665137180) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 100617327796375) (lf 1026922976736215098) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269275294) (lf 882795695173042212) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391829) (lf 122056528871456) (lf 3391829) (lf 3391829))) (node (node (lf 8117414157133615890572) (lf 1026937269984591912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 869299194305052832) (lf 981901274113589332) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 892973) (lf 1130534361105285182) (lf 892973) (lf 892973)) (node (lf 3539325) (lf 972886383511928902) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1597587) (lf 12482723851) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 1026915280154820652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1495254454881517580) (lf 1130512367248523272) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 2056381) (lf 7453277314084833198088) (lf 2056381) (lf 2056381))) (node (node (lf 1695879) (lf 774704901304713244) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 7822284278442500816950) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 1130500273559961622) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326251) (lf 91269397528596) (lf 3326251) (lf 3326251))) (node (node (lf 10805747849) (lf 837764092583575592) (lf 10805747849) (lf 10805747849)) (node (lf 11585104751532957909034) (lf 105560230510656) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6913040483) (lf 1130512369261789222) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 104464611000356) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 15033172008) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 1008926169741606998) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974947) (lf 1103503968053215306) (lf 974947) (lf 974947)) (node (lf 94560953106443) (lf 122058542137406) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 10000375941) (lf 13422362635) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 102261695397940) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 1103472078054785036) (lf 14966972615) (lf 14966972615)) (node (lf 3449251) (lf 7969885227341442498568) (lf 3449251) (lf 3449251))) (node (node (lf 11879456905) (lf 8264961085922410414108) (lf 11879456905) (lf 11879456905)) (node (lf 106114751766673) (lf 100062672371766) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272265) (lf 1130534358420930582) (lf 15101272265) (lf 15101272265)) (node (lf 3359031) (lf 122055723565076) (lf 3359031) (lf 3359031))) (node (node (lf 10671595667) (lf 126450682724392) (lf 10671595667) (lf 10671595667)) (node (lf 35738356244535) (lf 954873077937373256) (lf 35738356244535) (lf 35738356244535)) (node (lf 107598678076771388835266596) (lf 1130522265135022122) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539303) (lf 972878685722574886) (lf 3539303) (lf 3539303))) (node (node (lf 15100813469) (lf 1026915279751774252) (lf 15100813469) (lf 15100813469)) (node (lf 1026930679425286276) (lf 8412724223781565628506) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 2023651) (lf 7231754255613330292744) (lf 2023651) (lf 2023651)) (node (lf 819749693805658123) (lf 122059079008326) (lf 819749693805658123) (lf 819749693805658123)))) (node (node (node (lf 40134926016521) (lf 7114244107) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068262641749675245580) (lf 116554004594740) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14295916691) (lf 1130525561656688652) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 828752500785184780) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 8486403079600620503068) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363716796102272647188) (lf 864793390150582330) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853205) (lf 1103500666699710496) (lf 14832853205) (lf 14832853205)) (node (lf 3473729) (lf 104463671476246) (lf 3473729) (lf 3473729))) (node (node (lf 18143888187405) (lf 1035930175722176552) (lf 18143888187405) (lf 18143888187405)) (node (lf 860289795624386718) (lf 9150593976835685220424) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1108016365720846534) (lf 107764488560708) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3252619) (lf 111062083518506) (lf 3252619) (lf 3252619))) (node (node (lf 15235080355) (lf 837764095804915756) (lf 15235080355) (lf 15235080355)) (node (lf 1035937878814244998) (lf 1117015860944126048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007269) (lf 82472499068936) (lf 2007269) (lf 2007269)) (lf 116553870114827)))) (node (node (node (node (lf 548875) (lf 1008906378532012043) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 94565114232876) (lf 1368103) (lf 1368103)) (node (lf 7181262915) (lf 1130493675550572552) (lf 7181262915) (lf 7181262915)) (node (lf 1121531563521802424) (lf 7305658325498614562824) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 139275) (lf 1106026) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 15033172020) (lf 3288719403) (lf 3288719403)) (node (lf 52232775721031) (lf 1130514567077117972) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277089) (lf 118756651761676) (lf 3277089) (lf 3277089))) (node (node (lf 12282224791) (lf 1008892085552283676) (lf 12282224791) (lf 12282224791)) (node (lf 7010591510958326464662) (lf 136351925076026) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 193520556818520) (lf 1103500666968145956) (lf 193520556818520) (lf 193520556818520)) (node (lf 3539285) (lf 7453232293481722200100) (lf 3539285) (lf 3539285))) (node (node (lf 6375612447) (lf 14227767336) (lf 6375612447) (lf 6375612447)) (node (lf 4765294659) (lf 1008922871877861460) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 1103503967650562116) (lf 1957999) (lf 1957999)) (node (lf 85770966990876) (lf 999917876880851032) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 872488965) (lf 105560230330375) (lf 872488965) (lf 872488965)) (node (lf 26940786663461) (lf 126455380754476) (lf 26940786663461) (lf 26940786663461)) (node (lf 6375989323) (lf 1130522262853320712) (lf 6375989323) (lf 6375989323)) (node (lf 1941725) (lf 891813890416492552) (lf 1941725) (lf 1941725))) (node (node (lf 927837191354318982) (lf 774704904928591900) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16040452267) (lf 8265042165009354391606) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769429) (lf 1130507970141470742) (lf 66526963769429) (lf 66526963769429)) (node (lf 3506477) (lf 882806691967041556) (lf 3506477) (lf 3506477))) (node (node (lf 14563844233) (lf 1035922479140667432) (lf 14563844233) (lf 14563844233)) (node (lf 12685107379) (lf 119859653066816) (lf 12685107379) (lf 12685107379)) (node (lf 6913024035) (lf 16443031590) (lf 6913024035) (lf 6913024035)) (node (lf 3490145) (lf 8191264186018032074788) (lf 3490145) (lf 3490145))) (node (node (lf 53330676293661) (lf 126450951569448) (lf 53330676293661) (lf 53330676293661)) (node (lf 6778593349) (lf 14630469718) (lf 6778593349) (lf 6778593349)) (node (lf 1007699) (lf 1103512764146368586) (lf 1007699) (lf 1007699)) (node (lf 109960223064104) (lf 8191246189211708604484) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 13221666949) (lf 1026937272333533268) (lf 13221666949) (lf 13221666949)) (node (lf 95669055742114) (lf 1035933474257109044) (lf 95669055742114) (lf 95669055742114)) (node (lf 1695945) (lf 1130496974353940492) (lf 1695945) (lf 1695945)) (node (lf 3178761) (lf 111059801817096) (lf 3178761) (lf 3178761))) (node (node (lf 1450129) (lf 837755298369716252) (lf 1450129) (lf 1450129)) (node (lf 864788446912544912) (lf 119858981978166) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 1130494776672829472) (lf 1794139) (lf 1794139)) (node (lf 3359035) (lf 90170020102166) (lf 3359035) (lf 3359035))) (node (node (lf 14698127507) (lf 900819985864507432) (lf 14698127507) (lf 14698127507)) (node (lf 106115691405495) (lf 954873079279550536) (lf 106115691405495) (lf 106115691405495)) (node (lf 1099008066820260004) (lf 1130534359763107882) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457387) (lf 7969885243834116915238) (lf 3457387) (lf 3457387))) (node (node (lf 15101075617) (lf 11543150636) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 125358956118106) (lf 1630279) (lf 1630279)) (node (lf 2056403) (lf 5534689829625983565832) (lf 2056403) (lf 2056403)) (node (lf 94567060389932) (lf 122059347443786) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 13490004101) (lf 704523) (lf 13490004101) (lf 13490004101)) (node (lf 97318390292645) (lf 116555346772020) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 1103464382010146836) (lf 46734814781461) (lf 46734814781461)) (node (lf 3227925) (lf 91268860657676) (lf 3227925) (lf 3227925))) (node (node (lf 10537312403) (lf 954848888681562140) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 109963645616186) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803997) (lf 16442982432) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 118757322850326) (lf 3162439) (lf 3162439))) (node (node (lf 1279039888305586188) (lf 954868679756480552) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028256) (lf 125357748158536) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720617126) (lf 134705074077790) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3449251) (lf 12349472816) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 126459138850916) (lf 48933166964805) (lf 48933166964805)) (node (lf 8121147479) (lf 6493974564656153624584) (lf 8121147479) (lf 8121147479)) (lf 123151745187851)))) (node (node (node (node (lf 1106053) (lf 900822184887795723) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 981879283881033772) (lf 56628540153895) (lf 56628540153895)) (node (lf 13826089154) (lf 1130496974085505032) (lf 13826089154) (lf 13826089154)) (node (lf 1007707) (lf 6494019600652427411464) (lf 1007707) (lf 1007707))) (node (node (lf 647179) (lf 774704900767809564) (lf 647179) (lf 647179)) (node (lf 3154468903) (lf 15435874356) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 16845537300) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260711) (lf 7969669061156398088212) (lf 3260711) (lf 3260711))) (node (node (lf 12416376981) (lf 125354795368476) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 109964048269376) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321437) (lf 16845668388) (lf 15101321437) (lf 15101321437)) (node (lf 3178841) (lf 7969759141945038684196) (lf 3178841) (lf 3178841))) (node (node (lf 1319071) (lf 136347495612456) (lf 1319071) (lf 1319071)) (node (lf 13624713411) (lf 9150611997831264501844) (lf 13624713411) (lf 13624713411)) (node (lf 16040911055) (lf 1103500669249847366) (lf 16040911055) (lf 16040911055)) (node (lf 85770967367708) (lf 7305793463174249873470) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1409392645) (lf 109960223178824) (lf 1409392645) (lf 1409392645)) (node (lf 1333091880732508196) (lf 900819985864507444) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7449862223) (lf 16845438984) (lf 7449862223) (lf 7449862223)) (node (lf 3187075) (lf 7305766411889671651336) (lf 3187075) (lf 3187075))) (node (node (lf 2214731785) (lf 1008892084880834588) (lf 2214731785) (lf 2214731785)) (node (lf 1450033) (lf 8265096208204882935862) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438565960) (lf 1130514567211335702) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3244337) (lf 104463537258516) (lf 3244337) (lf 3244337))) (node (node (lf 14564139169) (lf 100059182432296) (lf 14564139169) (lf 14564139169)) (node (lf 12953559227) (lf 9150593972437638709312) (lf 12953559227) (lf 12953559227)) (node (lf 15504007363) (lf 1130500274902138922) (lf 15504007363) (lf 15504007363)) (node (lf 3391845) (lf 122056797306916) (lf 3391845) (lf 3391845))) (node (node (lf 10625756967207516225552) (lf 16643981352) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907571876035) (lf 15033172054) (lf 125907571876035) (lf 125907571876035)) (node (lf 679987) (lf 1103512765085892696) (lf 679987) (lf 679987)) (node (lf 125353386082344) (lf 118760409858116) (lf 125353386082344) (lf 125353386082344)))) (node (node (node (lf 188423) (lf 1117009263874179083) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 954873077803057204) (lf 1417261) (lf 1417261)) (node (lf 1843345) (lf 1103486371706159116) (lf 1843345) (lf 1843345)) (node (lf 3326217) (lf 122054918258696) (lf 3326217) (lf 3326217))) (node (node (lf 10134659219) (lf 864776896133988380) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 9150593966940080570422) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350219) (lf 134702523744288) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506491) (lf 7231916392896497319958) (lf 3506491) (lf 3506491))) (node (node (lf 14698373279) (lf 1026920777309929512) (lf 14698373279) (lf 14698373279)) (node (lf 106115691372703) (lf 1026930672914841672) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892455) (lf 1130514568956166192) (lf 1892455) (lf 1892455)) (node (lf 3244399) (lf 118758396592166) (lf 3244399) (lf 3244399))) (node (node (lf 2885984291) (lf 8412535047308448284716) (lf 2885984291) (lf 2885984291)) (node (lf 56630687883331) (lf 136354072559706) (lf 56630687883331) (lf 56630687883331)) (node (lf 1728691) (lf 7231790284410349322248) (lf 1728691) (lf 1728691)) (node (lf 1035922481355735084) (lf 130856782774366) (lf 1035922481355735084) (lf 1035922481355735084)))) (node (node (node (lf 352267) (lf 14630469643) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 123151745466420) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308434414017740820) (lf 1103472078591655956) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277079) (lf 93467883945996) (lf 3277079) (lf 3277079))) (node (node (lf 14295474325) (lf 116558702215196) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 981886979388653626) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001999) (lf 1130494776941264932) (lf 53332690001999) (lf 53332690001999)) (node (lf 3342663) (lf 91270202834976) (lf 3342663) (lf 3342663))) (node (node (lf 10537312397) (lf 954873077803057192) (lf 10537312397) (lf 10537312397)) (node (lf 106115691389105) (lf 136352864600136) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288176133265261609002) (lf 1130511271360757822) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3187075) (lf 118759067680816) (lf 3187075) (lf 3187075))) (node (node (lf 55528894308389) (lf 8265042159511796252716) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477229061188665412) (lf 15435907174) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7986667575) (lf 7453205256490795139080) (lf 7986667575) (lf 7986667575)) (lf 136348502523956)))) (node (node (node (node (lf 1204359) (lf 1026922976333217803) (lf 1204359) (lf 1204359)) (node (lf 100617059360931) (lf 1008900881645305900) (lf 100617059360931) (lf 100617059360931)) (node (lf 7315480645) (lf 1130507969201946632) (lf 7315480645) (lf 7315480645)) (node (lf 1007725) (lf 828759097586614280) (lf 1007725) (lf 1007725))) (node (node (lf 1433745) (lf 1026906483658653724) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 8264979114614571089974) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 1130493676490096662) (lf 1777753) (lf 1777753)) (node (lf 3522857) (lf 90169885884436) (lf 3522857) (lf 3522857))) (node (node (lf 14563942551) (lf 10469851164) (lf 14563942551) (lf 14563942551)) (node (lf 16711622839) (lf 9150539929242110165056) (lf 16711622839) (lf 16711622839)) (node (lf 15101304993) (lf 134702523793446) (lf 15101304993) (lf 15101304993)) (node (lf 3440987) (lf 7969786163542802956324) (lf 3440987) (lf 3440987))) (node (node (lf 1302679) (lf 14630469672) (lf 1302679) (lf 1302679)) (node (lf 14161600707) (lf 126458065109076) (lf 14161600707) (lf 14161600707)) (node (lf 1958065) (lf 16845946950) (lf 1958065) (lf 1958065)) (node (lf 1116978478555529244) (lf 8191246185913173721150) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 9463472261) (lf 1035937874518523976) (lf 9463472261) (lf 9463472261)) (node (lf 58827026571307) (lf 1026920777309929524) (lf 58827026571307) (lf 58827026571307)) (node (lf 1958095) (lf 1130485979237498892) (lf 1958095) (lf 1958095)) (node (lf 3260675) (lf 7453367386077380771848) (lf 3260675) (lf 3260675))) (node (node (lf 10805715085) (lf 1116978477548339228) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681310224) (lf 9150539923744552026166) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101272277) (lf 1130525562327777302) (lf 15101272277) (lf 15101272277)) (node (lf 3424565) (lf 107762072190996) (lf 3424565) (lf 3424565))) (node (node (lf 972878685320429716) (lf 5771788328) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12953559197) (lf 125357211287616) (lf 12953559197) (lf 12953559197)) (node (lf 55531981545509) (lf 1130511270018580522) (lf 55531981545509) (lf 55531981545509)) (node (lf 3539301) (lf 7453277330577507614758) (lf 3539301) (lf 3539301))) (node (node (lf 15100813471) (lf 900814488306352172) (lf 15100813471) (lf 15100813471)) (node (lf 125907571875973) (lf 15301640278) (lf 125907571875973) (lf 125907571875973)) (node (lf 2007267) (lf 16443621486) (lf 2007267) (lf 2007267)) (node (lf 1105960) (lf 111063962566726) (lf 1105960) (lf 1105960)))) (node (node (node (lf 1237127) (lf 123151745466379) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 1026930672914726964) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 82472767504396) (lf 3293453) (lf 3293453))) (node (node (lf 1728659) (lf 105563585773596) (lf 1728659) (lf 1728659)) (node (lf 12550824099) (lf 126456051843126) (lf 12550824099) (lf 12550824099)) (node (lf 14967070923) (lf 1103490771094913056) (lf 14967070923) (lf 14967070923)) (node (lf 3350935) (lf 12349259798) (lf 3350935) (lf 3350935))) (node (node (lf 119859250970780) (lf 954865381221548072) (lf 119859250970780) (lf 119859250970780)) (node (lf 864796144299327662) (lf 9150566955237920948296) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 13208400238163494748198) (lf 16845766704) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359091) (lf 7969786166841337839658) (lf 3359091) (lf 3359091))) (node (node (lf 12013838499) (lf 100067101294636) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768226848774) (lf 125359358771296) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958565) (lf 81372987424776) (lf 958565) (lf 958565)) (lf 11543085067))) (node (node (node (lf 80999653353768227677749252) (lf 15033171979) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739076749) (lf 1008926169741606964) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510599237829) (lf 1130496974890811412) (lf 121510599237829) (lf 121510599237829)) (node (lf 3391773) (lf 12349177868) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 85769021210652) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 119859250413626) (lf 101717107859607) (lf 101717107859607)) (node (lf 123710025195679) (lf 134702523777060) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391821) (lf 7453367399271520305184) (lf 3391821) (lf 3391821))) (node (node (lf 14832345229) (lf 13422362664) (lf 14832345229) (lf 14832345229)) (node (lf 106115557105825) (lf 116555346788436) (lf 106115557105825) (lf 106115557105825)) (node (lf 893035) (lf 1130522266477199422) (lf 893035) (lf 893035)) (node (lf 3416479) (lf 12752191550) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565667) (lf 954857684774584364) (lf 125905692565667) (lf 125905692565667)) (node (lf 110514274869385) (lf 1130480481410842632) (lf 110514274869385) (lf 110514274869385)) (node (lf 2039929) (lf 7453223270889304653832) (lf 2039929) (lf 2039929)) (lf 864791188308672523))))) (node (node (node (node (node (lf 286725) (lf 981884780365135883) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 981879282807259180) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270217) (lf 1103469878763061256) (lf 14564270217) (lf 14564270217)) (node (lf 136905775325369) (lf 828753600028393480) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 94567664820356) (lf 15436144742) (lf 94567664820356) (lf 94567664820356)) (node (lf 8707709974640019669132) (lf 1035951066443415604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 1130507970007253012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178785) (lf 108861046964236) (lf 3178785) (lf 3178785))) (node (node (lf 84023517546408279781031942) (lf 119857237147676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 125356808634426) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610177917086) (lf 1103490771363348516) (lf 122610177917086) (lf 122610177917086)) (node (lf 3424597) (lf 130852622024736) (lf 3424597) (lf 3424597))) (node (node (lf 1302559) (lf 1035944469373550632) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 9150566961834990714964) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1941733) (lf 1103490773510832196) (lf 1941733) (lf 1941733)) (node (lf 3383707) (lf 999907981276201030) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 954868679756480523) (lf 1597603) (lf 1597603)) (node (lf 1035927981061849222) (lf 9150611975841031946284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 182526178525196) (lf 1103492968507588616) (lf 182526178525196) (lf 182526178525196)) (node (lf 2007277) (lf 7969786148149640167432) (lf 2007277) (lf 2007277))) (node (node (lf 1433759) (lf 7822194192156302082076) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 8486367065097252634678) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 134702523662358) (lf 66526963769431) (lf 66526963769431)) (node (lf 3391789) (lf 7305703368091958116372) (lf 3391789) (lf 3391789))) (node (node (lf 12416458901) (lf 864785690750451752) (lf 12416458901) (lf 12416458901)) (node (lf 1414197357364863026) (lf 1116998268757917760) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 7181475939) (lf 1130514568285077542) (lf 7181475939) (lf 7181475939)) (node (lf 3342687) (lf 107763145932836) (lf 3342687) (lf 3342687))) (node (node (lf 14966841503) (lf 125351439925288) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 1026940568519524438) (lf 1613893) (lf 1613893)) (node (lf 974931) (lf 1130525565817438282) (lf 974931) (lf 974931)) (node (lf 9060122664) (lf 130854635290686) (lf 9060122664) (lf 9060122664)))) (node (node (node (lf 11074117765) (lf 116557292945492) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 12482723892) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 1130493675819008012) (lf 16040714439) (lf 16040714439)) (node (lf 3514795) (lf 8191246156226359771144) (lf 3514795) (lf 3514795))) (node (node (lf 1187977) (lf 8412535038512355262492) (lf 1187977) (lf 1187977)) (node (lf 12953460909) (lf 1116992771199778870) (lf 12953460909) (lf 12953460909)) (node (lf 16711950553) (lf 1103472079396962336) (lf 16711950553) (lf 16711950553)) (node (lf 3408183) (lf 7305631311597431685142) (lf 3408183) (lf 3408183))) (node (node (lf 12550660253) (lf 136347495333928) (lf 12550660253) (lf 12550660253)) (node (lf 35738356211759) (lf 8265096218100487585864) (lf 35738356211759) (lf 35738356211759)) (node (lf 13134604257418382180388) (lf 1130525563669954602) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3359083) (lf 999900283486847014) (lf 3359083) (lf 3359083))) (node (node (lf 106113677893777) (lf 1035922479140732972) (lf 106113677893777) (lf 106113677893777)) (node (lf 8412670170696942895236) (lf 1008926170412744794) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023635) (lf 7305541231908302716936) (lf 2023635) (lf 2023635)) (node (lf 864785690750451723) (lf 8781650087062056714310) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 9740061023700435124228) (lf 136348502523990) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532859376786292772) (lf 981901273039798324) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698569923) (lf 16442818572) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 7453223273088327909388) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122309) (lf 900805694495195164) (lf 46732801122309) (lf 46732801122309)) (node (lf 1387172460461588500) (lf 105565599039546) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832853149) (lf 1130522264463933472) (lf 14832853149) (lf 14832853149)) (node (lf 3506497) (lf 107762206408726) (lf 3506497) (lf 3506497))) (node (node (lf 156132798865428) (lf 102261695397928) (lf 156132798865428) (lf 156132798865428)) (node (lf 1581121) (lf 123158724870216) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 134703463465030) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375481) (lf 882806693846089776) (lf 3375481) (lf 3375481))) (node (node (lf 12013887651) (lf 102266124582956) (lf 12013887651) (lf 12013887651)) (node (lf 1035941177416278150) (lf 15033253984) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007253) (lf 6051252706886319079432) (lf 2007253) (lf 2007253)) (lf 9060401204)))) (node (node (node (node (lf 286739) (lf 1035927978913873974) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 1116987273641639980) (lf 30239321546787) (lf 30239321546787)) (node (lf 7181393995) (lf 1103473177297993736) (lf 7181393995) (lf 7181393995)) (node (lf 136905573990584) (lf 7453232278088559411208) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 253969) (lf 868363) (lf 253969) (lf 253969)) (node (lf 3288719399) (lf 125351439925300) (lf 3288719399) (lf 3288719399)) (node (lf 52232775720983) (lf 1103500665894404116) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162407) (lf 122055186694156) (lf 3162407) (lf 3162407))) (node (node (lf 819742003734659206) (lf 123155772080156) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925158) (lf 8265042170506912530496) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585320401457315872) (lf 1103503965503078436) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359063) (lf 7969741127546529169444) (lf 3359063) (lf 3359063))) (node (node (lf 4228112407) (lf 123151745466408) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 9150593983432754987092) (lf 5033730115) (lf 5033730115)) (node (lf 61030076833871) (lf 16443277380) (lf 61030076833871) (lf 61030076833871)) (node (lf 819740903148535836) (lf 14497022040) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 1409359877) (lf 12886007872) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 1116987273641803820) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731147) (lf 1103503963624030216) (lf 7449731147) (lf 7449731147)) (node (lf 1941693) (lf 999900281473581064) (lf 1941693) (lf 1941693))) (node (node (lf 1140957193) (lf 9150359765465805717532) (lf 1140957193) (lf 1140957193)) (node (lf 12819226791) (lf 8486403093894271664182) (lf 12819226791) (lf 12819226791)) (node (lf 66526426865737) (lf 1103489670912180246) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522861) (lf 999900282278887444) (lf 3522861) (lf 3522861))) (node (node (lf 14564139157) (lf 94565113888808) (lf 14564139157) (lf 14564139157)) (node (lf 12685107371) (lf 8412724209487914467392) (lf 12685107371) (lf 12685107371)) (node (lf 15504023779) (lf 11141079078) (lf 15504023779) (lf 15504023779)) (node (lf 3514795) (lf 111061680865316) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293649) (lf 15435874344) (lf 53330676293649) (lf 53330676293649)) (node (lf 55531042054213) (lf 1026943867054456918) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007667) (lf 1130534361910591562) (lf 1007667) (lf 1007667)) (node (lf 116557292929064) (lf 108864805060676) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 13221798021) (lf 1026937269984591883) (lf 13221798021) (lf 13221798021)) (node (lf 102266259734699) (lf 105560230330420) (lf 102266259734699) (lf 102266259734699)) (node (lf 1843407) (lf 1130500272888872972) (lf 1843407) (lf 1843407)) (node (lf 3227913) (lf 8191327221019652587528) (lf 3227913) (lf 3227913))) (node (node (lf 1204243) (lf 837755299711893532) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 8412724203990356328502) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002698) (lf 1103475377931894816) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3391803) (lf 7305658333195195957270) (lf 3391803) (lf 3391803))) (node (node (lf 14698373277) (lf 954863182198259752) (lf 14698373277) (lf 14698373277)) (node (lf 106115691405487) (lf 9150539933640156676168) (lf 106115691405487) (lf 106115691405487)) (node (lf 1099004218327990436) (lf 138001058758704) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506539) (lf 108862791794726) (lf 3506539) (lf 3506539))) (node (node (lf 8265006124671624773776) (lf 7379517379178834346028) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47834058006599) (lf 126458467762266) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056371) (lf 5903624711100845686792) (lf 2056371) (lf 2056371)) (node (lf 94563771711499) (lf 130855440597066) (lf 94563771711499) (lf 94563771711499)))) (node (node (node (lf 13490069641) (lf 1026940568519524363) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292621) (lf 1117009263874179124) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 1130485979774369812) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162391) (lf 828755799320117260) (lf 3162391) (lf 3162391))) (node (node (lf 14295408787) (lf 8412670146501176623132) (lf 14295408787) (lf 14295408787)) (node (lf 11437512784544503578646) (lf 954865382698156090) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1008927827197329564) (lf 16845635616) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3227975) (lf 8781623039076013375510) (lf 3227975) (lf 3227975))) (node (node (lf 10805813397) (lf 105558888153128) (lf 10805813397) (lf 10805813397)) (node (lf 1441187619047604256) (lf 126457259802696) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076870067985174806694) (lf 2007224) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473785) (lf 104465416306736) (lf 3473785) (lf 3473785))) (node (node (lf 29140078370853) (lf 105564659515436) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 1117018059967381604) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121147447) (lf 7010483398720960593928) (lf 8121147447) (lf 8121147447)) (lf 125351036878859)))) (node (node (node (node (lf 1204357) (lf 954865381221548043) (lf 1204357) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 119858310889516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14631420107) (lf 1130500272620437512) (lf 14631420107) (lf 14631420107)) (node (lf 1007675) (lf 7305676339897124077576) (lf 1007675) (lf 1007675))) (node (node (lf 81605370723245044590002182) (lf 85765396955164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243499) (lf 136347495776308) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 1103469879702585366) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 82473304375316) (lf 3309863) (lf 3309863))) (node (node (lf 14563860629) (lf 1035913683316555804) (lf 14563860629) (lf 14563860629)) (node (lf 9076653868811560468630) (lf 954868679890862144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321433) (lf 1103512761596231716) (lf 15101321433) (lf 15101321433)) (node (lf 3342681) (lf 93469494558756) (lf 3342681) (lf 3342681))) (node (node (lf 10805829783) (lf 704552) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 125358553464916) (lf 14161584323) (lf 14161584323)) (node (lf 16040911023) (lf 1130522267014070342) (lf 16040911023) (lf 16040911023)) (node (lf 1008892084880637963) (lf 8191237178713918963774) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 2483200005) (lf 1008916276754251848) (lf 2483200005) (lf 2483200005)) (node (lf 1333088032240467976) (lf 100061329932340) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1695947) (lf 1103512759717183496) (lf 1695947) (lf 1695947)) (node (lf 3195139) (lf 8191210127429340741640) (lf 3195139) (lf 3195139))) (node (node (lf 3288473609) (lf 1026906483658752028) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605737) (lf 8412670160794827784246) (lf 35737416605737) (lf 35737416605737)) (node (lf 12691900403601495457864) (lf 1103500666028621846) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3309873) (lf 7305793440084505690132) (lf 3309873) (lf 3309873))) (node (node (lf 14564139145) (lf 102258474123304) (lf 14564139145) (lf 14564139145)) (node (lf 12685107373) (lf 123158187999296) (lf 12685107373) (lf 12685107373)) (node (lf 15504007331) (lf 134702523826218) (lf 15504007331) (lf 15504007331)) (node (lf 3424613) (lf 130852890460196) (lf 3424613) (lf 3424613))) (node (node (lf 10805829789) (lf 819749693805723692) (lf 10805829789) (lf 10805829789)) (node (lf 125908377182403) (lf 1035953265466703958) (lf 125908377182403) (lf 125908377182403)) (node (lf 111830139851395718072385586) (lf 16443490398) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 125351036780555) (lf 122058944790596) (lf 125351036780555) (lf 125351036780555)))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 109956934729780) (lf 26941055131685) (lf 26941055131685)) (node (lf 123159128375440) (lf 1130507969470382092) (lf 123159128375440) (lf 123159128375440)) (node (lf 3178765) (lf 130851011411976) (lf 3178765) (lf 3178765))) (node (node (lf 1220755) (lf 8486367050803601473564) (lf 1220755) (lf 1220755)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 14967087323) (lf 1130507970812559392) (lf 14967087323) (lf 14967087323)) (node (lf 3522875) (lf 891813891356016662) (lf 3522875) (lf 3522875))) (node (node (lf 14698373267) (lf 1035927976698888232) (lf 14698373267) (lf 14698373267)) (node (lf 105015911309487) (lf 109958277021768) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808136231) (lf 1130522265537675312) (lf 61029808136231) (lf 61029808136231)) (node (lf 3285391) (lf 122056931524646) (lf 3285391) (lf 3285391))) (node (node (lf 2886000675) (lf 8486322023603420708908) (lf 2886000675) (lf 2886000675)) (node (lf 56630687948871) (lf 8486529217773582450784) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224480056518695862450) (lf 7305577260705321746440) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 94565113888779))) (node (node (node (lf 614411) (lf 1035951068658057312) (lf 614411) (lf 614411)) (node (lf 130304007577765) (lf 125351037157428) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308436063486509076) (lf 1103473178103300116) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3293463) (lf 828759097855049740) (lf 3293463) (lf 3293463))) (node (node (lf 14295408773) (lf 1008892084881113116) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091751) (lf 102261695627322) (lf 105015777091751) (lf 105015777091751)) (node (lf 105784551419033653416149022) (lf 1103475378200330276) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408201) (lf 96767761055776) (lf 3408201) (lf 3408201))) (node (node (lf 12684861589) (lf 1008916274136809512) (lf 12684861589) (lf 12684861589)) (node (lf 106115691389089) (lf 981901273039814740) (lf 106115691389089) (lf 106115691389089)) (node (lf 109412288167125515646877738) (lf 1130512370872401982) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3219847) (lf 122057602613296) (lf 3219847) (lf 3219847))) (node (node (lf 29140078338053) (lf 900814490588217388) (lf 29140078338053) (lf 29140078338053)) (node (lf 1477229061188648968) (lf 136354877866086) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16712130791) (lf 87970057289736) (lf 16712130791) (lf 16712130791)) (lf 136347495333899)))) (node (node (node (node (lf 1335431) (lf 102261695397899) (lf 1335431) (lf 1335431)) (node (lf 127005875298467) (lf 9150593961442522431532) (lf 127005875298467) (lf 127005875298467)) (node (lf 5033730061) (lf 1103489669972656136) (lf 5033730061) (lf 5033730061)) (node (lf 208915397509228) (lf 7010555456314998652936) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1695889) (lf 85769020833820) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 9150422830154240180278) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 1103473178237517846) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 7010510426915794632724) (lf 3195179) (lf 3195179))) (node (node (lf 12416376969) (lf 136349911810076) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 116561118134336) (lf 16711688377) (lf 16711688377)) (node (lf 15101272225) (lf 138001058676774) (lf 15101272225) (lf 15101272225)) (node (lf 3473755) (lf 96768029491236) (lf 3473755) (lf 3473755))) (node (node (lf 1564831) (lf 1026943867054456872) (lf 1564831) (lf 1564831)) (node (lf 15235342531) (lf 1117009263874359380) (lf 15235342531) (lf 15235342531)) (node (lf 1941681) (lf 1130534361642156102) (lf 1941681) (lf 1941681)) (node (lf 1116978477548142603) (lf 108864402407486) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 10000343173) (lf 109960223342664) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 1116992771199516724) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1103469879031496716) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 8191237149027105013768) (lf 3285391) (lf 3285391))) (node (node (lf 11879456909) (lf 10469408796) (lf 11879456909) (lf 11879456909)) (node (lf 106114751783085) (lf 116560447045686) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903762026697) (lf 16442900502) (lf 136903762026697) (lf 136903762026697)) (node (lf 3473717) (lf 7969885233938512265236) (lf 3473717) (lf 3473717))) (node (node (lf 972878684649324680) (lf 119852807651368) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12684992669) (lf 126456722931776) (lf 12684992669) (lf 12684992669)) (node (lf 13134604257418382426180) (lf 1130512369530224682) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359079) (lf 7969786164642314584102) (lf 3359079) (lf 3359079))) (node (node (lf 123708011454623) (lf 954857684640104492) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182341) (lf 15435874390) (lf 125908377182341) (lf 125908377182341)) (node (lf 2007251) (lf 16846274670) (lf 2007251) (lf 2007251)) (node (lf 327691) (lf 8781560015069509140550) (lf 327691) (lf 327691)))) (node (node (node (lf 1368199) (lf 125351037157387) (lf 1368199) (lf 1368199)) (node (lf 59926672416805) (lf 1035937872303685684) (lf 59926672416805) (lf 59926672416805)) (node (lf 6107619411) (lf 1103500665357533196) (lf 6107619411) (lf 6107619411)) (node (lf 3162383) (lf 7305631306099873546252) (lf 3162383) (lf 3162383))) (node (node (lf 1220629) (lf 7822320292945868685340) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 12214681654) (lf 12550824083) (lf 12550824083)) (node (lf 14698569931) (lf 1130512368859136032) (lf 14698569931) (lf 14698569931)) (node (lf 3375425) (lf 7305766419586253045782) (lf 3375425) (lf 3375425))) (node (node (lf 119859250954386) (lf 102260353220648) (lf 119859250954386) (lf 119859250954386)) (node (lf 864796144299327646) (lf 119860189937736) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 131407143526567) (lf 1130534360165761072) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391859) (lf 96768432144426) (lf 3391859) (lf 3391859))) (node (node (lf 15235063971) (lf 837764094462738476) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768159698950) (lf 1035951066711900256) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 958549) (lf 7305586267904576503816) (lf 958549) (lf 958549)) (lf 105557411659787))) (node (node (node (lf 95118293082253) (lf 125351439925259) (lf 95118293082253) (lf 95118293082253)) (node (lf 6936768500368374268044) (lf 119853881704500) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119311307415701) (lf 1103478675661520916) (lf 119311307415701) (lf 119311307415701)) (node (lf 3440925) (lf 104463000387596) (lf 3440925) (lf 3440925))) (node (node (lf 10256632915856606773254) (lf 1116978477548617756) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 1008908578226700346) (lf 135802102669479) (lf 135802102669479)) (node (lf 123160269373646) (lf 101166076616740) (lf 123160269373646) (lf 123160269373646)) (node (lf 3457357) (lf 107762877497376) (lf 3457357) (lf 3457357))) (node (node (lf 88521223348365) (lf 116554004594728) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288670369) (lf 1117009263874195540) (lf 106115288670369) (lf 106115288670369)) (node (lf 7315742765) (lf 1130525565012131902) (lf 7315742765) (lf 7315742765)) (node (lf 3441021) (lf 999906881764573252) (lf 3441021) (lf 3441021))) (node (node (lf 125905692565637) (lf 8412670155297269645356) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270279) (lf 1103463281693196296) (lf 14564270279) (lf 14564270279)) (node (lf 1693419988264583256) (lf 7969732104954111623176) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 900819990092513334))))) (node (node (node (node (node (lf 548869) (lf 1008906378532012039) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 1008900880974135340) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972888033719779464) (lf 1130491476527284232) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136905708437720) (lf 7010510420318724866056) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 94568470151309) (lf 15435874315) (lf 94568470151309) (lf 94568470151309)) (node (lf 8707709976289488437388) (lf 123152416636980) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 1103489670777962516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211553) (lf 8191264172823892541452) (lf 3211553) (lf 3211553))) (node (node (lf 10671546515) (lf 8412724189696705167388) (lf 10671546515) (lf 10671546515)) (node (lf 135802505322647) (lf 126456320278586) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843297) (lf 1103492970386636836) (lf 1843297) (lf 1843297)) (node (lf 3473749) (lf 828753601907441700) (lf 3473749) (lf 3473749))) (node (node (lf 2214846487) (lf 116555346772008) (lf 2214846487) (lf 2214846487)) (node (lf 869298094524989600) (lf 119860995244116) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1941677) (lf 1130514570298343492) (lf 1941677) (lf 1941677)) (node (lf 116557292929035) (lf 13289062470) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 873787397950718084) (lf 105562176667712) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035927981531652230) (lf 125355869110316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1695823) (lf 1130514566271811592) (lf 1695823) (lf 1695823)) (node (lf 2007261) (lf 96766150443016) (lf 2007261) (lf 2007261))) (node (node (lf 1695903) (lf 774704903586414620) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 138001058545686) (lf 66526426882121) (lf 66526426882121)) (node (lf 3440941) (lf 7969786154746709934100) (lf 3440941) (lf 3440941))) (node (node (lf 14563942549) (lf 954857684640038952) (lf 14563942549) (lf 14563942549)) (node (lf 1414197357163462698) (lf 12885606464) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 7181492323) (lf 1103500667102363686) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 8191246171619522560036) (lf 3408225) (lf 3408225))) (node (node (lf 1318945) (lf 1117018059967332392) (lf 1318945) (lf 1318945)) (node (lf 6778560579) (lf 119853881704534) (lf 6778560579) (lf 6778560579)) (node (lf 974899) (lf 16443326538) (lf 974899) (lf 974899)) (node (lf 3489988619) (lf 7453376426261984362564) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 13221601413) (lf 116554004594699) (lf 13221601413) (lf 13221601413)) (node (lf 102816082649251) (lf 900825483422728244) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 1103473177566429196) (lf 16040845519) (lf 16040845519)) (node (lf 3547567) (lf 108860778528776) (lf 3547567) (lf 3547567))) (node (node (lf 11879587985) (lf 9150404801462079504412) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 12214517814) (lf 11879686289) (lf 11879686289)) (node (lf 16711885001) (lf 1130493677161185312) (lf 16711885001) (lf 16711885001)) (node (lf 3424567) (lf 87970996813846) (lf 3424567) (lf 3424567))) (node (node (lf 14698143901) (lf 426024) (lf 14698143901) (lf 14698143901)) (node (lf 96111964126363120197550110) (lf 8412670170690432434248) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 125909316706469) (lf 16443064362) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391851) (lf 12349390886) (lf 3391851) (lf 3391851))) (node (node (lf 123708011454621) (lf 94565113954348) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276495052932) (lf 123159932829786) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2023603) (lf 7453115184498247565320) (lf 2023603) (lf 2023603)) (node (lf 900814492534374444) (lf 130855172161606) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 9740205138888510980100) (lf 704519) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11068532857727317475340) (lf 1008922871206674484) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698569875) (lf 1103512759985618956) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 7969732107153134878732) (lf 3326223) (lf 3326223))) (node (node (lf 10182836931262867980292) (lf 9150485866255372320796) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 8043681238323460374586) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1103503965234642976) (lf 15101305045) (lf 15101305045)) (node (lf 3522881) (lf 8191246163922941165590) (lf 3522881) (lf 3522881))) (node (node (lf 156132798865420) (lf 1116994970222805032) (lf 156132798865420) (lf 156132798865420)) (node (lf 35738356162593) (lf 1026930673317609544) (lf 35738356162593) (lf 35738356162593)) (node (lf 1071983720075411622) (lf 138002266783818) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3408249) (lf 891813893100847152) (lf 3408249) (lf 3408249))) (node (node (lf 15235113123) (lf 8412580083304722071596) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 136354475212896) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023543) (lf 6125039683181291503624) (lf 2023543) (lf 2023543)) (lf 5771788299)))) (node (node (node (node (lf 548883) (lf 12214919222) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 11543429164) (lf 56627600613411) (lf 56627600613411)) (node (lf 58829979639883) (lf 1130494775062216712) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056315) (lf 7969741112153366380552) (lf 2056315) (lf 2056315))) (node (node (lf 253963) (lf 16644104312) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 1117018059967332404) (lf 4228259887) (lf 4228259887)) (node (lf 48934106488855) (lf 1130525562193559572) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211559) (lf 130851279847436) (lf 3211559) (lf 3211559))) (node (node (lf 10805764245) (lf 1026906484061798428) (lf 10805764245) (lf 10805764245)) (node (lf 9076653869361651925142) (lf 8486403099391829803072) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 193520556818464) (lf 16443015204) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424599) (lf 91270471270436) (lf 3424599) (lf 3424599))) (node (node (lf 6375596055) (lf 125351037157416) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 123159530176596) (lf 5033746499) (lf 5033746499)) (node (lf 1648378493627121710) (lf 1103512763743715396) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 864776894657298443) (lf 14899675230) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 2483101701) (lf 12885426187) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663433) (lf 11543593004) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989319) (lf 1130525561388253192) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 12349145096) (lf 1810621) (lf 1810621))) (node (node (lf 2214731789) (lf 94568469331996) (lf 2214731789) (lf 2214731789)) (node (lf 16040452263) (lf 109963377180726) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 1130511268676403222) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 12349243412) (lf 3178801) (lf 3178801))) (node (node (lf 12416458889) (lf 1116987273641295912) (lf 12416458889) (lf 12416458889)) (node (lf 12819325099) (lf 8486511185782886891584) (lf 12819325099) (lf 12819325099)) (node (lf 15369789635) (lf 16845684774) (lf 15369789635) (lf 15369789635)) (node (lf 3539297) (lf 8191327236412815376420) (lf 3539297) (lf 3539297))) (node (node (lf 10625612834976808796176) (lf 136347495776296) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6778691653) (lf 123152416637014) (lf 6778691653) (lf 6778691653)) (node (lf 811091) (lf 16443441240) (lf 811091) (lf 811091)) (node (lf 9060401192) (lf 111063828348996) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 1105927) (lf 1035944471588290644) (lf 1105927) (lf 1105927)) (node (lf 102266125508770) (lf 1116998268757737524) (lf 102266125508770) (lf 102266125508770)) (node (lf 1843401) (lf 134702523580428) (lf 1843401) (lf 1843401)) (node (lf 3260681) (lf 118756383326216) (lf 3260681) (lf 3260681))) (node (node (lf 1543675923) (lf 9150422815860589019164) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8486511180285328752694) (lf 3691421747) (lf 3691421747)) (node (lf 1558312547588464722) (lf 1130496975696117792) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3440955) (lf 7969741119849947774998) (lf 3440955) (lf 3440955))) (node (node (lf 12550660243) (lf 100061329932328) (lf 12550660243) (lf 12550660243)) (node (lf 106115691405471) (lf 116561655005256) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074083391570215076) (lf 1130507971886301232) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539307) (lf 7969903258232626429990) (lf 3539307) (lf 3539307))) (node (node (lf 1335331) (lf 819749695953223724) (lf 1335331) (lf 1335331)) (node (lf 56630151028807) (lf 1117012562409242714) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859795) (lf 828743704423596040) (lf 1859795) (lf 1859795)) (node (lf 1008900880973791243) (lf 122060286967896) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 900799099506311300) (lf 119853881704459) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 14227767348) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623812) (lf 1103469879568367636) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211543) (lf 7969759128750899150860) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670547) (lf 954848890023739420) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512780695877238806) (lf 9150539925943575281722) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1826911) (lf 1130534359092019232) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 122055857782806) (lf 3260743) (lf 3260743))) (node (node (lf 10805813389) (lf 105560230330408) (lf 10805813389) (lf 10805813389)) (node (lf 175926222913568) (lf 1117002666804592712) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076604459) (lf 2056376) (lf 61030076604459) (lf 61030076604459)) (node (lf 3506553) (lf 108863462883376) (lf 3506553) (lf 3506553))) (node (node (lf 55528357437477) (lf 7822320301741961707564) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964745) (lf 15301689444) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798679) (lf 7231844327605877866504) (lf 7986798679) (lf 7986798679)) (lf 126452897726516)))) (node (node (node (node (lf 1335429) (lf 102260353220619) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 8412724198492798189612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14631395522) (lf 134702523547656) (lf 14631395522) (lf 14631395522)) (node (lf 2056411) (lf 7453250292487068925960) (lf 2056411) (lf 2056411))) (node (node (lf 1187975) (lf 85767678656540) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 868404) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151174) (lf 1130491477466808342) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408169) (lf 87970862596116) (lf 3408169) (lf 3408169))) (node (node (lf 10805764233) (lf 126454307012636) (lf 10805764233) (lf 10805764233)) (node (lf 12953526455) (lf 8486457142587358347328) (lf 12953526455) (lf 12953526455)) (node (lf 15101321377) (lf 1130496976098770982) (lf 15101321377) (lf 15101321377)) (node (lf 3359067) (lf 828759099465662500) (lf 3359067) (lf 3359067))) (node (node (lf 12819112095) (lf 1008926169741606952) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 1035944469642133588) (lf 15235326147) (lf 15235326147)) (node (lf 131407076245678) (lf 1130525565549002822) (lf 131407076245678) (lf 131407076245678)) (node (lf 1026906483658555403) (lf 107764890763326) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 4630683653) (lf 1008916274136809483) (lf 4630683653) (lf 4630683653)) (node (lf 1333091880732491784) (lf 981884780365135924) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1695943) (lf 1130534357481406472) (lf 1695943) (lf 1695943)) (node (lf 3227907) (lf 104462731952136) (lf 3227907) (lf 3227907))) (node (node (lf 3288604689) (lf 1035913683047710748) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 8486457137089800208438) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 123709622493385) (lf 1130522263792844822) (lf 123709622493385) (lf 123709622493385)) (node (lf 3375413) (lf 7453367392674450538516) (lf 3375413) (lf 3375413))) (node (node (lf 828750302433935496) (lf 105557411659816) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685107357) (lf 1026926275271098432) (lf 12685107357) (lf 12685107357)) (node (lf 1876069) (lf 1130507971483648042) (lf 1876069) (lf 1876069)) (node (lf 3457381) (lf 828759099599880230) (lf 3457381) (lf 3457381))) (node (node (lf 106113677910173) (lf 837764092583641132) (lf 106113677910173) (lf 106113677910173)) (node (lf 125908377215173) (lf 125351439925334) (lf 125908377215173) (lf 125908377215173)) (node (lf 2023669) (lf 16846143582) (lf 2023669) (lf 2023669)) (node (lf 126452897726504) (lf 130855037943876) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 581639) (lf 14227767307) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 981894675969933364) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1103489670241091596) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 81373255860236) (lf 3195149) (lf 3195149))) (node (node (lf 1237139) (lf 864776897476165660) (lf 1237139) (lf 1237139)) (node (lf 12282388643) (lf 1026920777712959542) (lf 12282388643) (lf 12282388643)) (node (lf 14832853195) (lf 1103489671583268896) (lf 14832853195) (lf 14832853195)) (node (lf 3244351) (lf 972878684648833046) (lf 3244351) (lf 3244351))) (node (node (lf 102265185861778) (lf 100062672109608) (lf 102265185861778) (lf 102265185861778)) (node (lf 105015911309471) (lf 1117002666804428872) (lf 105015911309471) (lf 105015911309471)) (node (lf 13208400242012121219142) (lf 1130525564072607792) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342703) (lf 130853024677926) (lf 3342703) (lf 3342703))) (node (node (lf 11208532131) (lf 819749697295401004) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 1026943867457142880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2007157) (lf 7969660047360073564168) (lf 2007157) (lf 2007157)) (lf 1116987273641295883))) (node (node (node (lf 1155085) (lf 123152416636939) (lf 1155085) (lf 1155085)) (node (lf 103915728511117) (lf 136347495612468) (lf 103915728511117) (lf 103915728511117)) (node (lf 119311307530437) (lf 1130494775867523092) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326231) (lf 7969786150348663422988) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670533) (lf 1026906483659030556) (lf 117108525670533) (lf 117108525670533)) (node (lf 105015777091735) (lf 1116994970223034426) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913153249393488019486) (lf 1130496975964553252) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3457353) (lf 12349341728) (lf 3457353) (lf 3457353))) (node (node (lf 14832345237) (lf 1026930672914726952) (lf 14832345237) (lf 14832345237)) (node (lf 106115691323553) (lf 1008922871206690900) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941613) (lf 1130514569895690302) (lf 1941613) (lf 1941613)) (node (lf 3375485) (lf 130853695766576) (lf 3375485) (lf 3375485))) (node (node (lf 55528894341157) (lf 9150485875051465343020) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490512069) (lf 16643981418) (lf 13490512069) (lf 13490512069)) (node (lf 16712130743) (lf 6493992579054663139336) (lf 16712130743) (lf 16712130743)) (lf 1105972)))) (node (node (node (node (lf 1597575) (lf 1116994970222805003) (lf 1597575) (lf 1597575)) (node (lf 127005875364007) (lf 123156845821996) (lf 127005875364007) (lf 127005875364007)) (node (lf 182526178574404) (lf 1130511267736879112) (lf 182526178574404) (lf 182526178574404)) (node (lf 2056429) (lf 7231916385199915925512) (lf 2056429) (lf 2056429))) (node (node (lf 1302663) (lf 1116978477548240924) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 102266795671606) (lf 11879702699) (lf 11879702699)) (node (lf 48934106603593) (lf 1130494776001740822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244331) (lf 7305658332095684329492) (lf 3244331) (lf 3244331))) (node (node (lf 14563860617) (lf 94561490010152) (lf 14563860617) (lf 14563860617)) (node (lf 136352328261814) (lf 1008911876090413120) (lf 136352328261814) (lf 136352328261814)) (node (lf 1013431976714764448) (lf 1130507971215212582) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490139) (lf 882806693040783396) (lf 3490139) (lf 3490139))) (node (node (lf 1826975) (lf 123152416636968) (lf 1826975) (lf 1826975)) (node (lf 14161633475) (lf 14227947604) (lf 14161633475) (lf 14161633475)) (node (lf 15973843120) (lf 1103500669518282826) (lf 15973843120) (lf 15973843120)) (node (lf 10470088732) (lf 8191327250706466537534) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 11074084997) (lf 1117002667811340360) (lf 11074084997) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 12214255668) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 720652914447876108) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 107761266884616) (lf 3318163) (lf 3318163))) (node (node (lf 1187981) (lf 6863008536317934354460) (lf 1187981) (lf 1187981)) (node (lf 11879702701) (lf 1008906378532274230) (lf 11879702701) (lf 11879702701)) (node (lf 14564368585) (lf 16845553686) (lf 14564368585) (lf 14564368585)) (node (lf 3506485) (lf 108861583835156) (lf 3506485) (lf 3506485))) (node (node (lf 972878685320429704) (lf 123151745187880) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 864795044787617948) (lf 12885770304) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 13134604257418382426148) (lf 1130514568553513002) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408231) (lf 96768163708966) (lf 3408231) (lf 3408231))) (node (node (lf 10805813393) (lf 94563771777068) (lf 10805813393) (lf 10805813393)) (node (lf 1026937276696404162) (lf 868438) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 2007219) (lf 5903588682303826657288) (lf 2007219) (lf 2007219)) (node (lf 94561490010123) (lf 8191327255104513048646) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 1630343) (lf 126452897726550) (lf 1630343) (lf 1630343)) (node (lf 59926672416781) (lf 1117002666804314164) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 972854493581082636) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 87970325725196) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465171) (lf 900805693153017884) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387172460461703204) (lf 136351656640566) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 9224371956933029675210) (lf 1103492970118201376) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408193) (lf 7969849206241004863510) (lf 3408193) (lf 3408193))) (node (node (lf 119859250970770) (lf 981886979388424232) (lf 119859250970770) (lf 119859250970770)) (node (lf 864796144299262110) (lf 8486511190180933402696) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941351) (lf 134702926594110) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424627) (lf 107763548586026) (lf 3424627) (lf 3424627))) (node (node (lf 11476983971) (lf 8043618180232095678508) (lf 11476983971) (lf 11476983971)) (node (lf 927851487757353094) (lf 9150621011627589025888) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 958517) (lf 7969669054559328321544) (lf 958517) (lf 958517)) (lf 109960223064116))) (node (node (node (lf 95118293049477) (lf 1117018059967332363) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709976289488486564) (lf 1117012562409111604) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121510330671253) (lf 1130500273425743892) (lf 121510330671253) (lf 121510330671253)) (node (lf 3473693) (lf 7453367388276404027404) (lf 3473693) (lf 3473693))) (node (node (lf 10256777031044682629126) (lf 10469687324) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669463) (lf 9150593969139103825978) (lf 135802102669463) (lf 135802102669463)) (node (lf 123160269373598) (lf 1103486373316771876) (lf 123160269373598) (lf 123160269373598)) (node (lf 3490125) (lf 108862389141536) (lf 3490125) (lf 3490125))) (node (node (lf 121506840682637) (lf 981901273039798312) (lf 121506840682637) (lf 121506840682637)) (node (lf 869299194305118384) (lf 14227783764) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 893029) (lf 16443228222) (lf 893029) (lf 893029)) (node (lf 3473789) (lf 13154844740) (lf 3473789) (lf 3473789))) (node (node (lf 94569074278532) (lf 954857686116761644) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512009) (lf 1130484879457419272) (lf 13490512009) (lf 13490512009)) (node (lf 206716307161204) (lf 8191093033839028895752) (lf 206716307161204) (lf 206716307161204)) (lf 954863185621057590))))))
set_option maxRecDepth 524288 in
private def p31762 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a41c0507f854241fa324c649201d35363118621014a02640c98d4d059519263248adca23b142424684ef0a3e2eba6a6c27303051c663bd87188c930b4c3078d4d17ee17642f686489a9b0b4c54b85df223a2cfc4d8860f0c320c9436587850d6e0c746b0819d06c60ab41518a971a3a353411582dea23f07ac0f9854b17dd447630c836506b6360288dc1930382056a3b4c76b0ed144668468caaa22f0ddc858511588721412381c77b0e05444e2ef82d105c144461b29111201d2b8e30c8ae322232b741a18b3e8dbb0da436e86caa21f0b4416f510d8c32093c1268021014a41c2320c6410c3942360cd908c9adf185c30c8d6e98ab185c30c802b005a31546428d6f81aa05cc0ae4cf799ee35ba885c43b01554426145828d1a2d33ce1188cf2a20f035484f4cf799ee0ac40ce91038c32440a875c5df21d5441630c831d06360d6a881c363062e0d7a87acce1030e32ca875c2d121e91a76120809521561a7267bc2b321d5311667b8c45189543de0d285048c73185c69f902d1a7918ce02a8291012a198431c86910cba18cc357861921ee4242880c1d50aaa086287fc7630d2143f607e8ca0a1f702d40588bfa981708ac1178c0a99ef096c12b8cf6a1f31a24326c7630c9943a602a822f21d143de173835b06ca0aea691c617085a10c4692902d1a4504160298095217a0412694c617092a141469450f585be413c19250f38f0a1b2a878c0a706c543be05b80b5180d43b62ef82df20ca17fa875c61f0b3d311612a8c44a1d300b403250a18c3217342e0819721420c441b150979a4a15546c8508b8eea195a15bd08b056d3fde2da861d1fee1d6a398c53f0b6a425c3984081808a0202347c68f21cf1dd434e502b9a4a309c86e80b52055436e21a90daa1cb10b42188d90a1c7198404a50e18ec61bb2378c6950e461bc286fc1cf04a143760ea8216a1b7185c20a50d99aa2435e1c7849507b9435630b8504a1a7008412850d185520942867d0b519a143366a9902d1aa1431e33880fca187430c15686230c32431c1c390cb833a0d7a863c2ad0c32065c863835ea193019400180fca18f070485250c5886a02aa861c2ad0c320bd484250c1a17a025231ec63d012942fe3b18670a17b19c43b186608c7b18f433146b58b921704332c4370ac518fe04a8665057218fc35a466d8ee619b285dc2ad00ba0bd4110507b8c46186404c80bb20f542e605f8084a16f0d940d7509983e62eb231ec63d0ce603f2346d0990d1942d60b790a4a1671dcc34650b18c46187c30c8283050e0aa485650af850e42b60ec82508dd71dcc37550ab8eea197a1bbc1970c320a8c1bb835ea1531a140d850a78c320d7c0558365084e42260d7809521121a12852c6190c2e056a851c0990595428630c819706ea0d7a84fc19d20e1427607e8065213719b484cc7730c95425e3c2875a8e8f1dec3a350958d2a025431f8664a11b186430b908ca1270aa412642018402005c104509183aa0852847c5051b71423606b815ea117025435790898ee61972843c617085e10ac6ce902d1b5942160ce8362a107026404d8362a1030174156907f83ae088283ec05d055a075c111507b870e0d7a83cc05f07220f8a83bc01920eb00940ff50738082401a3bbc7770c3941c630c861702bd0d76221850486b70d74052835a8d9318641588597014e0d7a323c6470d91192619286cb0c921d942ff504fa09e1b2a0f1c1e103c61752767c2131d9d41be260906d8bc20c74305506b8bc212f430350698bd217f2833c0dd027141963b386b98ef61ae2321c7690c861b841b4506381920732830c5f720bf178418d8608a0bb17bc1e88496a0a717dc2f0831b0c15143e30e850f20a61de282dc5f70bc20c6430546458e561914372836a8dbb192436e420383b2011410146c38f0a1b0a82cc0a90a05415e2639044a0ab1c0c829c77b0e4d41460d5836aa09f1e1435b504d85c2407630e901d0d751d7e3af85b4a09719f4382c76b0e091c5e38b87850cf1412638090478f0a1c5a822c5e10c0d1c3624b87010f0a1c32821c76b0d75410616482c1015540fe19d8630a07b0aa4124503b854e092a81cc5fd206f142c81ac7690ed61ca2819c5e30a9218ac24050318bba127c22c846ea05f005401183c0a05b10f41cc8418a0570adc34687730d5d40a619c8630a04f017c1ef50258dde408e3aa8672a043028c013501f8c3a1cd480ec76b0ef9406e0ed81dd0ba9406602f843d07bd405e02f86070bea0f9a80ac4470155404e04b809f039918362f0860ca02302940e6500f8c322c22806c059018601ba805c51b0c614026289863089ff0e4c20844fd89fe029c27e500780b20314201806ea00b066428b84390a01400e02c843707fe0f82208c4350821400621b83ff07bd3f8630e83690ef21dec36f46418efa190c35d87790c821d9c7f04fff867a18c27fec613081a15ec7fdc4cd1ff3187438b8ff78f0a1dda7fac1df04913fce2ec85ff0a7e3fc63b387338ef61cca7f7c2651fdb187435487590efd3fae309840d09a13fa606d81589fcf176425786028c0317642f686009fcb118423180269fc717647f0c6010b4e0b7a7efc61505a60d0c191422983be0a9c1144fdd8c2613c422e84cc9fb7128c7ea4fd99fb22aa42578abe9fb312942538aaa9faf084c11945fd8bb217f27eac3d107e5) (ReplayFast.packedGroup 6 0x25424a8295052e35d46c1856107c9318e3658081225a064c0cf819d030a026405280510c2e18646be8ce91a8a02cc03982951936025432e86610ee61d8c32a86850ce2331c07e836506ce033400180cf1aae057464782cb02c235bc129807b18c5326e0cf8c7721b6369263bc0a7014a10a42168d971b7230ee2b08596810302040cf8db681030204006c00d1a5d1abe015802d189235bc63b4081814e029430b80810ceb10ac219842f210e165c2b084151b2102060ce8d810d9602046a4420d853a352a040c0810dda1d8c330860f03260614028806100e60a5404a80b321de3344106840b8ade166c67740818102083617380a7014a027c30b8221004a10646d440818d96183c040856f1a910206173912d014a027c02882270aa6435c6de85611b3500363078193033e06748468185014a014430b85cd0b8218641058315041a003464b8cab197602cc14c902d0cea458404080951876197432f866100561dcc3ba87630caa18d434886af045a326c8a98ca103aa102c0ae816100f608f454f46af814a1864848821521be328233ad08d033a003465582990326325c059820d0b9a1704105831500a2188c1c18ca3045e0d9c3fd86ae801b064c0308d13001a086605990ef19a10036689820d211a06742e685c104160c543078193033e061405380a500a20034117822d1aae334467c82190eaa458c8b2400d841a061485b8299000b014432887230d2a085400680052139194602886510cea43228b3c433210d344e689820d211a06742e685c104160c544ac50b7841a42340ce85cd0b82082c18a8193033e014430b8c5519aa35f405980650c9e1d548b18aca9a2702940c9822d216e0834846819d0b9a170410583150c1e067c0c280a700a2344c10c875522ca064c0cf8ced22c636da8b2c6171595458e3458673030a014430b861901fa040c06684f102ba05840d84d139a26454c6a450b7816633b2663c18500a2185c30c80fd035e033485b420d833a08341748d80841b064c0ce908d00a2188c64b8cab01660a6410683831a9a08bc1b3882f0d5f42340c98c97033a32ac1b3819f197640b40c280950cba1dcc35782ba841b42340408c3b0056067c65d902d033a32ac14c8193192e02cc0c28051014a458404a865f0eea18d432e87730d0a192c32a860f0132185c30c8065041a102c0ae8161035e01ec1b282530595102e84680a70c2e008c06684190022102c6594081a11a067c65d902d033a32ac14c8193192e02cc0c28051014a458404a865d0ee61a143258d6f18da00b4032822d1936331c040516180e601c4650915b187540b630b842b085e32cc8168cb0a16f05840ae4d4d9a9e0ba46514cc782c2064c84681851936325c85b8d4c8d27061404c80a50c46187c1428cc7216e0b2a10cc29303aa01cc3318693012a08642a9858d0b2e421c6dc515f8c320a8c84250ab80220254855863499f3186467c90ad1a65454e0ec9152a2bb076414146f38db61bca8adc61904da09328acc04504de07640ff51578cbe02528aacccb06dd454e30c826b049d454687c81aea177075c85d514f80a202b403d80670c9a19628a6c45d09e2133a8a5c4f117b545060639140a29318648a2514780ba41fa8a2c19d22870a8c1af5141832641c400d8021211a17342e0837722820c5211fc073047d450615080ab04461ad62c986b4a27f188c31086170c320a841658099017a056c89ed07101aa060a622c2b506dd1a6631186210c2e186400a8049008a0574332c15f0326060a307ca970d32064c8388021216a222c30c8b09227a42343248c45145e188c2e685c90b82183c30f90eb06820c543658283018e0a8405582230b261992622c19320e2005401090b5211a17342e08253221a07fc6228cf906ee031c1878315062e0a84165513d936207ac34c819320e242d4010913b152e07b4517513b8c46187c30c9139850e0a1488fc29f04a11b2e30c8ae28d7717242dc861f0a951a663248061226e0c6c18b908d136218645848b3f152e2fdc2ef82d10d321aec17082df01ba08c409c836f09361b9c30186e90ee11aee34c860f1362192403091370c322c2418b8b3f152e0c6c5fb82d10bbe4234311861f0d821adc35d86e90f0a1dac3b886cb0dc20c9c1b7823905660ad43018a2f09360a0c6b781388d33183c4d8864900c244dc30c8b09062e2cfc54b913b211a17342e09139062a082c16885df06ce1a644d88a970b72172430f911ea2770b44875832504621b7289cc60f06820bd40ce90eb220608c411682a31a3144de84685cd0b8204dc883830e8d9b1dec366513580a202cc0c381af01fa42fc34451338936147a224c61709fa1124282511d8c424472350c05f086e0e441ef465b8d421c8c32d5131817a09cc165500f81fa00341204081817a09cc0404ccb8ed21b82571c1df054e0942324c9b10c92403c6658ae315b944be0228273010944b68468cbe95c742345718cbea2570a8411051298bfe444630e87670ef61de2571c2e905a6188c8888ae30682069c1c182b3152e177c8948a2f03da1a6616f86bd0eb21a641195129a2220b1457151278d7a446e3ac869899971924445911115c60d044d8862315ba446c1c1908d192e0ba4665907f198e2a5c0f682c5145d446e324911115c6185c30c911aa24b005401d912383060572890c6230246)) (q (ReplayFast.packedGroup 6 0x144348917318d2354c03981d5212e356a34ac6190152094485e4651801a185c30c843b0ca2017415790a502be02ac06a8d4a8ca310ec63f843b001a185c2828d2f1a9210ec631908d001a429462686170c32057c00d80d521a60aac01190871aa208bc650869507ce19440028cb28d2b0014658465183aa01cc02885530d324374215869519761c8c17486509aa335246a98d5100ea42441f350d3801a433e0558d4b8c4618846a54ca1800a3282848cd3322d2075434c4c638876003431186210c2e1864852815f0036035463182af0156352e06480bf0305318e21d908d18fe3524626908718c60aac3488d531a533494659822f000931fe00686170a0a45aa626c00d016602d48678c4c8d230e3c2148075210e185c30c800d02be03348468051012a197432f86610ee61dd43b1864b0c6a19c43488d1318fe345e64f8d2901fd31fe30b8619001a057c06a80cd211a01440ea8011005a31fc636822f05d24242689c6170c3200340af80d51a6631ec8748d1698c70f2c2e485c11a251a4e3498c631a653526307800d0c2e18642cd8d491b7a057c0118d4b0ade10462088d769a973524869829f1a6d35260068d491a960a846ce4d4b9a92003430b86191a961064011815e9a9745842cd8c551a92003430b85cd0b8242346ce83150a0a0a7c30c908d0c1e45ac6348c4b0c72349465982e9153e08f415f89da9897185c30c800d02be0334846860f00a201d4216856f1a2e328417480fd0ce61d543318095016602b466790b5189531a68b586170c3200340af80cd211a01446a58db922da01cc8b386730eaa198c6348094a2c3352400686170a0a3524006861722c210640119070a2c317042cd85c9079615b462a8d490c1e00342e68c9b211a367418a829f22e601cc8b0856f212e36948bf8cb2a2c3185c30c800d02be0334846916b1986334469882e9020a31a605980ad18d1367631186210c2e18648b84d498c1e003405491610d9646046a48d9ca30302a4051859b0c2e1864006815f0042088c2e485c10796158a8bacca1226a333a8b0c4390152183c00686170c3245d46ce815f004209446a4d1610ade352421b8d90a2eb02a40068d4922e945fe24a8bbca2eb45ac2cd8c550152183c00686170b9a170430c908d02be0c5401080cd04a242f405980ad22e631a42b78ce1216a316a8b9c5c10b920f2c2b6917522e545f6174863ca17b109c3078051217a01cc04a86610ec619c48b6856f1a4a45dc659516d80a2330c8bb8d30a17b109c054805122da345c650807505d2025485e90fca2f706346618cb322f315bc650517785d203f2634ccef216a31a28bacd4b0aaa345a8b9cd1719420ba456d5171a14a057c00d80d5015602f40638182a2df1bac32550d3801a185c30c90d31a6d45b600686170c3234fc869d0d302bd45ae0c68191211a32ea8b4cd530856355a36cc5051af91ace36c86b2a19b185c86651659aae125465151638de60f5a85bd0b71b79442688482931a31367621d84371b39458621b8d3ca2b7125407f515385264242896c29f0155439616380aaa1bf008c20b4cbf9b6e125465f46ed812a42f407f4007812a197433087730ec6192c3768067000e0f5a86bc6172193401466a50c785463522860c617083142de148829b1a31310602e82a1015530ee1578c3a8d3301442a986991881427621c9095801a4352002c2e90009421e14782991a3140b622385049b2f0a7c8ad4d83886a10526a4c617086a032c6a484188c6708bc3194c4d816a02b46264d5b845e31026a4c01f0155344e2b4859699f3147422a4cd19b7212546614cc7998610b4659420d852a0832655c2e70441326e8728d9d085236b2647c65d0129318e349828f1a6d315662a829b053a347a62acd310532360a620d095042d1d763bd875d0b691b6630b861922ca0d0c57d46b38c2e2caa34cc22f1ab519d6028822d005e0192205c2c507050d2632686b28477141c22a4081816608bc1468004801b003405380a50c2e1b2c63182190cea020210cc07300ea034686d8d3e81031b2c040912d032606740c28051043234dc66780b30476025433080d10ec6000c863423b8d960a741478d4b0b3634ca068d12d03261b2c66780b3033a34dc6318081030a026405280510c2e186432e86610ee61d8c32a86850ce203f466380cd06ca0d9c0ae8d3302c20b2c068825300f5086611d8081225a06740c280510432000c62a80fd052a430210cc23b18c60204896819d030a029c052809f00a2185c30c821902ba008401180cd083203f433987550cc61bbc04a8295052e088c6bb8d830aa6158486b8d748477064c03080b321de102c66842198326018411d8219033a08ec349816118c60204307818500a2025433180d10eaa323c36c8257047a0d246a74693852a0a2c6a7423b82c2318c0ce818500a208ec20580d1012a0a5414b859b1b050346040912d03260674846818500a2185c2e685c10cba198433187730ec61d5432586850ce2019c07e80cf01a21a4c8b181b115960c3c18d8a8117a6177c17090651fcd1a4e6208d6f18e1102e30781930166436c2058ce084770584365860f032606140288077015a323c129823b04b2025432e87730d0a1a4c0eb869903fd323e0568c63010244b40ce8185014e027c028807b229e196432b83e90ec61dd4338865f0206) (ReplayFast.packedGroup 6 0x8434a84108d5f008c00a840307891a5630c911e8823082484685cd0b820c5400684110c2e18640c9815f002a006c01090a5018e42d4324908d0b7217242e0861f0d2a1b5c03781c10d5e166c80383ff0a9215944308205020a44ec6848dad18b6425c12c89d48d5f1abc65346d7801a306234ac37d025e1acc106c00d081a309a104c2091aee003460d86230c42185c30c820d1b2e0a7c128802102ba060c0948d60841b42342e685c1062a192469b856f0b3636f2104d08d0b9a170418a86950c92188c31086170c3208246cb829f0dad082684685cd0b820c542cd8c550c4608241c0820c8c0f03540134347807a0d1a106c6d90c91082634a80c30b7217342e485c1025204d410481e9068e181c18f8365058a08321a3c6230c42185c30c9124841b0164324908d0c2e17242e5806f200e0ffc22783a309fa009c8b580cd10c208346928cb305d20d1a106c8610d3215bc106834690c345cc69e42098d2a04a42dc85c90c3e00fc80385490c46188430b8619040a0824010827322451b5e128802102ba060c89081290db11abe1748d1c868f1abc07e86710ec61b5c1a3823d139e32fc6cd472383e63fca36cc1051acd1abe0298055193d1a56324908d001a185c6078c2718060ba42068aca832b06540554691804a0f1a328c445187518e615585968c1f016401f806e888315bc6dc424d8c46187c30c90af0499104660d812f1ac10f2e065843701550d7622e8ffc860b032c15bc439015508361748d30820b1034359400d8c3200340828411020a003430b8619041a42340af8023083202a421f835f06c642841b282e7056d0836082800d0c2e18640af802121a20834082860f060a33dc2b64305820a003484686170c320ac41af836321420d94173902d056f185c30c800d02be03348528161211a0adc1829135031e33a2182cc97031632ea15bc105079618e41ae90c3020a0f2c31c835d001a18641568363060a0b9c1af83650d96185c1bb90a502be0adc6ce8161019a11048ba82971b7918e6082800d218e31321aec3cb001a185c30c820d02be008c20c80a9084e110485b835c879704141e5800d0c321046156836305ea0d7c31190a5082218ce0e0838688231864006810506c601841bb9136856f185c30c800d02be033401090a502c204141568363060a0b9c1af83650d96017402883771b3a45d404e842700e6429c04a82b7192d0f2e08285cd0b820f2c8468c4d07bf45248af837306210f2e082800d0c2e17342e0861907960a241af836306ca0b9c84690a502be42841888161004203341b98251221245d21e5c105001a185c30c815f004243441e5820d0c1e0144030861907be36f42b68431085a348c2c68639045e25a411e902a87bf0f2c21386170c3200340af801b214a041488382b1219d0f2e082835d05520f2c03980751a7d0f2e307820d020a0d7415482b10ada36f402880950cba1dcc3258d130ade18cc692435d8c2e1864006815f019a00848528161211a0414028835f06c64284128836505ce45d403980950cba19843b987630d0a19c40d780fd192d0836082800d0b9a170430c82a306be0d8c1b9908d0621041600686170c3204140af80230822041488c86170c3200340af80cd003600846a48c4d0c1e01d41068d1f0d9634dc349856f1b7a0abc1ae83cb031e061c8648d7c8797014415b809486bb109c2148c3b1ae90ade02886610ec619c465580fc841b041488c820d031e061c86b8d7c841b35240828d4f0c2e1864006815f01aa321462690e90c961dcc32e828d00ea014404a842708561b62082c1050c2e003430c90df02bd04163078651056e1b2c846917b0ca20adc36586170c3200340af80d5019a008c0108d49189a4234106810500a20f2c6c88cb3191634fc016807306ba025421391670a0a36921aec05d00a2197433087730ec6192c338806701fa0fa4173835c8797194415b86cb0c2e1864006815f01aa033401180211a923134846820d020a014403a83cb012a109c215842d211d0f2e30786cb00ba014432e86610ee61d8c32586711b7a15bc69e8c7b21fa00b4173806707d20d7611080a907bd0ade082800d0c2e423415b818d22d60d7465842b79a9219440828c55189a423415b8d2921990ade3288c551a92423462686170c3200340af8021019a1a541e582b7085a36f215bd10d04a601d430b8619001a057c06690a502c231348468051012a197433087730ec6195432586710d220adc357807b189201941378cf2856f01d415b469180a2328c8bb8d188797312c84a8c68820b19446a4860f020a1b2c8468c4d22f6083484e86170c3200340af80cd211a0f2c64d860f00a21a4403a80950cc21d8c33886990e4615bc66880fe8e4701448ad8d448d3345e4661469180a234fc6598da500e61254376456d9aa634cc2b78d5c820b04148b5843918fd04166a4865118aa185c30c800d02be0334010908d189a1a54282865118aa35248468c4d0c2e1864006815f0042033434a83cb193601442b680950cc21d8c3388d170ca2352462a908d0ada185c30c800d02be03342e685c1062a31341e58c9b0d22041488682b784a60ada2b6c5c1079617242b680751b5a32cc6d29097092a218215bc22f00a20ada082cd531a9a328c8b2807502091a468468c4d0c2e1864006815f0042033434a83cb1936))) (q (q (ReplayFast.packedGroup 6 0x177423842df8bbe0b7a2ffc5d90bfd0c8e30a832289a3184c26844cf8c26133a193c615064d0c9630a83248c071764301446f8bba11ba2a2c5db0a8914f62ed853c8a7f176c29f47558ed61d7a387c76b0e1d1b1e3b586c68e6b1dac39a47518ef61de237dc77b0df51a963bd86a48cf71dec33d46378ec618da335c7630cd51cb63b98c8e8dd31dcc3a846e78dd21b9a36ac6e90da91b0637486c08d5b1ba4356469b8dd21a6a341c6e90d051cae396872a8e3f1cb438f47118e5a1c42384c72d0e111bfe39686fe8df31cb437c46818e5a1a023a5c7590e951d063ac87408dfb1d6437e46f78eb21bda39bc7590e6d18ee3c2863a8e8b1e143a2473d8f0a1cf236dc6db0ead1c9636d87248e2b1b6c38a468b8eaa1a2a31ac7750c6918763c1861c8efb1e0430e47798ef218723b0c77f0c391d6e3be861c8b6b1d842da463b8eb616d2008c63b002118de31b80108c6b18d400846578166014432b4c0780aa454a601c05d22552ffe2ef910e97f7184c8a64aa38bea41aa4e7c05f2001152e2f1854a84430174110422580ba0892111c05d0445089e02e82268907179424144df8c2e137a1f0c05f07c1043602d810c8a93178c2a445518bc615422a6c5e30a99153e2f1854e8913179424444858bca1212240c5e50901121e2f2848680df016403746098bc21822305c5e10c150cc630c833087c7017c1f143e580be0f92082c409020921862fa904490570e6480c4753807e4032114c05d04511b660068c368d97003461546b3801a309a354c00d18451a660068c1e8d2b003460a4693801a304a339c00d181d19c60068c068ccf00346014663801a2ffa330c00d1835197e0068c328cbb0ac48854657a2a20192328c2670adb1af4224c7590d510f9e05a90e887bf0ce413f43478176020a104c05f07cd05b6317837e820b02542e685c1211a0f7a04ac0951ace082404a85cd0b82423418786490c460dfc0828d60812b08240068347025e309c60d8075032642940b68161216a42340068617182a300c87d8bfb17fe0a3c029818d0066112403d86570eea197c04a842b200a30ba224c00d04a6095c8868c12868f082400686d90d961a4c2249119183635dc66a8d4f00a6061c0948075016e321406781351af60d1c0cf8d7d0d2a1d4a1a3d11919aa08246a780b71aee01d40068c1b068e061c02986cb0d2601743118621214a060c05c806f200e0ffc1f486611ae635d404a838d091e458c33344498db2017431182090706423400686210ada309c6a98ce1196604a405b8367026a3684224819f1b4a147c2468509163d11266d0908d1966322c067800d184e014c1a38ce121ea188c31090a502c2060c0d780b90d1201bc3b1867101fe12342248da48adb082436c86cb0d26017431183830cba0d1c09481350ca2014c0c6856d014a02640cf806f07d21a543318c7119ca33a4067848d0d31198e310851f031a1b2c32e8673016e0d9c3314695885631da331c05300ea185c30c866302ba058484446739aaa355c24685091765198e029807500ba0084066822104460b9c2a980fd0ce61d5433186ef012a02dc1ff90d91aad15b6104862307061b2c349865d0ca20634029834700ba188430b8619214a057c0c180cd017201bc1f486610ada1a5434cc0ff0ce61d54377900707fe336466e838d07ad1a56672848d089233a2330c05d084e02ac15783ff193515b685281610412188c1c186cb0d261974328818d00a601d42b680b706ce42222b6c05d068e188c31090a5030602e403782090d963554330856d223a11246ab466180ba0abc885465180ea082436586930c460e0c8468c9719460d9c33086950852331c3288cb08cc31b2c02b882b1962194434c465d80ea42340068c1521de300c6038053031a0d9c4308bff019e273c0cf8c2f0856025432e86610ee61d8c3428671036603f407f82e709e21aca4e7c00d211a300c02980750c2e42940b081af0d161d543318095084e10ac2828c2e90c300346098c150c46187c6b78bfb0506095c4f646d98db236023a9c48d0dd91b6684685cd0b820c5431182090706003431085b90b961b646138d251aa63384659834702520ba41b38c8b026a120c6d08aa308da401c6c346d9841242342e685c1062a188c1c186b3081a192234ad08d192e328c0c480b706ce025432e87730d0a06cc0d78cb70a12058465d819f2149110606780fc8413082402e86170c3211040c9815f004245048954441841211046bb8d61001a306c02e86cb1a6e335488c82a1026a35ec2cd84111b7a35f42b7911c88830824365805d211a188c2e685c10c3e11041c0830f227e192483f912b050a1a5400b8d6f017a01bc202813a88830824150805d0b92170422086492256089c01286952002166c2b1469584121b2c0068c271826166c2b78c36888336a410482a10d2a030c1a3805d025204d403786cb211a166c803841107fe113c36c84411b6e1d4c88e8cec8ea7365424a8bbe888311043a98ccf0ade33ba3a9c7530ade36f23a9c5b90c42172c2418c7b1a8634ec284846d171d1b662dc86210b96120c34c8c6d196e32bc2368b9e888311046a2469585ce0824365908d001a309c6038c03182601d40c48053052a166c61b842d0ade0c5c89f82530b1e1d4c3ab87630db619c4351900e8823067c18242098c2e1864104819302be) (ReplayFast.packedGroup 6 0x465e04e809b0b2d136626c815ea32b078c11051938742175206cc0d90219464605c806ea31f05d4803518d8ec21d2c2b8471d8e961c7283dc7450d6d1f4e199907a8f8f1f4c82e87c68e2f1c5c0b3518b8c320ccc31851858afe4612609cc13080d462623083c2a30f149429e51198b4a169c88c5185875614f28c1c5a70bfd46062d7846b0a8545fe2968548a2f71bfc39c4d9b8a9615240268d9aa2f3160c03c91778ec21bf4212517587660eec0135173897635f28b8c047011144be2ef912ea2db084c7a3516b81ba0b8a8b4c75b20860b7a8b3c4c10c1539b612d8e6ca23f15ec88f516585261cb28b1c5f50c11458684e850ca2bf1314305515b83960e1a8a9c5b522a31c24237514f881a3f728a6c2e122931b043b885fca2830814142513f896e120289bc7370d7944d616782e09ccb01e42068e649b7336e430e513383da44be80e8bfea2571d9c35c8bfea24b149429f4d458bb212ac3be875b0e123512891c40d0999448622d8470a23f149411e911d881a15d288cc471221f0b84884c6c10e15440665f82848da31d2c36850fd8ec21cdc29e50fb8c2a1d4287ac6cd0d89437636090dca1d70b4482650e983820e02872cd4b0eb5437e6c0846ea1bb1dc42ff50d9854e077c11150d38542434a4b9c983075625ca130c5df0d721d4413082e4a1af07940f385d4a1a7075c11150cfa1720cf404150cd818e0df416543db8aaa0f6a864c07508561cb2863c2990322438a6dfc0b1016e36fa85ec19d065e055a85bc0c7216b065c05550af853e092a854c29f04d6076412450a78a4a150a852c3af075220e265bc5d92222180238accb707ad1b6e38a86528d471b6c35150a185460b2a84ec72b0ef9425e28b84548b1f15bc2c75095855202aa848c2ad04411bb602986eca11f074c12c823e8a6714cc844c5f90ba9421e054809d0446005c03750858336035c086503d865e40f233fc079084a19fc0b4507fa0861b8283dc34b05aa0cc2819cc5b070d40b6262860ca057148c29f501988b2127423847318a461cc280bc4c509d2147a80ac4e70c61403e2738480a01b17dc304500781aa055a802c3a5084535d6038857f1ae9400622f84809b7b12e46be4db98d0605a26dbc7350e9136b62c286309b5317846d2c33d0793161c31843bf877e00641e44da1809a0f226cec0471b370e4c1e04d97a08a170c2a54d958e1636461678d878d820b7a6c0c7090ef935f6271845f090535ee2bc8d189aef1c0c399853d0b5e11ba6bac3af084535ce22f84869adf12ac2fe4d67876e12226b0c7610e9615d26aec5cf0a96152402683950781356e36790432225355e2508d4d08e135560e383809aa71a043be4d518e4e142a6a7c3b720653536384876f0bf9352e38284709a931d9c2fe4d458ed211c42d285fc9a8714c429780269a7f117c26f4d3d857e439269dc1a7226534de19a86309a67332c1b54d3181e6120a697c0e302d134a62508d169a4b19f434187691a4718742d085fc9a3f1bf438e432785a20c9a68ec1d90495346603a807319c9345e88885fc99df33bc33e4d1380e234260d5816699e72fec38d8cef8ed217f2676c43919d3114c0554ce58a4a15d2670c45b09a13376154832f210919fe37e867e99b301d4216872c99ab00540ff4307835e0c1c03d4cd1808e020a667c049040931c60648c70856f066406482b6998f00cc02980af1986110433686549987058c03d4cbf8bc6081265dc4e9030532de8b7806681cf00d40734cb38336035c0ab4cb189b23fa2657c07b060e06c2655c18d05d203f232dc29303aa196a653c15702b6036c26f4ca3830e033c24780ff096a1c5433b4ca1808e021264fc4390a05326e2758630873b0e741cd85d4992f05fc041468d872e0f021bdc37b0c6108560e886750d1a0852647c56d04c9039e0f680e686f30de43184c8b854a0b2a0cac05b032932162ce863098ff0b2c63dc0a908a931de06384550b3a402a638c517039931b6009808298d302f48974c63869e02aa62dc2a3034a0c12626c1a5189931561c583d681a7034c086465d8342016c32e4307a1161a1a180c30706021752626c2b12029312e3358658989343e40d84c3b8886409a3c0c64d0cd642fc3c08066986f1d8437e8422986710dc813427ba046004213cc27b04f218c2617c391204d30ae1c883c0984f00941e14c238bc218c260fc72d2151306e00e81fe983301140414c158c761ada609c43704110a0601d808284fb0a04316827c981f0ac41b047118e2216d23c2c0450f0702fc041465b80f6196c120478181d2127c07f477f8c3a1b9c1b54397872e0e542ea477b82c2020a3bcc2eb0d861ada378c77d0e56142a1a3c0c908a90c4e22d83a908dd05f6021817d068d0c2e18585c706250f6637883d88eeb10cc2c8477380ae44023b5c071229d1d8e2f090168883061c22043cb80be0f2a040c18701011d7e30a90ea8eb301240ff4757813641ea032c05100c901a6028806880cf014403345758c2215d22b9c6110ae515c63088570899b184c26645418bb615022a1c5db0a85085602a8214848301cc12043d980ae0f6203dc07100f50f5e02b83d687bb015c1ee43db80ae0f6a10bc055042d03fe02980fe8203014c080410380a6040a07ec05301f90b8e2ef82e285c3177c17042e58bbe0b9223ac5dd08e911ce2ee847288e3)) (q (ReplayFast.packedGroup 6 0x1600284ef00b61ecc42f8e350f960fbc00491a51d25002600287cb092a00243d9885f1c6a0fbc6c487c11b0a3a9a6c4c4ef00ba469475047cb800a217c71a84ef00be01743e591a51d3d1f2e002885f1c6a13bc02f805b0f96469474847cb800a002442f8e3509de017c3e591a51d491f2e3d9822f000a217c71a84ef0f9636226c9c5ff20ca0b826c4c05f234a3af242fc7b300be0024002805d00b6217c7c18ed71e863da424a8d85845e1eba42fc05f000a017402d83ef1daa3d047b387cb891a1eba3d9c0591c5e38d400287b30f8313bc8d247b380b2376a004c0590012376c0048dd907de3b02004c00500be1ecc0048ef48f6713bc02f805b00b21f04092851f0b361ecc7218ddd1be2123428488588f67017402f856700b601643e58ddf1c1e1ecc24a885e8f97016424588590a1237d23e0c0591c5d1e367d683f11f810dc610b8d9307e2361210bc3ed07de3eca004c4ef07d2049428f919e800b0fa46e58e351efa00243c683ed07de0dc400283e907da0fbc1b88d89001a3ecc44586311f56017400e87c11e623c047a9802f045a02cc032864b2166166c7e88555042d0dc68d385131f6100166e58e351efa00243c683ef0f963eac02f805d00b63bd47808f531dd63dcc0598187010208bc146800505ce0dc47d04fab8a2e04947c54e2d85ca389e89b85448f970fa41f683ef0f9636261e28d888f970fbc1f6800d07d218c44458fb28f1b3df402f878d1f811f0613887588f1b38d46e58f7d00121f2c28b805b00b204fc00483f11c6a372c7be87cb0a2e144c00683e9012e017c00f80131dfe3eb46cc8e27111618c41e090cf01e63a143c683711f391e3602d805f1dd2061c059805d1e9a0a64174800501021e341168f6f00f23ca413887c09c4f016c02f8ee9016601747a682e701023dbc173805f1b3201747a6800d0142025c18b82cb0b3632141388fc71e520a6c10ac22d0429370e159822f0f551f2e1f4805f1f7e3e141f891a91f55002671a8dcb1efa002471643dd866a055a004d1af07d2144c86a805f00b200241ee91ad079237141f58dc287bb01641e283c91b91002602e80591c2246bc02f805907ba391c86a83e9078a222c80480710a2e016c02c804f1bc637d42478187015e1f2c2cd8e55053610c42aa80088f97016402d8de3091e389c8c791b11c32095c3e551b181420074125518f813e463a1eec05f00b2003e72383eb1c7d00263768009001e0f728d7c0591c9d463e19a918e8793025c00990cf079242e28d6c05f00b230a461083eb18394356051809f21a946ae86e9134878b007c00985e50bc60f12716c3e900be01647268e2d1c8a0fac71e91a9a34a469e00f801308fe0f028d2c1250a3d3df671a8dcb00b23df428a812d1c594296051805d00b2007c8608105820a1aca425d0a50756212a7bece351b963df41f6805f0a2a46927bece351b9614547be51a5825a3e127bec3e9097646940968f7ca34b007c00983c0a347312433a50558b4e0b826e5cdcb1bb3017c75f4dcf8a2a140a6e5c3e90146025c6e583ef1d823b0c28a84549b9b007c00984bb0781372e02c8dd900b6372c6e79055234637340998dd7091e145c42c51a380b2376402d81a721c704e428a8e3480131bbc870902321c6002407f50558a0e38d27e9c5250af214fa79cc52d0a951f1e3e38e1099b333643254f09853200122b5c6b905c9159e2b585c30acd3bd67c683ef1f0d39467bf83ed1f0d38d61f4919e9c4b017c7c34c6d812e31b26f0c4df02b1312e2f18dac9117007c0098585078521d6051801f08250dc6050809f06e20d82427c76710771ae416f483583e62ffa418cc4b01d120a682a8474904f16142a4480d86720b141c348098bee0c6430448038b1218c23ffc45908dd1eae02f805d00b2382c78482311e710d163d583448fdf08ac1168e248f6f44dc16f47b380be016472885551c850d161a28fcf0f66016c77747b390d2123c02f8fc28f57028c04f85028c0b016c02c8de105d238d224ccf551f8615547e943458936131c26087ef063a181418d812d02661eac3d9880f068a1edc434434589320d123dbc5f300be01743d885690a4221543fb88811116177422c82cf0f6d1ece2a98345042620243ff87b310051fbe04f80a30a061fbc30485f510d220341e88884901b131c42047ef80be3e123e3c22b1c4d1ede2bc86111fed1e2631884eb07811ca602e80590e4f3bd46fa46c786660e0a24bc4e50c610f3e117822d1e2d0d1602e8059068a20ec43a884f10be203422c85f30a161c9c39487030e1e11bc24b83ed1c210d1602f805d00b61edc41988590f12200c41387e50be20b3c7798ed11e9a3a8c28581ad0352033c1e787290dda1b1c1a282ea8f6f1edc41a88310f671ecc28547b780be01741e88f4c8f67116439387290d721c0c387846f20ba0e943fe87df059e0b7c0f581f303da20e43e3872f8b12154224cc875109e203441487ef059e142c39387290e5e1ae438786e705be08ac1b4885f08b217cc17484988f63017c02e91a08f57017c02e87b10f5e1eac3d684590a161c9c39487030e1e40c482e83ad0f6e1ecc8d0c52d0ad13d9e02f80591c5608bc7b347118bde1c4482e519f8146025c22a51018c5244028cec5cf0ba607a28cdc38b07d60f5a10bc1d10536085a8ccc4eb09013bd677a822f1de5) (q (ReplayFast.packedGroup 6 0x1740b181b1195e1a24129864d00ca385460d8675045e08c4764467587da0fa402d8dcd1da5181602d8059009e378a27ac45b08dd0f7622d8724809f13d46c4804e879b427428843c989b60562027c875009d08ee28c8630809f03a427a867507920f743348133000a033c02e8059009e0f343bd8429071e08ec7048def1c3e38c41468187016e45f211dc0cf00ba016402780370476379c6f58ded051a063465582e90c7a19bc6df86351c1607446f491591bc908ee01b80cf00ba01640278187047638747018cab05d20a64337863d0c6a382c05781d11c2637048ac8df68477061c06783e90146025c02e8059009e02dc3028e0706ce0a3c342823b0365181605b8187019e028c04f804f051a18f43d684951b9e18123bdc0591c950f3607484f50cea0f241ee866902660014067805d00b2013c00e877b1be6383471d8e23030e0e2c01b80b7051a0f3484586351c16074470b8dfb207a094c1378cc31b8d1dee33480e909ea19d41ee800508521dec1e48133019e0fa4051809700ba016422a851509761e947048e1f1c7a0a3424a8def0f5b061c05b86ec8f4b18b4317809f0036004c00e884b1b0a0ca426f81570b9e0cf43c5c1ff0a9d1dee33484f50cea0fa4051809708aa1dec28c84bb0f1618c402c8dd51c7d1e2e02c85e3109630723c3c5e50bc213223bdc0a1013e440c04a43c98146016400f80750792430435943c98ef60fa4051809700b2115425d83c90f0e0ea460e477b80e201646e443cd8cde0f348ab46858d121a1485f872d079b0f3407f43dd8cea13d41ee86688b3b058c183c0af060d0f761f480a3012e1dec02c8c310b3a429464290a500b230c470a809f00360cf41ee467589ea362433a80e907da13d433481331df91dee28c84548ceb03a41f6800509ea0fa4051809708aa02cc067801f0026141c28a84bb0cea0f040c380cf0f1642fc34481b102c63a0233ac507030e02cc0068097002619d43bd878b87ce3ed233ac3c50ce91dee85f86890ef606c2392c70308dd13de3d6878b01c61e9227ac00501ba016c02c8139000a38d428b850701d213d406784f701d20fbc7e744f7831e10bc24a83e70cee1c9427b44f589ea03a4247886899f3171482244f5800a037402d8059027203a400283e90146025c27a845498db0dbc288872b0dc913d6067809f00b2006c28385171c9a063c217849507ce19dc0e1872509ea1ece26581588f571b2c31846878dae18c233ac88b0146025c0098455219e391431846698cea0fa4051809719f2016400280dd00b604f21f3c18f092a03fa074c0e90cd20fa43d940e9800a016c074805901ba04f2074c66901d2001402f86871ede31b43d58669000a03a46e180b501ba0fa4051809700be01740278df11e9a3eec14683e70c96425c6e28fc29be3007c0098e9309fd37160c790c89b87017c02d8ee898ef096c03d4c6d826619a23d5c66901d2017c1f487b30f191e6e1d6849f1f511a1e3d586870f351eae1f487b307d2017c445878c8f37017c02c86a901ba0fa40518097003e004c099878d08aa31dc1e083c30a36120c2e7854b04e2306a3c0c18d1e111a1e02f8d988cd319a402f8efe8ceb001406e805b00b204da334c669030e016c02f818b1dce001402c80dd21c519a61f480a3012e115407480051b8a1a2434386690c9a02cc016805f00b21aa402e805b0cea3b3469080cf0f020f247a546758166017c02c86a901ba016c33a879102720f2628c83c88f23017c009801d197e3412343c00501ba016c02c8687197631b409c849b097613143c887930f3617ac2fe876d0dee0ea41f9468781d20014059802d0d12193403286872116017c02c86a90c5a18a43178df11986094c7128e151836370c3d586751e31306e0098c1a9c2b028404b8379059537c602f8e849b8b141c07480b3036231b602f80050cd2058c742466982c231b2074c05f00b21aa4002805b184238ac6ee80cf1c8203a472186691be2061c07f90bf0d1238d428c8e15015e371270ac5190a0e016402f805b1bba061c61086a90362058c6e2c3c91b89382e03981d50c6919a602f805901d204cc72140e980b2017c1f4801f002603a4234846d078238e2074c05900be016c24d80dd013e006c74f80e91b8a05640b7813881d300cc02c805f00b63774067805d1c16028404f801b02b2057c0b080e90cd219ac3368659195603fc719808d030e0cbc03d8df11c2a094c12b90cd1c413a7e24d8d7d10893a4e6be83c09c8b007c00984e70781390671a805900be3084354800501ba0fa4051801f0026391428c84bb07820f2471c8dc5082610747204e459c8a016402d81389c8b016402f805b1bba145c28e8e45091a390a748c5cf090d372e2cd8566800b372c02c80051c5d37562c2884b87d2212a002cdcb1baa0012728c09f003641c26ecc05b00b2378a6eac059025a376a6e9c2e90101312662480649b9737546e58dd31bb1372e6e5805f1ca1377e2c2917e9baf1db43014dd587da372c002805f1ca204b475d4dd3825a00126e5c0051b130fa46e68e349b0b027c00d815f10bf0cdc0ac47c18d820b923d9c51d233d001600283e9003e006c0098e3509d2139c1e087c101f21eca3e5c5eb0bf91f0600d801301f2017c02c87c11baa0fc475a47c187de0fac6e947b380be01646eb8ebd07da3ae2004c1ab0a21) (ReplayFast.packedGroup 6 0x8e46a58e39123638e42ef80e3075e15fc23a87070e121cdc3be85a91daa150a6a5cbef0472244c30885df01c615ec6a547f394d6177c11c814d08121fcc71c8d6f17ee450425084ad089e2d526b7ce391236038c6b78bf69b03360423a4d6fa23217f43b386b91c3a44fa3f9ca6b047205342048d6f09c2384c24d851f019210d422787f31c41384e72c86110bbe4144071891111ee15ec70950518c22177c8be8bb90af611648724d6f9cb2177c11c8d6f2282413e8288bd89cb32fb45db8e59121d35be11c8d6f01c6413c8bec6110bbe45f26b7c9070af635ba8bed1190af6345a8abc3af0ffd14ce30c82d50a6529ae204823914d6177454b8e17152145561cc843d0825450625584a1175e385c5d6504fa09e2fda89fc7030bbe11c423780e322060ebc48751038c2244062bd8750a1d7178c69b50e3802600748a050d58c2214942bc90cfa03e14fa866c2cf109d432630885250af24632863c4a5174d42de2b585fca14f179469bc6191a6d429605383608c0f120424183930c0d42766db8de4a1370e4c2608480a12f17642ed8a8e9a6712bc2538bae907f0d0c699483d800a210241cc005107d1fce3f9883d1c2e001441c483d800a20f23f9c5d90bbe1fca6f9c5eb1be5422e010802304a202a420c4fd1814a029c7e84d518e32354283fc0c500dd41968aa85fca0ab12945bc4ce58af23392828c49d1771413e2ef8e1717e141262d982dea07b06d4055503b8c2a405e2ef90eaa0131c2439c4ff587420e4c2a441e783ce07642a54fd184a2009420c4fbf894212b45aa4fb1895612b45b04fab89422eba60ac2cf182a44d27d4c3a50a913df61878f698336035c0ac4e1f8bfa1d9c35c87031c3d3586884847099df33bc71a4d4b9ac21d6c2d78d4a9ecf0d048284d6f8c22177c70b87511ac224443b385a31add3d0e3b386029e831d443ad8767208641542ff4f198a5a3b9a784c1ab02d538ee71d84709deb36042394ee78bea158a772c6b705bd3b564d881f317dd3b4e2938d60968712942578b428ad715ac3b34eb981c63ae2764c45b19c241242374ebd809a081275cc1ab226a41fc1b74ccb86de332c2ff4e5988b2396275ac01904093a9e2db863081a7034c09f4ea5864e413c5ff4ea187a2155a74fc5eb14f13a4e07190189d030eb48184e5981c6355e2f58d569c9b1c2c36091349a6734cc3004e4583fa153a721d04305c139062ec85dd14d938fe0c980aa9ac318446b047df800a1f7a71ec0e308ea38ee88482e494d729a45358e398bb6385a71ac1ab02c92d1e5bc84a3168d38ce22c804e9c6301bc09b4e2b8952127452a4e258556167a5abc4a9095612745ab4e2383260732710c24302a602aa70bc6110af2385a70fc4711c3b16cc1704e178a4a35826dcc5dd01c636e270ad1110c05384e2f58d169c1717b451f4a95951e15e454a4e0983563622521c6150c22290a703c4ab093a29da701c31f1ad137ee25484ab14bd37de3088a969be7129468b4df183560f32692ce510c6131260598c48995f176469243c5815e32ba05bc0b7078937be31291009bdb01548634deb816606c233fc5830cfd212e2bc884a8f1b01547054217842e1e326f4c1c3202d0f6e21883da9bcf0a8c85b4cc38066330a3b9c2970ee51dae015876a914b139c89f41e183c2229226dc19f09b50f260cf83c89bcb15e48534c0f834a303a638c19918e1325e05d8c968883014c2204757817a1d5a6ecc6170c320574011815b014e10640ce809489b3067c26c4dd580764642658c19f1961373e1538ff49b83020c0238dc09b9b1054209845f0726121a6d2c0170032092c05484128fc31f846d285770c22177c03a80710fe1371e00c8dc5886a104a6d2c57700ea01c40398da50b0a21f40fb82670d561bfc2104dc380e60c9a6e0c019008635cc20b4dbf81e6121a6d2c5870fa9362630e868302cd3616309887290c701d44318fdd10dd34660fb8266995b03741724c7783ae08823f8c7610dfa10823f5c2d506191f9e268845d0fcd1f86315857700ea01c42c287f10fda34643a686ff0e3e108c1d587e118ee1fac65687e91fba1f9a656c62b0aee1fc42c287ed1a321d3437f807500e2108c1d587e1075e1f8c1d287490ed2117c240849b097a1fd43e587e6983712dc60d4cab83de1e9a63bc075074a0ebc3f184b70902115c22f84d10fd1306e22f900e915307bc2c0902a8e2b0a84113400b8e661a5a003c021002a0812000c0070002002c38a48a585e6089244ad09b00cd034e0698140912702fc0434859809203e2425c3af214d212627384828f5b17bc2f58bf48f4b17e4296856289b3036c26c428181720a023bdc8a9075e2292392c19f200d1a162ea83970a6a009a280c1df2075136e21f84db0a0119d633a8685114607cc454468583da07bc45a46759126226c0fb88948cd313a46d243098ace158c184810c8c9b0a8411146058afe14f2074c0e91092129442240e98956128442c404f859e3fda002c005009e03a402d8dd907de3baa002c0051c690f160b18c76800b013c33480e9000a0fa430283ed078a18b432643c5878a146402d80590cce18c44458ee4878b016c1e28cac8c9b145428e805b0c9a19d40c58eee8ceb016c763464d8a3a016c76383ed07d2193404b805b0026433c6e68e588c9b02cc314802d0a32141c02d80590cce))))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c3518dcd2192126c84750c98af6138c22f8481074a461a847cfe320d307dc50f4dcd9c6a270e06e89b9886a3732351c45f09c6102435191df142d1a8e22f84e30356342471a836f01ba120c24d8fe304b6289a2c8c591029a22f22c8d1d706d6117c271832122fa176430884090c0e1d6c3be87690e6a1a0437f91e11372342471a89c301ba432471c8483090e373414b849b074a109c8348de50b221a8c84749b9a3be26e2303c4350826009400f80190976181a8f0c9c123bf01e48eec42302d2476e1d280dd090d270e03c89c2a3b3161c8ea51d78b0e0dac8eac4e3214d474e2bd86110bbe1df43408e3501ba120c24d8df0a3a312fc24151cf81ba35f2342c5f90d094736271845f2397013402484868f1716143c54d918bbe36428e4c5e10c320b542fb85d4a38f0c5c3f546438c8617fa8e2c77d0e3e3f745bf51c388ba2df28e0c5810ea145468a88738975311645d4492583ee07cc49251bf82f60a128ded01f230d19062ee8bd1152e28bc5fb8be50c2616040fb84ab0c8146c636091b0a37715fc1d790cca373244c8c788aea36f116c86651b5859e1d746a451b3875e35da8d8c5a705bd46be2508bb2a35b13c45dd51a98afe1d428cfc07902d5463e0fb90d486d70dac6c1477b8b6e16ec2b1436b8ef62e7c0a6877b06d623ca61bc5df22d1260e0f6898286d730dc3bd836b0c22177c2bb8409231e1fc603c87f0a31f161c5014c3794de1dee1b58409029a463c48d85850b0e15dc5f78c37145e038c3bd4c379bee30da8c7c4090c22463c6dc919ea34f131c306510fa21e11d28cfc36b0b0a0534489918f06d615dc03c86110bba464620487f0a31f0dac8c791910b0e15dc8cf51a585aa1f4c1a585f706321404186519f8c2217743b087371096464e0f98930a32316142c38a26a1af005c6014da58c2236e226ec5f90c321f4c26e8da521ae14cc013518fa31e0dac2c389caa31f10241b585850c2236e4548518d859e17c431d517d8af215f44e15055a0aa2e228a0d13705c939367269018a1bf11646b0cd6122692d4625084ad16a143362ee90de9dab0cdc6114601a19a1802427c2cf109e17f26b7c5010fd5352e211917b0a851dee03c8ed4884317a42ff436b829a1dec479877b173e0dac7d5877b06d610246a585df0841352e2bd8611137a29a403c85db0fe11086308857b0efa1bfc501807908411dee0a68d6f12360dac7d5836b029a35bc3bd8611081236e4489477b8af61774204877b1a9544fe3db884aa23307dc871c2cf05bd385e2368de49b730ebc2bd85dd0efa1d6c70b86ff0e6a108c12c884a9adf0dac7d5836b1ade36e470f80e3081228bc03c8bef1dab17740fb83af17aa108c17186fd0b5a1d821cfc39f23251f063e0861c9b7310246fb8fab186d35be1b58fab1ade0dac76a86110af601e46dc4ed58af6102476a8a26a16f12842558baca0a307dc1724d6f86d635bc7d5cdc50f17009400c878a9a9718446a54ed58c2217743be86ff075e107a712c0cb059536466c8861c9c3f15fc2c18a229c27072c28f4d8984960a7c7124c378bba271c5468583075e01e461b478b87420e4c3c54d57938e160c03c8d889a7712ac3f9c0e31c3d0dae19a861906d6135c611436d83561dfa1b5c36b173e05341b588f3029a0dac19a87f3216e29bc58e85df0c220cd4204836d1daa16fc19883410af61df47f086ff05660a0c03b842086db177c308833506da0b342bd861d0dce1b0416f81eb04fe0acc1b781ab171d0db62ef86110af618741b68b8e90670acc13f43cd8956387a1b5c7f3029a0f341b5891b029a0cd48a08d3b02a62a5c071883317ed34ee5f18a8701c63eac70f436b879a0cd40a687f3216e10246ab88db0c22177419a890d09c23b542df85e3066215ec1a0877d0ec21bfc39b836b12220ebc828436b8bba1874373913f1a760daa6abc611066a1fcc6ab8ed50bc6054c6b7857b1b7201dc14190e31c2520ce70f84a1095a10d42278453106602aa70fd1191c3d384e21a8d3c9aaf0f345458be701c618442ee857b0c3a1b0417085b31aae2eca6a2c4a114e50f360a687f3079a246c0a68335216e2cfc5fb83351c250f3619a87f3029a42dc1e68d44a283026c05482bf08260a0c00c8082a16f0b14769c27f0f0a0a0a6a2c91d0c2212ac45e857b14d617ac47f43cd8c221fcc2ee83cd1a8a293c2bd80e30efa1c2480c8b249a8b18446a243cd8c22177419a81ab079a2a64071857b0c3a1a0c360836d02d60b3403b8ed305c50f3625581ab0c2217742bd83cc86db1a0c37381ab066a0cc41a08d0906da01dc15982829c2712ac7098a969da707ac1424d4594a2038c6a24e139da60acc70990b69adf102430885dd15220ebc6b7513f8bba38526a2c57b1a894146425842303d601dc1424e1383d609fa3f9c7f3048a4144709826b0a960e846e24ed381c612ac88c8ed2a16f038c88c90b6a0a341440118dc4a0a314b42a5854903fa0e4c81084129dab138469b4ed3895606ac8324e5983e640aa710c31706fd384e2cf84350c7135be2bf8d4b8efa1bfc20f4bd58d7e1b04384861d0b5611ca3f9c23908121fcc5ca8e39173d29ae2ef8d168fe729ac2ef8239029a0cd430c84090fe6308c2708d4b093621845ea8e39177e12745f24bd597aa35bc5db849d17ad35be2bd8ed297ab2f5424e8bb49a97) (ReplayFast.packedGroup 6 0x17a45e6852d23f948366e68a6aa41707648575209a1922e1a903d1ed21922e042ef8d29174547168e29209240d47f68fe82dea41346dc22d86130bbe1df438f8bfb1fd62efa694c5eb1a51481e30985df23d21df438f91f117c948162c28f38a407177c900c61323a5471690090c923ea184c2ef8b9f081a4712900d0c9171d47fe22d840d09520ea4237841f0dfa1c1a8fec1eb0a9935362f68d4ca3f70e948fcc5850aa147de2c1857b13ad35366a684f4a3eb160c2bd89fe938f15ec2c189c6a3e733842068a96a3e3116c7f551ef802e00941e051ed8c2618445e243dd87ba426a8f5c5a5219942262f1852d211137363088dcc9a47348c36082df0b5a169c68b509b8af6426a8f4c57b0b06286a8f3c3a916c9460e8c182dea3cb184c3088b829bf717b42f48ab6971b07b48b44b57859e17b41754b5196a2297c54484a914d92d465a88dfb095e294a5a8ca59095a299a5a2c45921992d0e5a28b571686479216ec2dd0661091e00e81e9048e02aa5a2cb4516a2479a5a2cb77171a129c5a251e796c6127c5d851e596fa128c5a651e38bda17a456d51e1894a295253ec6130c2229f28efca8109e229e2543ca7b1fd62a1a70ac5d91c290b7616d82dd004d47760df8183017204e28edc299042941362ef904c979f184c3088bcea3af10346a851d58c2618445644d238ee2348a8e9c777208e3faa8e3c393082546e62f1861905b614c42ea51b78af6160c51751918c261ddc8238bfaa2fb12942578b589aa313c46a88fdca28315ec2c18a2ca19313ac6d6c3370bc618646d650a789d603cc25f8488a137160c509508f859a0b7a80dc58518453f8e1a591c69f5707b416f44458ad21594222902699df0d042fb82d5066e33ba6e6c61317a137060f690e29adf17b45354d578c2646da684c6df06dd05ae0d58caf02d533be19885011f552ce63e9834b1add2c8e12d82e4951b17ac53549d993b216842d6914c91733fcc3b385b11075181e2d387b6881310246c1456b8ad6180a204c36b09c6102422f860688130dac20488b9149b1304503c31d0c1922e61b585e509c6102454a814d09ba281c5918a4d11722a1c5468df70356176c6ab4b239c3e2f9448d85df167e28bc5f781f713862c8c71a49c381ba13046be440986d6138c22f814d09ba179420489c3231615dc2c38585167222e44e390971bee373259cc14d12361794271918b0b0a161c2bb845f0812177c5178bef00f207dc59c80dd090e0e942118d4b0dfa16a43b04b398bbe05a4591c67d0d06410c30e85ad05c5270e26e89c3152d2a562c38d36940f161468449c389ba0dac503858717ee0cd4271845f02aa05342f2861917ca270c24d84a51afa12040258393082602748108dc1048a0a14141901b056623ec59185e70b21270e48d8be5167e138c4e18e3519de2a5433e4a0789ba2fdc1b584dd029a281c70f8be51672126c2528d7d01ba23ec6578e3502d201e44f44caf8bbe19f434190430c3a16b41704b3986d613740a68a0717ca246c70f8b3f195e2ce45174b55894a12bc5aa44dd9b060dac22f84e309ba426c6e24fab86361faa721c2a10b3d38267ee8bc08a6b17e429a85d4999707dc0f9892e962313ac6df49d98bb22c4226ec4dd1b051fc62f485eb17791c8e2ec8d168b2306ac66544dd8c220dac2f2840908be138c0a68591231615dc2c3858509ba1c8c84b88bb1b9a2722391c4dd06d6117c27185910bca462c2c285870aee053430884090bbe1c8c456891103ee14943ad8e390fe208e416787d3118d1c8e2ef84dd06d6117c27185910bca462c2c385770c22102439185251c121d6c71c82390fa62764167892f03e61fc2704c36b0b22138c2f2918b0aee177c2048e428fe3410c39a82e323b6150a391c5df09c617948c585850b0e15dc3088a2500f2464226ec14d09ba22f426e859106d6138c2f2918b081217642c385770c221fc44e544dd8b220dac26e84e30bca462c2c28587029a17648dc44dd8b220dac2ec845f09c617948c5858510ea161c2bb81550c2210247048fab09ba14942ec84091c86276c2f6872312613eae2f2918b0b0e15dc2ec86110eb61da472184211455390e30887f09c13373451349eb8726012c1e1459186d6138c4f585909a1334dc2c28faa967301e46844b1194d61d6c54ac5a71c85281e2c28fab0b0a47524f5c5851f5616148534591940e15e41b5814d23ae117c2718591152a177c30889eb115a07dc3ad87351bca0e941d58481097e239a4f5c36b08be138c0a68a070a4a15e48eb8591152a102459c89eb00f207dc6a583a50756120425f8b1096730dac22f84e3029a181c50385250af2475c2c88a9508122ce450e81f700f2352c1d283ab090212fc5b14b3988be138c8e94a0786d605348eb845f09c6164454a85df0c2228942be8b391222181c5038bd8952b184484b8a95139222ec52786071512281e03c8e0893e727cc2538a0693cf129c5d6492583da2672351d1411bc916461b5814d23ae164435185d90af618443ad87350ed2410c489892509364322492cfe303ee22ba351d1d70b2210241b5861108be138c2bd86070d46279c29285d90eb61cd48478481074a24946f2508f8bb21d6c39a84bf230a2c4a4f3c5d913ce37363be80790d021bfc8ee46a38af617641b584e30c221d6c3be875120861da439a86810dfe)) (q (ReplayFast.packedGroup 6 0x3db67b68e37045e3d2291dcde3092a391a7bac9951366385c4cd40819ca63bbc7818f7501023d5291cc2af044548de8c8859f0d931b2404a523588aa10ec2cf5233878214bc2a552318af62c223c4c0470f112e8e23784f508b22e8a8ffc57b23fd3816118822b1c091e2619e85850bc6152c2e4852f0f1121c643c887109e221a2917c855093a21a2916ce2f1ed608bc7a34e2b9c56298c2518a52a45713ac7f2802701de120a914c10b02713cde1d48a609c373cdc1e78e1a8003015c000522789d2308a912c4eb090604cc0c15221837e01ba81ec1bf2079485e4bc8989093e264a90ac4e509bd2a6e16882cf1535484e02d8f7b1e8e3b6c174880ea4070f447c24bdf9342084c5ef51f380b6027c1af830aa3a717ac4ca51c38fe217fa8dac5e9177946462748630a31f06848b4c4c902710a9619e814502f602ac152828298c70d346314fbf96e2129c5df4db99f7e2d2c2538b7a93f718dc0a689fb038618dc274851f028a11342824361813602641b04d878b8a34c24fdc637097627ea674c44d19d115c6292857097870a8c1b04b758c222e7a5a2cd870e152816262886093f748440a689fb140a484c5cf4a059b9a2e9c5a28b8293f705346e69211140a2dd490b85db13f6298c0fb861d24021b048244b7588ba18dc90b8db8940b48445e18b75140a48545384bc3942a2e1c54083af08b207dc5e14db9940636e47f5871b0e6a37941d5844f169d426e8f98776a0db48841344ff1898a41b2596c7090ffd190622d91c28c6f190431b8bdb0c6e19045f786410c6e3fc459686110c8218dc828cdf317753fc62be8a269be717646f94b2d8c6e19045968bf0951b176c8b446418c822a345f246078c0e14fa546c14d245219063209051151a12945df46418af22a3424d909b0bb61904275861301e6120c22b91d2951b46d48c8909b20a218dc5464e1f8b02463a546c6131fe2282c70f8a8c9fe3176c2c08ff0a36b464484d90510af2184c8da8579234946d65468a0ea34b176c7f85191952e426c2bc85db232229e26ebcdd70a7d426e0a6909b234a41446e68bab094a2a328d2c14d15011ede3db8de4a31f176c0fb875b224b1cd482182e505be03742d89225090d41468288b2d0c2628b42ed8777208e2fec5e05051965a05345e94e17894a33ca6dcc1ef131519066dc85d9165a05346e69051095619042bc861d0ec21b0439b9217142a385c54050518bb2280c5cf918f14dd36e659686371b722fc27f1c5011fc536e65968a31165a2fdc5969051029a36e45e94a2d8b0215e45165051965a2e8270bc5db0b0207dc8288e171a453fc60fb8d229baf1cdc6eb4d1f9a3e180a6d2c5ed2369347e7f8912499df442423945b58be60b3c2da484ba012212a20fcd1f083d2f0e8a8884a965b18dc6d2922b17ae285c308857d165a46945668a830bbe0b3c3ad90431f562672596cda50c6e48ac5eb8a170afa18445968bc31506177c4ce82b519de3f825e1d22b1b4a18dc50b8bd70afa489c5e18a83175a11749015227a456369431b8acd245a2e242759226a45b48ac6d28637142e2f5c2be86110bba1d6c8218a83124a438a915cda524562f926dcc6111b7148ae0a68da5245315e430885db178e2ecc22e91d2a44f117c911519383ee464a3aac2cf0be61d528e2c6f90e71464e8c989caa29f12748ab50e9863a43a26d2c14d0c6e36945e58bef17762a4422e84f10bbe3ff26d2c637029a489c90885db1b9a1ddc8238da5145e453c5074da58bb637343b087370eee411c30e86c1238a10346d28fdd16fe29e40fb90e31bca2b1c1d585f720d62d6282fc5f520bd489e31b9211029a176c6e68bd1142a2a040fb861d0ec21b0439b90e3109637945658b87075617dc8358b5c9b7310346dc5225874a150a911c0f30982120a90fc1f3243d46f630891bca4431ab439d521fa1c644dc892521d8c261844509400b801608da90dc6130c222f222acc2130ab11c7638e8570a43311cc8049186a2d307dc8b45217881a0ebc7644b45875e2d1290ac1f72419484e1d78d56a42315ec70f520f873a082286ac5db21a9483630885dd203e212a904c2af23291a7e2a4804d03fd18de19b869f09ca186480d863699e717ac67950c9814e1152543c3d11f811a7e34f8a87152d1a7e34f8a8715011a7e90490c9150e299c2ee845b0d3d482654390c914de2a1c2ee845b23be3ff28f9d047099d38ce2638a06950f18dc19b8619150e139480d4a878c6e43242c28a870bea21846ef8f39098e01346ae91b903fd2a1e31b91f31b9a2a1c2ef90c920c215ec3be871f23e22f345c38acb1756149c2f88e32a3e32fec8f88b7ea40f152c2a491fd809a41d683a83c0a3e72a1c6e685df236e1df438f8bd1238b2fec5df4b8183d60e942a84a87829a47b42ef90c923d21df438f8be5150e47c45e34a8797023fac22e8b768c6f2a1c31b4dad8c222fda543c4e51b5929f621f841294cb0ea48184637a19218dc72089c7150e29fc8648a6514fa34a45384a87a19218dc72089c714de29f43be871f23e51a7e4e38a7d0efa1c7c54346378c6e1a7c5e94e09855e088268bc2cf20991a7e2ef8bcf22821df438f8bf717ce10347044637a38a345a11fc1d30c6e1a7c11f4d17a136481c90484ab2136177c6e691fd0b4a345a8fed09b0956177c6e6875b208643341d2920d0b4e) (ReplayFast.packedGroup 6 0x323e1288c7b813631ea354c585050a0a1c2a782ff857e14c412842b98572161417f852f0a910bfe36c80f1063e0ae427485850aa207f40fd84c91e9e1d4c0bb817124c10ae627484e50db20cf40c0858505fe2d0c6478025227207ac15c8f4285ff03c427484e50db20cf40c085850bc60bfc1e081fd00822d0c14290d90992427c2fe87671eea1c0c354509f8f5a46d27bacf751cdf3cc4727822d1ea50bfe274817702e241cc17f4d8788de13d422c857b174d323e19e85850782005c0fe913898ff03cc0e184bb0a3e136424147b18f623f9236cc6d91bbe39bc1da85851e7201342968c8f18fe07fc0eb849b1b0e1112737d09f0db3441c2f185851cde422c0788a310b061b62883c5d90bc61614737908b236e2c2488891c284cb08f41324f1380de04e2647c0f10bc61614789908b236e2c2470a86d9968228c44d98a9916161b6415a81ed191e491a845c619066e46427adc0f322e53d6612a83689e2718dc58491b71eb23c4c5184f59a36e18dc5848e149e2726cc54c8b0b0bbe44ca584c6150c222c22788c6130c2a2bea73bc5850a9539b67ac8e6d1e2139be84585851e9d399e7338f5b1cee096478d4e679cce095412d8e6e9ccf399c12b8f12a1930d0c51f50bba27a18c2851c78b0825198e0548662a13f161484f4c7f89d613a463f85851e9e427e6ef91fd1e71422e07887589fa301049104f71813243227a7d2351e6f465c2cf4e49a32e48d26cec04d0a91322e05290a298ff03c42748759819631fa34fd1971915198e04e82ca81e306042c285e3067603c427481c72322060c3319107081503c619d81810b0a178c07884eb231618c430b869f058a42c414180950d97422c7e8815e8d3f161427581c10cc7178c19d86310b92462c3c686630a9d03c619d81810b0a178c36580f1231618c434f82c5216207041c1469f8382198e19d818321821d620edc5d103b61a7a078c1c10d9606046ce80f106761614162828303f6198a0cdc19d02bd03c63658585033603c40ff80250a620f042a44e05847a3a920cdc4e51b3a1b2c66a815f0132183c0cd916899ab008466a4d9d867606042c28637058a0a0c197838299ef3d3c724822f1ee11b2e19d81810b0a178c365918b0c6217242a781c10f1b39440c190c101aa441c02580950eaf0e4c013468f97421a3c5f346cb8d961e342c28f39232e13942a89235205e0b043ab85968f1b1b2c27285850aa2167c81780cb08aa1d5e053815e8d9716140c0833b0d2618da358c0cf01fd1a4e16282868d1f2fdc5b991ff17a5060634781810bc616140bd918a83031a3c2f185850676060427586310c2e1a4c6c180951baa1ac41ba86d68d631a3c2f18585067613ac31880950b92153c02386b1101a1d5c04246b18d1e178c2c2833b09d618c46ea809506e633dc34a46938d1e178c2c2833b030213ac31886b1038e1a4c3c687570d951e3634785e30b0a0cec27586310b9217042e58373217603cc2c28487076a11142cf844d21851b2e022880d01091ac634785e30b0a0cec0c084eb0c62375436b869306e601142c290c103fe01f491a46938bc6161419d84eb0c620a2e30b8d8301290606347833b0b0a0604145817f23f2011c1e08025247e0b1413f8663a1a20e0a145c5850676178c31885c90a9e367492d41818d1e0cec2c285e3030213a48c8828b0b9215220c0c0450d1e16140c083c1004a07fc03e82c524690a2e92e923e83031a3c19d8dd50b0a178c14581810c621b5c0968b430d950a2e347833b1baa0a2c0bf902100fa0b141c18c7b101a0c5c8c7836285731ae438182b917fe381479b8a6e85732bc457d831315d50a2e8ac804506760d942c285e30c62185c34c86d70d26198c01b90c103fe094c1628d830d2a0254359828b21760dd41c6867321de427c15c80cd0f1a1ac2860c0250042185c0af909f014e430404a5021808a42e26dfcfe51b7d1ad6922831e8d1f1ad4347925f00fe01f430c85850bc60cdc8c885490a5e14c40a49020a4c3386c09c805b004d497e30c85850bc60cdc8c886369c83177c7205255861a49160908314a3cf0ab411150c38562165a3c4c315063d1b669228a308d932c2c1a18ade8d1f497c022868f21711aa65e38b8f23ce13d2347c6b51bbe37542c285e304a60cf492a878909d246442e486170a9e105c13782730d921acc04a86930d2a1b641ad90c305160f8c2b782e70ce61aa40ea87730d1e09023c4c07d0d6a16143c48550a043408422a525f8d6a47e25d4c64117522e1292ac5850a5e1ad42a442ff8c320c7c16a84c9072e0bfc09c478984e648d235ac0470b0a178c3c48f3924aa13a491f807d03f609cc13c925d0b3e394435a83b50b2a009c0a180aaa4bb36742f1827924b740bc92cd09f0129495e12991b70ea1495691f87890b0a3ce403e81fb249e164c22a52538bf2494616c85d4a49f115405484370ace1e94110524d8ede1cac288524b8af62e7a783c58304d125a64ac8969068625c2702ca6f09ea2a026fcc1ed1d490f3e7028df9079e3c1a924c1ed0465491e0f68bfea48b2fdc11e8b0aa48737dc3a842d985ae0b62920c05d014247ca364c6c90c611e263c4923f808e42e270dc1090271287e50f8a1509e2283a702ce051c351e263c4923d886a471a16cc2d9004d48de21c84548f131e24139807d067a16142f192372469))) (q (q (ReplayFast.packedGroup 6 0x12444348879094a49343e540a3812e1fdc394834501451246822888e868b21a41a280dd10f2017402d80f30f3e411444785eb229a1f2c16682cf0ee2203c3738317062a3d9c416434590f2017c02d84a5111e0d14092848d0916142476240a38e5221a404b887900b6016405184a5111e41bc0799013027d028e43480a3013e140c44084908e5321a43fb80dd10f2006c009922f10aa03e480c870b0e121b043b78869222620843e5888f068a0534438449180be016c76c8f8b091e3e1204bc5c5110a025c6848879245e1f6204bc4910fb2126c02d8059202604e4248901310f222141a288710fb214242db80a1013e025c00d801301f2138c0ab8a9505961ca43dd488590f21f646f1888e90eb126c69880e88fb31f6443a8345111d21d643488750fb2223a440c05f00b63e0c24a8ed690eb17dc2fa880f000a2104263888500ba016c8008ece8fb3220443887f710f221d427185e70bfa1d9c35c87d91a76215243ac87511011f663cf87d90f7521d62e284ef10e922064ec88788fb316dc0a684e510422ffc92381f30fb2220419e85891a4934c62758d30892321e481e84911bc712944344491892221e481e89d98bce40e2427c0e3226914ee1688324892321a4427849110f240f425288710fee17642f385c30b8a00143e588410ece1ae438189d9104218541688bff22261d740f580dd1bc61e7c27290eb10aa1ffc69483a50a76441e2bb854f110143ae24383b7110215fc6f949d9a07a21e425287cb0ece1c0c002884110e21fdc2db814d0f3e378c80c89d910aa15dc854c4e32315378e06e80e321522152427c7f710f240f42f38869094a1f2c3b286c321d60c5c40787bb059e0bbc427805b00b208b46f150eb90d240f443c84a50f961d9c381800510821fdc02d8ed7218312fc43c805b00b2215480c80dd01c604dc0e0879ea15312fc6be509785a60baa81ec88f1c6620f2767cecf0f7521d643a84dea003017c02e8495091a22143dd82131e953ffe1db88268007000c07f4dcb897e372a7e8c61505a218ea7d8c2d306860baa7a1c587058a167a748c7670e061ffa709ce910a9d372e1db8b229b7f16146c0c3b722fd15862b09238816f00cc05b45718af215c2684c4eb2445330e2bc9186991f02bc66142b98b120ae2591c4e3200120e62ef90968ffb186486047df8bee0c6c8af404f8bbe013a3bac29d0ee918f6029863c8f6302cc8d147aba11618da130c7ab04bf186c12f82611a111eae3a8875b0dbe410c591836e8f4b176c8e0478d8bba360215ec2c3057a02aa3abc04b07811b66064910a8d5312ec424468f8976384a343cfb1169612bc5c546858fa60d2c13583828abf085c727453385f217521eecbbf17ca13c45e84085817202121bbc52f076a1522183d2330aa10c0e1bb809485ff17442e1830e854b062418341bf8abe17520c0c33b038e32ea078c76707ba47d200fc01f05fe377c1da84eb0db20cf40c085850bc60a94181818101e21b6419e801f05fe377c1de85851e7207ec29982a5076a14b427585e301e6060c7e886d7037e49042fc8fe524a106fe17f8ddf003e13ac36c833d030203cc0c18fd101e20ef42c28f3903f614cc0f59085027a126c0df87df1072001430087fc837f007c27586d9067a0604079818305fe06fc2c98595207906fe00f82ff09d61b6419e818101e6060c2c28f3903f606fc9274533863e03cc2fc87b124490bfe41e86d903020cf415282ff0d5207ec00f81fd09d636fa17fc2a5003e13ac36c833d030216142f183b505fe0c0e8c886170f1a445c20b809485ff0a9400f86d9067a03c40c082ff0606006c04f924101e6057c22f9224860703c436c833d003e16140c084eb076a0ae41de82a51fca009c077818301ae489418180a9068d0c0e865822306150bfe07886d9003e161415c82a5063e0d6c11292130b0a1b640c0833d09d60ed415c83bd004e03bc0c18fd10dae13ac2f185851ffe1b6215cc53103f6152a152c01f09d6441a082c1e704a103ae2ca8250803f041429685851b36377c36c8f3903fa0f041c8801f1aba40bc0fd833d01e206042f182a521d603ac64782830ea61a1c92c82b8854b041429685851bbe1b6479c81fd07820e4400f8d5d205e07ec19e80f10302178c31084e9054a3d0c15f87530572372c8a386850f4a0c0c2c9903d099204fa15cc31f0bf21a141798568854b13a400f8533063e0a9491a81bf018a13240bb8140854b0b1c13591470ace164c15241058db20cf40c085850bc60414141828703b244cc15c80eb21510ae62c282b90bc6422c0a6868e820b1b6419e81810b0a178c082913305fe43ac07587530db20cf42c287aa85ff16142f18d370d51041615c88390db20cf42c285e3205e0bfc0fe81fb0ea6434c3ab81050c620ae436c833d0b0a178c17f90d30ea620e40fd902f03fa1d5c082919109ca1a3a17fc6d9067a06042c285e3226634dc17f46c98d922d02899c4e909ca0ae434747ab8bc613245a187aa85731b6419e81810b0a178c15c9133227a03ae0e19191197642ec30b80eb033645a60539159882a025289ec1810db20cf415c913305fe07ec2c285e309922d0c85482830ea61eaa854d0a91e8544ce15c91078db243ae2c290ea85ff1614142828705fe152a84fc5311ced3dd60a4802685730ae42748f4f89922d0c7c64f438506) (ReplayFast.packedGroup 6 0x2af4578834316392be657c8ac706862c9a8a6c58304cd44ce2ef9178a22f10e47b88502a183030c722c04100dd38e62bd92009bcf116425084709987103471c44b789ce12dc6b34b25896e212238ec40d0af61c742664b158bea415a483c5c70ba2158a43ac0790849219622e84ce9077161c61147e58af2487a370c3350bae091416e45d782aa009a2d8c589077a39122b0c285017a020a1bec5e3226506d61d78cc28237075c2b0410182360c3a063c101018e35b2080c9070bc216f43c9887510c9031e2eb810106fa0acc48381a70bc2179486080c716fa445c58a836f0dbe1b8435c87692305031e48390c10bae04041be82b3034e178c2f0846d018e12ac5dc8b25132607cc1b786df0e6620ec2d88540818f241c2eb8101018e379c8b787e5036a112c3c450c18bc217948a68a628203175c097918f22de17846188cbd1ab200b406780b50201379e48390988203019c325866d218204046bf82e706ea0c7a3c4c5b70b7e17846f3837d18821e228c7c9070bc217941f48b42a13317842f28b4296f32e4c0f98988920f42642eb81c3120e2de425680e3089e237a5bcd0990bae070c48385e30bca2de28c3c5ed21ba438a8bdc31f1ad942662f085e514c6426453b516f8bae04646b6514d9c0e29ca3a1c93f150607bc4e045d78bae1d0c2f08e0714ee29cc84cc4ad20d3113c52a4925a0d2249450b506f83e6227a2ebc74301c6175c44b890720de2d4e0f9913c8baf03743a1846d0c4e178c31485e1030601dc2eb84ab13262ee40f9915e8baf03743a1846d0bc617848a6909916a61d0c23685d703e615fc8de8990a13342644c6514d8c52189c0c18077229a178c2f0915f16a72ee42568b52a2bf15fc212917b0a8945362f185e1175a2ec489ec57f0c0d44ce1398200a24f16c416f47438e86178c2f085e516fa2de65bc9117224d1d0e2f28a628c8f191c3a151278c0e15e45bd51178bc617944be8b7903e6298a885c5e3007e08140ec82010c5218946ea875305051bae37587129713178c2f28b89130207cc53351078d220812214d16f085140de2c09036a1d7071c28f491187ee3632476c5e30bc223b448850c1831a1ac2483c5e1120d41be2f1906f14e9425e2bc91bc920f29dc2f085e516fa038c47e40e98bc2179405580e910c923b62f185e511da12ac483506f81c623da5a9c44f16a52dde0718898908b0ffc6ea46d98b2a1b623f2c5e511ea29cc0718b768f271794422879301c61f922acc5f10ab1419644087150b3d40f6893924890670d0c7ef8369047220ca03ec07d050d326e2f2833d193540de0fb86069aef35dc6a44c27802e309a809c1f30c0d3cfe2c4854a9e1f084c84b47c79e1e1f1c7004f0f9e1e08bc1168f1c9e1f3c3c1188f3e9bbb014402980571bb90076012801d002e0cdc16e50018bca185c271863093c312ec24449b78c5618bc141486989d621a2042c03b0109248e4f089b703e6248a6a6c4ab1a993f3602584808e1b1ffc22c870c9f6311748914f8589d6121a7c1c2ab0db13d9e15582509ea317c41098fb087cb10dc1f246dd9fbe0d0c36e4ed79e423dac1158f469d9f12e48224ec59ea23eec2aa8fcc9bd730cc6d2c01900dd34964d3894503ee24ba547c1ed03de2a3a4dac9b5147607b44e949b583e607bc4da48b9845e39aa445c02f00cd0bf6113822305fa078a23cc88b09ce17940d388b908f211f4692851e911711e422781a709ce22e423e851f0bca187c3168c850706069444584e71b4911e645c847d08f234c26f1cec3092a3afa445c34d111633b26d2c47d0e4a147a14cc2990e5934a61fb86a09a4b462c39249d98056019a45cc1a720e6036627384bb0282147c09c8483062e068c06c43c3802a0f0a192c2d3064922560cf8156840f013401383b5040d10f62a382068787008c1e14399807e08140ff82a78b1215220efc1df054e0882104c43d07320822447c0cb07fe01ba442c39314f90f7e5cf84bb17c909ee2c383de81ff0bbc07f805304f52206157822690f313e421a84de8c0f21e42d1860690f322e42ff450d89e21432438c5df1b49081e026820685d708740ff40ff85d60bbc0c680fe8143185c05048699fca120242ac1b906a60e12420c31703820e12205c339081520b62c3918a9043016c06b8026901f15547c347f78afe2fb23ddc19302ad0e361c6803900211e7e0f08209241e009417e82248e53063c24686b08deb10bc8cd442988520e3c1eb44918a12062c6f54345880a031428a923681471c0c37a40a189ca308a04fd11322124062002c0050fed025e1db858922fd0016394809701460d144348491093621e43e587670e061ae400280a1013e017402d880f10821eec18b84bf10aa34ec3ff879f074a20b4438814d06be208418a861517fe17446f981eb03e6441a416d0370f951f660598441005a2252394c0a3068a21a424d8005108212fc43c87cb0ece1c0c42a901901c61e7c2f587bb0e5220840a6887910e240e2394c7cb0ece1c0c3ff83a508b21ae42ec861517fe369469481eb03e614848834491893612443e587670e06001486088408923124440787cb0ece1ae42f5805d00b60164167882d21c645340f580dd026e069c83282b3079e1eea248c0a100ba016c24891f2868b0d14447449185aa0c421a2c0a3098e20f2051c0a3012e016c02c8139034e)) (q (ReplayFast.packedGroup 6 0xec6ea9073004e112c1d18d3d0106051c20a4069819e18f2009c069016635b416285e1063e043c17b82f505ce004c13680fd00220e34445864b0cda42cc074822d180e351a074c5e5193a11040b78c7480d335b416285e1063e043c17a80e905ce004c13680fd005e3334664822d180e42cc3258068821f03a46758d6d021e048465e8d6d021e04b464880b301fa0b142f08d6d063e0b9c0178ca90881043e07482c50bc235b418f801304da03f403080110bca043c093813902df05cc3b9412785ce044c17d8c6f18f2320c63a80b3052a0852087c0e9058a17846b6831f05ce004c13680fd00c2037409c922900b60bec69e8bd919c6350469380b305260852074c2c50bc235b418f801304da03f400882c7024a04cc08c80e90376070c08786270b7e18a42f285bd0f760564198887905ea1e2402f84f70f2608b464e8d21091e349a087c6270b7e18a42de8c8d18d61eec0ac833110f20bd43c48c7500be08b4644848f0f5d03a61628013058e05bc7114069871a01a200dc1870205004e1c685870c5203f40f582850022179416382bf058a094c0ca801b01d203e4009804b18ca02b44ec864b217a02b403880510b36043c20e8da719d636ec6bf8435053a0624896872d033e10cc6da410f80e235c46c78cd703120a7439684330822362a074c02f0bc205843b58c3d0166019c325864f0cda1a2c0748c53031206c46278507063e04b408982e718ba30e40e8810281d30674197835e8037049c092810f056e065c00d816103861dac62e81d117b203a200dc5e501f2004c00d42b78b6e16fc18781df194a313c6af8d1b015a0ba48ed401b832e006c84a4195992218a431385e1058a094c6b6831f05ce06540c182b7021633ac6328cc719790ade2cd838d0b0e18a407e81eb050a16ec2db85e5058e0afc1e5856324020adc225912d09ee08b469542b78b7616dc2b185e5237a36ec6cc85551a55065615f81330232064c1e58cbd1b5e3664083c48f018d03f634880fd04d637bc2f185e5078e1a4408382bf071a0dac0ca859b18ce10cc2188c610f220ada0cac38d06d60b14008810701fa1a441358def04a61dac0b081950b3631c42c78dab0866368a2c7c42d083a363a1b5c69118ca02b43488c650d2203f41358def0022094c0ca8da7083a34e42cd8d8f0056019c32586e90b1d06562f2819502c21daa0cac41314fa029c1b5815681fb1a4408380510c520b1c15f82c50b0e094c1428c4300e202b4015838d00ce1dac32581610b3603f46388d151a02343420e84331a0e10d40ca8c99031e1cb414e829b19fe33c40cb805d21291dce02180f8830b011c2f185e503091a461398d0e820f0afc1628107016602b4662913118790f1e02683c687b3012c07c418587260f1a083c2bf058a03f40838cc519ae44c41358c3d1bde371420e8cde820f03f41c6859b0b7616dc15f82c50b0e094c08385650ac6017421b8d3d07b20ff40c28d012262075c65f8c5700921dac0b18c86830b061402880310d2209b41398cf51a2a0a5c8aa8d0719b2019a348c03100c21a440eb9147197e01249144691830a01743148d0b050a077c03382e70c9619b4085841119323434246810287b310dc2f190271056009400c82051a02341c1ec826d083a310a1eccd150bc6179467a91551a0e15bc5b383af1695041e08390d31a1d041e07e838d0b360afc1628d0f226209ac6f7810707c636348bd8dbb1a56351c6cc82e7071610c43b9855507b1041e07e8d0f04d60b1415f91311bde112c2098d8d18ca10746d340fd8bc603f475e8d0e81fb178c2f280170d21004606a8010803711340e64011802201842f18007019a1784162801b030a041c0c98137063e0b9c3ba8c731932331401680fd016632a6811864f071a019a3bac2bf0042006c2df8107033a16dc16285e1002201840c98137063e0c54111855305ce067c066859b071a1dd4325888b016633aa3bac1850cda1ba407e8cc119521dd465c401ba426006c69e85e10bca112c22684c8a427484c6d74e038bc2380a909c49b0022018400d82c7057e2f640558107032604e25ecc5e10bca112c2268b429713074406346af9932123c68241d18bc217940e886af093a129453646af83a217849098b8883a3178c2f081d1171212845ec81f3134107462f185e10bca12742528b7880230b1c61882c5057e004201cc48d018d004600a806f0bc6006c01085bb0b6e17942cd83ff0d5e112c2b180ab044606140838d8d0bc6001c0668d0f0b7616dc2b1803922f636ec65e8d991a560b9c02980fd071607442aa9023110e004290fc5e1063e305a909c4a11511480686c90d3050947f60ce83ca871b0e341f485e30bca0efc6c6438d858a094c8fe805107e20fb46d78d9922f60b9c6b68121025a04cc65e8c9119d6033c2208cc72046319413682731a8e343c8aa807303a60e346d351ff82160f2a8fec3e90b7616dc2df8629058a161c618917b0b36442c6ea91fd0ac60a146cc90d907d636bc09a811f062145ee2f0917a9bdf009400c8deea3fb0fa41638deaa3e7006461951c3826a35b28e0c5e30bca0efa2c7c2970b1d38be7908f47045a38ba8decb4911c6038c52e51b5833a0cc28d1c51b068d466e0dd851ea31f39e445cc8b91b91460e0cf84d502b545e60ed8200a2df04d43e34ea99d52376c1178ea295e3) (q (ReplayFast.packedGroup 6 0x15fc6a54c2189d231fa342c3390d091d562ef87548d27160468c453586721a4a16bc2d70a69305e100820503b226da608c0bb19a130360ce90949813170c2e885c90739301e15682268c7b0ebc2558d76899b1df46ab871f0c7a1332357c6af050d30161d28fda980312fc6b34bfd835631b25fcd1c51fb52f6626090449713161c64d4b3d8be60f4429182130ab52c6e2f88f0e9627088c86985310a952c1e694856694b7161c16286af0d2527b62fa8f1923423ce41578c7693cb148c8c249778fbe043215bc33b20660ada4b9c3b1090123b625d8d30911f13a4875488b964648f469f4313895a0c4a401c5e3100505ce21d817290f315dc845485f8b0e40a2422c5db0a4615fc80f91848d1f139c347482b8bca40523e5c2131e990a5619c82948f7741cc09c426980f23fb413447af866e028213ec28704fa0cd47b3469d80e61a723c9c1df044e0ab419843118d823872187c30f06220ab409147918bba43923c4c5ed0f07176489447758d2e08d23b9c1f30a7d1dae30a82d30eb914fe2ef87610c3a1cdc360853e8dd716040fb87330d7214fe893853e8dd312943e546d1a08205ba357c201040a161c8ae469182ae05740cf84de84af01dc12b8e6c8cef061c624466f94b6196e1d78a52896725cc25983a912ed12ce1d7897287af10bc284848b07ae1bac259464786862c4a31ec41b0de112461f8849121f2041a31ac75b0b5214f2305c3af2431156678786470ab10c8e2b986d10645163e31c90c30661158e2bf857b17dd066619c81988abb03540ac44f780861e0a220c19302b1107e20f844109822f021cec39d07c51106220841f09c6139c24d84f70982475c5e944f789822f9a220c41f09822fda20fc41f09c62f442738be5093633cc5df441f89c6373424d83e18af638521edc5a50e450d7e0f9835f05c90f1e836853e87430e8420b438f8bbe3f821c6cf571e6a08b472a4389898e17dc305436b8b523fca1afd1370a810c260f9899a85f7217c198412b825639e473482551ce50bd61998380856f0cec6aa4295858a0dfa120c57b081a107c7d8421584c615b416f41e3876e12142e7882683a716242a741cfa03a37020dfc4a122ad069619e81998b0e40020cac1a50a0506162e885c3061905ce15890b482df0cec1c1412b82563d7412c8f1c8257096c12b8f14824f371c85c412383c6088a081c0c5020504460658c40821f15740df41078166019a081c3ff1b4a400a07ec3371975017e86b806e80bb08c4798405b967a2c1c1a18ada80b32b6459d83431609014e4f689db0686279201dc3352369004e58d88d901c6293a008c45d0e39002e009800b002230140298125026604645fe8c291802031c247848d184230b402f803a80a7004c60b8011801617841628053063e334c00881311c05004616285e100a60c7c0058cd3022e32940088c8100b2031c247848d1aca35ac01dc1990075014e0088059001616dc2df8053025e04d408e8c6f19c6325408180c7091e123418a8cdb19ce069401d40538016334c02981311ad1014e0088c810016334c02c80c7022e002c66985b70b7e3294187848f091a065c6b28d6b0077110c69e40359a163264682810718e5004600581290246334a005c2c500160b9c8bd400b8022002c00985bb0b6e0afc162859b006a00ec2b18227023e0bec60b403b807647fc90f40358022004c01a8053111e30c2029c3fd23e500d62cd80110016004c2dd85b70b7e18a416382bf0b0e158c869920121b2088c1138017039e00d41878053089e01bc6184035826a04b46008c211bba30246088bfd006a01cc06784410cde18d41c5838f183a0614612405385ea1e1c2028c168023002c0d380110b7616dc31485e50b0e014c02d859b00ba04ec01e80f9111e158c0b9920080bb166c02e85bb0b6e0afc07e810f2132112c1ff8d3d0ac6042c113410f8b36017400885bb057e0b14701810b1a7a0f2c2258309210d016e0d3805b027d014e02980131861014e02980e982523242029c1290bc20b14005831f05ea0bec1298103196a03a46bc8053019e110413682730cde350468590e700e6074c14a8241006a18d41c4859b1b8a36cc2b78d9e82070b142f0831f05f616ec2db86290b0e031c2cd803b0ac6434c9008dd5089e2e24357403b939e0064447400b8026094c0058c0d0076349c68d8129023a31d464e80c7198e123c62388451a4100ee09a8d1a8017004c01d800b00b6048460b405b80b60b14009921f021634f45ec8c28801700ec088811d1902069c01d82c50222047c07e811d00260afc0058d6881fb016c313851f089a068c69e400b834e189c31482b304a62e2467d913104d6060c6278d35015e058c64780330cb623b432c90ff180e002c7e9403b84a600ec07e8103021e04d46528cc7025604d4640410f826a313a081c0fd00760b1412981030b6e16fc70180e902520c42081c0fd0b6e01642df82c517b234f48bd819d062903f607e803b002616dc2df82c504a6487c6008c2117f20c440c38cc717fa04b4614848f020619dc379859b071a0f6c61a40fd802630c42db85bb058e166c21b83ff0aca01bc00c83e081d3317465a8cc7191900ee00985b70b7e0b1401d80e90622211490f40e98b7e16dc2f082bf058a0c7c8fe8314807716ec2df827304da07a40098c31002216ec2de82c700b2) (ReplayFast.packedGroup 6 0x400e7b890629ff73064141446786ee15242e7853108cd3fe61de8d4283b717440ed854a98ff13c45f0413b827a31fc09d4ff3901a3d0c0b982949fdb14c46274fe985420bf27f2c4e70bca03cc0e184bb184234d419b8a95247e060a7efc3a90b0643326e3c3b11b8d3f5e27086309f9b10ec2cd84511c1a0e0a727c6151c9d3ede05385969f5f06dc1c0413f827604fc5bbc03d20fd26065bb898096c32d545b04db38b2636ca7cfc45f09c63e6e06a869094b70ce452d4f8386a60d447ba42f782720bdc0a04f7d8bca36ac6f74f75889611440554f5f89be189c2ea4f5d92fa12944c04f598c5a167a1aac35506ae02aa7a0cda70ea13cee0cf850299c709fc67182829e2b11340554f0f9f9a120a785c2d506963df2134c58304d10bd61a582f49e0b0c5c26182b6800b03bc0024ef58c222fba727c611160511c61a980aa85c7116407182e308e101767278e6f00ba300c7b94eed98c60b72772c0dd226a2a5a23cc47902c9363e5578b6b0bda02242bf8782989312ec273851e969f18ac2cf4aeb9b1e2d3a570c1f312f52a8691e8c4891bf071c0b748dd81c6364a15bc1c7056e223a33bc8df11b9191e5758647154100be01786768c8f2bac3238ae095d72bac1a18aae9dc33da418a4edf8bb643f276ec4f122c10c8e1a183229d872e2431b4da78afe369a4f9c33713e51c5e38b84d09d7b0b446c94e79847a3392739c09b2021398e7b382828ccb13ac6be848308c6199272ec3a51a6939462ef8ff89c7f13c428749f381e613ac0e184bb030648fc69a49f193e612944f84d1f9a3e2a5a46fc8e70942237a707c5eb0f05021e05e80869a0307bc45482b50e761a6c7eb4005800a3402706c0051c7d1196002846488cf00142334c4f800a313a5f6c00517d914ce002853282e700140b94c0d800a303215bc005056d1b4600286d09c07001486246e1800a1b826f7c00524a5175e00285d69a8700146a14207800a081a434c00510d11b6600286d89bc700147c142dd800a0b7215ec0050579373e0028f7498c700146314dc7800a48aa674c00519d10b6600282d89b7700148ba4d3d800a34f2676c00519d931360028c4c98b7001462d4411800a1042182c005060936ce0029040815700140554027800a009a6d5c0051fc9369e2bd8b669b4b07ac86a4323847a0c8a6a4cde31d290f6e1ed90cc8c0b0ebc31e85a30b4a45443024c09981235226d1c1f30a460b3c8c68ee4811318445b84043811245c402184869b3f357426f4d8f89422d62322c1ab0c892da65a683af16d1191632285109b17184c7fd4d7f859e03746c9479188b21e42040cfa3010235e67aa82e91ddd35de7858f3b046238326b9c459187935c62718d729ad73b3c25c85c5109135a67788df5045a3bca6b3c72702c6463a64dc589193535961a18f591fbd20f62bd8782800b20f422780049abf184c3ad4d5799fe3b826aac52306bd023604680668c7b15fc31e4d538976403a6a7c61107c1352e24a8eec9a8f08c47074d4199fe3b7a69fc1eb21392f5622f8fe8920f0eac8af45cd8bd217b44aa45698ba2171c2e685d30ad2482448342e197aa0b842d685b31de934e682285c30a9934d62758488818303040988e450911349e2e185c5097a353a691c5850982365a690c4bf03c5346e29881d70a95346616886b917fe1d740f585211ced1d0e49287428cdf19bc1d48a689a2b39ec0b18ef69a1b3bbc7818e8d198e3b0a683c63702bd095612a8e6285f70bec0af464d866a0cc21ccc1d7073248e401f82050c9a07fc2c4859e98af17ac62b4d0589ce1222680cfe5090d33fe67f8495091a3e6267fcf9b091e3e7a233cc4f0909119630b85d508ce11940134399a0e6075c01f82050a5a0e6267ac4a109562632679c03f040933c67828eff0aaa3bca673c31b0bee459a671c0450409337e30a8b0a99b748ec729430d9b9e424c18648db95562b3c1e88abe91a3236c46845418a4607cc2a04cd9a25617f266bc3330661334e2048c48999b3edc7af856f1f5d063e0c5818f1d8d33268c98947198307bc0f989ca99773e444078f46997329e42508a6e8a670b642994cb5830613940cd4ca9805a02cc0324c65816602b472e4bed8b12319415c91748e4b354c71a43c78b020ad40f783c689b313643929183090528b6245848d1db90fce5168a250afa2fb2051c49f2062028c1f94ca583d62ffa388c4a308ba13c43884c9d867a247264cd1092241325619290f51ea132262ed9096990f45248894c818bb23d0263fc0c10c1d31e648684ab11e531d618f813a98e3310413e4c6598ca1522637c57f0ee503e6011801901f131966a181fd0aa1236e63288da98db40bc1ec4c6ba1922912633c61506861dfa192c343064931961a188c898c317441874a8381c6405a524c5dd0bbe24e245aca83116a06ac5244c5d952e23340718aec85c744241714c578bda2b1a629c5f315bd313e07680f5004d222e271888a981315fc8d94173819205ca248c031092109962be826481b3072c06c49fb8a6e27ea21ec5bb18110e2618d8388840709bc101405f8186017a0eec1dd0879276605689d884f70b1413d46f589161bd242ac31710a914d62c385349893138c69f4c47819239440b94c41817e3342123c2db048d30f62ee91529873161c89c4c358bbe348a616c57f24192f562ee8bd4984b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9c35c9157152e44d406e918703d60014424863d17ca17b42ff876f0e56192231eca97230e07ac2f685ff0ede1cac3b286c311f6242c252850b240a13bc278889d122a24047a88cd31199108e261800522ae3ea457e85ed0bfe1d9c35c8a970ede1cac2118c790c7a23ba57ecfa922ae2a5c8c381eb0bda17fc3b386b9226a037426185891092178c002876f0e561da42ec8d5f123643ec3248bc523122bf2324c1ab0c91212625f83b7107f153c2e784848c932d54288450d8c6a486a261c00522ae2a5c2f68fa90bfe1d9c35c83db0afe130c487884f1721130e8ab80051f520f6c2f685ff0ede1cac2bf890f17ae2edc0d584a5107e143458191d917910f6e2f685ff0ece1ae454b876f0e560f6c2618423909e2e2c2118b7a898731e48aa43db8bda17fc3b485d91abe1d9c35c8a97226a03743b7872b0e661e242d483db098635c46be83a5093614f40048bd6898717b42ff87890ed217646af876f0e562e9c8f68423894a00221edc90f1202108c31a41bf8b5e11ca002cfa90bda17fc3b386cd000a455c19286490e060cf42fd81bf19ca15fc2bb8b031056113c0a691851b4e0c4c5e441bf800a06fc7d48d65027b17b42ff87670d9a0c948ab86b91dca1c0c3b485fb0bb2130c6dc8d5f027a0f6c3c483a9011106fe7d480050bf621242f685ff0ece1b3419291570d723b9438187690bf617642618db91abe04f460483db07522d9a09ecaed029a2e0a002c1bf0b1200142f68fa90bfe1d9c8ab85d91702186c6a68baf094204f454b4d4d8b1217b42ff87670ee21b9c38186cd067a12ac54b918703d620cc6a6887115ea05345d3487188b221c43ff4b81800a06fc2c485ed1f5217fc3b286c30ece1c0c8ab8b81175e12843ff83a522fe2a5c5ee899f1ade3d448f6814d15f92e062c485ed0bfe1d9c381915709562a5c8c38b8107b518f62f685ff0ece1c0c8c390e707b506fe2f685ff0ece1c0c0029157037e158c31e41bf975e06fc5eb463d8bda18f45db8df31c9e053490d4005a2ae424c5cf85fb0009424e8ab909317162dec8c28df30c2a47940a68aeca127455c54b80f30bda17fc3b485d90ac6357c849849b1afa2f42849ca6b161205346e64fa9a2ae2cfa6a6c4ab08b63534438c871074a384e290854e9a8b15f470a4ce5889e007a46ec2cf11b908fe206823e80fb34f403e80aa8ae32fb400f4297972a12845dd423f9af615c46728297047d298e317862d1c25295652a84ad094e298a52aca550942294a25bc5fb018312dc18f80c094cf350c73b48ed9a8a298c2528a66909303cc26188ec807703cc01d8c4e88470e946b84141881a108a09ec2cf1f51030627384bb091204f40609092827b12ec4248141027a118c0dd810ca33b464c2ff458d8c2216328c9c767231b1764881403b85b6091401d855ca313138c54a4fa98e0611643ff8fa90eb9455e2bd8a229acb359419b8c2091db070c274833d030601fc47684bb231234d2261c1c30986421463a4d6589d2070c07984bb180234d484283bd23ba3c4a511c5ed0c221e0a07bd0e3144603dc6e09156944724b46b28964934b26946e08a22a30b15fc5c846439722261c115c1f321c503de2f690e30c8608ac5ab40ef81ee03bc6a1400589d6007c8958bed076e0ae40fe8004a307144450d515fa232457a8aad155121d16362be87508aaf149c2c683d50aad45ee122919ca2eb160c4f1439b87c60e6c240516f8bbe440a761c6191d853f462ef8fd08c0b12ac3024c538bd6314a1b5c5a106d509862ef8260a137185484d46358bb618d22acc5f10ab1182e2bf860a96270a84589436b8c360daa12bc2b304ad459e8b78ed6a2c3177c8c6512f8c2a44ba8afcd651605455e1a189e2a2ab302447751538b0e20aa7dacfb51f860fb472951379f3a38dc1f68f969f3f3e7c803c413014e401a896cf111c292bae57584a7095a2dfa894c5d90eb61e0c39a85a30bd617b429e8ac0956703cc83980d895632ac48948ab2956312ac2528ab09a8b12ac6a2512b876e47e24b9c4bf090612fc4b98c4ea253128455f501da03a12ac8d751278af62f5a7fdc3390b0e3fec13d51239a7a09ac01d5121866a008c00a82dd0486053c05545698b7e15a285bc6150c22259282ad0b720a9444e22d9122a21318445ba84ab17c943fe5cd84ab17c12ade56784ab156d40fe2bd889c9ddb41cc8fc4cb78b0a178c81f495586663bb20b6cb4f02da05cc1c3492b925626ac4aa8583196d43e67fd827ea1eb038c88750eb874a0f6a873c1eb23f543962f2882c817702ec14150c9a19248d286bcf9f1af927d62c1857b13e9432605f8282a18b33540ac43dba16a0f6a85ec9590c02251a85ac5ab08dd42ce159858b1eb1429e2708690996f184465b4e0d81923832808c5e30a8e404284ec6150c22278a84cc33d10053d7686c8f5ca12f17ac5314045808a01240c150958a5a46841c884449efb0ed47be4fa98a423ea2849d0730281421e30889b0a0ff026c6684f5d84460a8413f4cf599ea3d727bec52d077a3df2638c2b918e21542836c3b7214d418e5a782bf1ee9390e11192391c85119e1db84bf08cd41062bd8b82a0671fc458491b70e4540c60ab810b862e0d4c085830a9f9310347e4421f8bf2165410f8564a03b2e3c2528b7ea02f47a425591f4a02b15ec54b501188ee175253eca7d0811) (ReplayFast.packedGroup 6 0x228e30d925688f3247c120cdf70f0503d670a878912a212bc4a540d9a256139c00280d90672162440185c90a95036612080d909ce030c722806f097611e206cc00501b203d40768a668483481427384bb08a60904722806f08f303d42444241800a16142f184e72316036407a80ed1a8615341d2868f0872428c06e84bb21ae224c27791e312be11e44518ebd04822bd44ee88cb15e607b47324241894e2ba41208ae69147321c58c89e313ba09044ef44798b0a178c273800523161a3c27784bb112610e485190d701b2037407a80ed1a8615341d291e312be2a5c23c88a3137e19fc45848a3894e090452b4479800a17f458c8767114619ec23c495f978a3af44b2895d0482257a5e2ca971276090449e43858a3e43dc1c24bb58f122b3c2578aac974f29742578a8494b3296425791e0973332cc09b4a7395f2191c1e8805a94b329cc2538a58972f022470a4b93833e02aa5c5c1ed230d247e2c1891e970342d43a84b7da0fe0942509c58323ea13d42bd8a1296d311bc8fa49298afe24a25b3c57b22e92d5674e8dd1045a3a62494c5831251068e0dd919b03461eea5a6cd4308c92cde711813880fb161c03e48fb91f638523fbc57b0fed2cd62068c2491f723ec3c142a98b0e026c15f82a921f12cc60f787ee9653413c5c94b19816a077c7334b0399ea26844c9849d13112bf606584548f970f443e54add83563b7255bc10d027127a609981350c9126960538156933f0ac4865492b96fa2e641e88b4c922b21e45b4490f8bd617a45da490b8b461fba47dc5e90bda2ada477c3a916d5092e052824b2369235e24f88f0919b02a485243a38b8a170c1d144978c2e125a3c6c7610f1a433439b918086872c0459a834315a91d763ae8be0913b0eac55a45618ac209fa43cc3ab07522e4a424c6171fad0ba61748adc8fdf176c867476ba2962f2a3aecbcd09e22ef239ecbe717a613c45e0469797ba267c1098ad08ccf061c84686668abf01e4783400f801e157a324cd671d51190e60586728c7b1614298854e86e741f4869837e8693139c81442498556092215dc2c106e6092c66b40b5816a1fbc6fe822f1e3502d679e8d471e19019614680b5045e0aec1a480648c6b3de476c82e91e8916468a3908106fd085e10b8ccd07da16422b7c26b241506ce05981b2842f392c70c856f1ca9003e10b800e8b233f1c7dd856f1ec114e639e87008a1b02a487844c39572261c1098b96846f1a5c11b40a38752028a25bc61709ca200a1edc5e921fd03de2578511206a3f9a002c0f7000a2b72192c1ab233d04f662b878281ef15ec2ec86110eb61da462b85fe818322ac07189fe800b455c54b9187000a07b42f682cf1b2603dc060889d01c6261a060d157152e0b3c2f68d9301ba0f6c25b8324800b455c54b82cf0bda00146c980dd01ee0f6c19285fb1156038c06089fe81ef455c0028a970bda3ea42ff87670eca1dc435c86cd0d861b9c07b832507b63ea46b285e310f204f2212ce130ed50f6e1ed9157000a2a5c2f685ff0ece1ae43b886e70eca1b0c36680f713d237044b743dba2ae00141928a970bda17fc3b482cf1b2603743b386fb0d72438c0f5863707b61dbc39584250b0615dc50d88ab1a7606ac4ff884913ea12bc8c14425a2ae00141928a970bda17fc3b482cf1b2603743b386fb0d7218dc1ed876f0e561e242128dc1098614348ab8005064a2a5c2f685ff0ece1ae43b482cf1b26037437d83db0f121dbc39584251b822272286c84f130d130e2f691570bfe1d9c35c8a97000a0c941678d9301ba1dbc39586370ed21bec1ed8789084a3704309899922ae2a5c16785ed000a364c06e83250bfe1d9c35c876f0e5618dc3b486fb07b61e242128dc109c635f46b88c0109360e940449157000a2a5c2f685ff0ece1ae487181eb0eda1bdc19292051256267c7ed8990884b286c455921d1a7627fc2718c010c910f6e2ec89e91662235c69d8b190b06357c03c8b291ae20e9421243258bda0c942ff87670d721da400291570bb22a5c16791871b2603741ed84c30a72243c4278b9122e614345e44539859e17b46c980dd0bfe1d9c35c85d9206e22ac42789ff0976139c8b986a90912487422b83a50eba14e489444c3898617b42ff87670d721da40a689a50bb240dc509850da422357a261c5ed0bfe1d9c35c86cd0eca1b0c3b886e701ed0f6e8ab8005152e0c9490884c30c6e0f6a261d211230e17b42ff87710dce1d9c36686b922be42743c44325a2ae0c9459b44238bfe1d9c3b487330c690c968ab800513d240dc54b40058bda17fc3b386b9000a455c2fd8a97230e07ac19284230986213c84f9205063e261c112916d172d130e8ab8005064a108c54b918703d617ec84f9205113a0c7c112916d1229108e2f685ff0ece1ae454b91350e661da4211884f0c85108e8aa890f11de11b42bf8634864b108c2f68fa90bfe1d9c35c9157152e44d406e9187059e17ec2f284bb09ce45cc354848908ae0e9406085ed0bfe1d9c36687330ed21764261861b0eba2a5429c83251605130e286912888473ea48ab8a97230e07ac2f685ff0ece1ae42fd84c30c7a108c4278b8b0b22427c90282b3063e261c1128ed690e3375414344238846455c00285ed0bfe1d9c54b863d0c36130c2c4918703d61c0c48588ef095621c447d463d898616242f68fa90bfe)) (q (ReplayFast.packedGroup 6 0x9068be824116c90c2e8f484af13e9088e18b838483a702d404385fb03a62d0c19d83ce83a717ec05a8b430bf6021c05a81d309360c5c0e58cb3027d074e19983cf168502d605a80fb8bf6007a05ad205016a0b1404380fb0b0a0c5c0e9903283eb160c0fa41d386660d2c3e990010a0205f67b4830a82170c5c0e5868f05ea10e4851858508d62c4c08540fb816a0b148fc80fb205e47bc05a80870582088c81840fb816a021c3e990af23de18f205ad2050bf60c3c0be8087016a074c18b8589067209fc14a80fb0c7a43420e9c58906720a1c21085c31882074a1c2c85509ce456c0e584bb0d1e0ccc21c846b070a221459140b5810e02d4212903288d712ec34790d722290c3e2fd801f010e02d42128855061e40bc0ab430f8bc615342e785c90ba2170c659830e884b0ccc1a5837e88431f4c122858906660d2c16a8f5d0fd60c5408c840a879f0c5c8ad4241894e2eca07dc339050e30441c340b5862e021e2fd808702fa001407d82410bc6021c002833b0b0a125c8ea9205016a47dc47d42418482001407dd20501f609ea120c087048217ec0be4241a40a161412083cf016a021c31b8f110bda17642ff88fb23561d9c8fa8b67202e1c0c50983a508d61092120c0b5010e18dc2f689c704810f3e04384e5000a185c65b424194861e0a05ac087016a0cec002417da256007a07dcf4301b310ec31c40b58b0a178c35d9190810f021c90280fb1bf602d48ce8ab8816b05f407d80870482001406c853509560a041628339016a03ec9028087213e08942fd92050b0a178c5cd8b9f1686084c4248b871b0610346bb417da40a021c07d8dfb0bfe1d94361800501b214d425580b502fa15ec261868708422d5a120ca23130d03660439205213e089407d80b502fa224c4c588f3140603645cd417d810e00140be8535095629520bec08701f648146fd89bd0b06090205ac0050b1a14d41408479240a021c07d8dfb0bfa1d94361909f044a353c1628987098602d41e78b57026605f22c6c479240a021c07d8dfb0bfa1d9c35c85d90b9a37042c689868b9b45bc4ff44ab88a233448fc40fb89561284256808701f62aa42278ab0895712ac07d87f3119112ae07d8479095a12ac519844f147111e654b857b12c503ee23c80fb202911e607d8005010e481484f822508f2258c90285fb09562d44459893f150a11448fc821319a214d47358079138111e607d8479089e17b42fe87670e0629845328a7888f312b4250906881f7481484f8225000a03ec2f685ff0ece1ae41678d9301c640fc6e081f5058a14d414087c683eb15ec45540fb810e03ec0fa85ed0bfa1d9c38190eb23f107d6884878881f74814043800501f617b42fe87670d72213c3b286c31142245c10981f516ae22bc210c1cb02fb0d0420540fb8bf612b407d844f0ced03ee2f688dc81ef038c64040f581c633bc42740d9842607b403c8e60810f44ac0438589000a0ce406c80f70a6a0b146ea80f5093605f41c183411fb2126c2f682cf0bfe1d9436182ed01f635fc09c417d982205f441f40f5800a021c13d81df0a6a375407a82c5079e066407b833901b2180c05a876702660e0c210847922de2b0c70b8ac888f345bc56844218c061d94361834116ae084c902876f0e561d9c210875d0a1510868b7869681ef001404380d901ee28e40cc8a371c2e28d207bc5ed0bfe464c54b40f5a40a17342ff876701ea45bc4d840f581b2021c002893f033224f470b893a810f11e406c8087000a178c2c2920501ea12bc07b89f50bd103de4658ba70b06108207ad205000a161423c808701b2178c4dd85ff0ece1da407a91e90bd103d62ec88cb0b06257a043c5d90cae021c30187672206275a043c65712ba021c4df85ed0bfa1dbc395850b09de27343c4408792ba195c07a894b01b247a44fa92050e2a17b42fe87670d7244d404380f70af628a4455821302c639aa32bc95d01ea160c45141f58bda45246e040f592ba48142e685fd0ece03d48b7892c81eb48142e685fd0ece257407a916f12ad03d600280d912ba48142e685fd0ece160c35c913501ba438c0fa876f0e561db437b86fb0b0a0d9407a8b970c26184448f83a512c2144428583f510ea062c32b49618c2a184c4cb8961066640024aec9c712c5252e06c8479240a25744b289d10bd3126c4a589dd0b4217a45da49dd8bfe1d9c35c8fab0b5a1e0a4e8c0d912ca257400292050b0a178c5d384218bd2176421087830ece1da404484af12bd25964b289cb137e180c3b7872b0a1613bc4ae89651c2a2736308861513c6334c90e49bf8c061d9c06c916f143525964ae8479114625924ddc5e90bda2b3a4b1c5d912c525962ec895d12c7180c921876692bf43ec6af8a41215229ea4aec0d912ba160c4f880d9095e47a24aec9f50b0615ec4eb86030ede1cac23c876d0dee271c002858312ba14440d3857b0eca1b0c90285ed23560374514821316ae0d041c18a0b180a298a4aec0d923d1252e4a584af01121e244e6494b93a217b48d5878901ba184c6be8a10919726ec25789c0914707b461a4479a40a173423c858511461e0c30985ad0c22364c06e88cb1afa2662465c6130c22037448f80890c2a17342ff876d0dee036400285e31195247e6b8899891970e9423d918b12ba258c7ed8960914748142e685ff0ece1764451857b1259) (ReplayFast.packedGroup 6 0x2524efc1eb225d27762ef87c093af03cc4f049d18a46156a4e6c07322c927065168d56873f0e7c6e249bf9e66394c1168f54937b33e424249bb9ee2055a125c24b02b11a7686e82e48527485c4bc8989132624bc22c8fde83ab0754149869c81df0edc0778548932f43648f383308b63173c2d88daa817702ec87c455d8c2638fa1bdcbd50aba1aa2085c5850bc60dec30b810a85c707b417149658c262b72233c58508cd0bae2fc8ddf240a425402682ea92c717ac53a454d88be2c8c78783b505b215324b0c43d20f215224afc4a9168d25767fc80ee9283177c4a0494b92262a440718b94927f1034795492d8bb646a20bec34b02fa17e478548ad9402038c456491f8a824024740490f83e64352485d0cd0b5e3b7a2a1c5db0a85241e54b81f7125923ee1cf841691bb0cec1a98fae847f212c11f478d87562fe44f242f5893e16aa080c2d50696040417a45ab88b217bc61e45438f1a16a42d591510a85232e5448e0714d922161d788848e63176c39840cb81963c5245ec19f193d21062b78840916702947db48699b8e21a2455c5c11d4d22960128eb481ef122429b80f70bca13ac05a8867000e228e1628199105a066c31940f78a6e228c07b86049147228c24480b503d614dc19d84e9038e011452d844f00ee241c6c748a38a6e219e10080b49057160459847a59cd6155474247659f3a15547a44745859e0b8a305c1cb081516960118158891315fc06f81eb0f4911ce4878782874f30fc0998c5081bf037c1d38e0f08e5037e06f80871de911ce06f808717750e9e043856286430ee4244423f875e11ca0fcc1ef04cd037e2d280b50c161d942bf83210bb240dc3038855084607e406e83a5074e35c46e687830eee17ac3a288ff10ce2efc5d580df047d1d962bf88bd14a2108c1d283ab14c21d9430985a1150217fc22f8d710ece229406e867b1c6a2a2a305c5a30afe404c41545a58c162a5c52188a30afe176464487831c2a0e942d285eb09362c8c71c8a70914715fc6448783075e425a305c57f2026108c42a83a501ba228c6b88f110c15228e2bf882b88460ebc4c545a38afe20ac211c5d90846168c2d090fc8c0b2a2c3028a6e910b0eac5a44855990216842d68d928aaf17bc2ab483f9a4e41aa3d5c5df18291e262c48c708e23184c3884687858a3fea321c6171ebd18f62ef8da2895b3fa418a4311830603540cd427b895a1fca0dac49b1cb903de34381f30ac603dc292901d1bad03de5f28605173d02d605a87ab010e03dc84389a30ac620fa07bc08701ee158c80940f79dea2f6c2b19050816b02d431e81c7058a09ec205830f19b902d605a863d01ee06d458483110afe182e8e98782862318f432180f6836b139c87240f7816a1eac5a988a1131626c407181b50c160c4439d40b58f5618f404389a901ee02d461085e509d220b205ac63d0f56021c4d480f70ac63bd45ca8789016a2b647828b6a81ef021c2b1891301ee190e2f284e7105a190a07bcef501ee2e5241fcdf3132920ae1d78a6e8f57021c548857f1bee1d92321c3390b0e0b1413d853510562b8c14086430d291d9674f878283a70d2c0e9463d810e18f43b29211206e404c49847a586d6242c3c14765810e18f44a38cc106d648442ec901f0def3f4c54b46bb81c638b231ec0870c7a289c54889a903da0c5c79046979fc61f4a343c98b0c0a268a31ec687010e18f2343c6971982021c35d836b0f4a1d9c34346bb99820dac908878913b51a5e0438a9115b22e2c51346878bfe40dc7054677875e151231ec931135240dc4a3450b895e142a319c1c102dd12de062923488f3005c11243db82c63aea1c9c33b092d03ee19e84b681e3185c22f8dee816b12b41d48478810f48141c980fb01e22fb484f8e770b1202d404383bb0b86174419e8f5d02120c548a2863c877705245f640f181f644ac8fc863301f60eec1d283930bc6161473b87ab213e17442e1867707b603c233bc5e302962d32078c60301e244b207dc0fb0725195e4f98c208c7b434413f4633872617a62fd8ce48b9b184c30890c723d9153e2bd84c28a9b178c2ea8fed0905130e6998b608727130c1c9912b0fe217fc3b3918d1f7d130e1c9912b0b0a02d43f885fd0ede1cac2e684c3074a153c31e852f0a9a17a43c1454d8a9a37322f4c57b167e246c0048be489871fc42fe876f0e56130c3b686f7233a2fcc5b88fdb17c917361c9912b0b9a17a45848e15074a1fc42fe876d0dee15ec5df8bf31faa2dc22e6c3930b9a17a62c2854f0b9e354a2e6c39309ce178c54a91b70fe217346e687828b9b0e4c1de815514cd163625d82228a9b313c6b844c397662c9c00488fe895718445df44798bb211e43b385fd0b4247aa23cc703170111ae2bd8b7a872711ac80e839288d70e4c2278aea87270e4c8fc44218af631721c9c4210fe2492c1c944258af62bb2210c7f1074a17f43b387030ffe23fc3f98a7887b70f6c80b91090f050e4e39186111bee2dd43f9891a870b27d43c1430f86760c5c31940ef8b9e03bc7c241858b9e172463040b5810e06147c180b482fb1f4c86c817c830b481404383170b0a39dc84f8e430309074e18b8294816b17ec00f81d3058a02d2111d0d71afa2c8c1c98f9e8217360c18140b5816a090411181d3010e4814085422395d602d20e9c5fb003e02d404381d30446))) (q (q (ReplayFast.packedGroup 6 0xf8454b89011c7a2e0a0c2c49b0c061d9c38184f50e4615ec1ef41158bc601242e085850b86152c00884bb089e15248f7851703fe19a408a8185098a0c7c2e38d5d21120f041c883a503d6366c24d8bf51532146c71e8ba085e3161413cc5c3240d045600884bb098a113c2c280490b86152c2a4902f022901262278585002212ec02485490a2e47bc1e082790336061213cc011089e1614024830304f212ec6ae84c519ca37642f185d505e20c7a13cc0110976113c2c280490a920c0c6cd8095098a35742f185d5063e0bcc84a85190022131418f82f30b0a152c25d844f0a9247bc28b81ff025a0f041c881eb0a3a178c625827904e20ca464e89e913650ca6166849b0c06284c3b386b905be282a181c5850092152400884bb089e40bc2a584c5022b14740dd801f10b23da409b4049802212ec22785850b9214c40248307022a13a484c81fe822b14b429885851c86113c00885c90092147408a81bb1ed204dc0c285e30ba2131418f9255033a056c194823a830b12ec2c283070bc607fc19c823a822b004425d8585089e01241838531037604b41818011025a04542e485e30ba212ec22780490d1a14b421e83a10d6a061400246b5802204b406e84bb0b0a113c18381eb098a126c5d486b51c762e145ce892b081a3e0235ac011098a2fd42278a5f002212ec2628a9714fe29b453b840d07520f447d34303901a07fa024c52d0a62174400884c50a3a06ec2c28015060615440fe80491c8633947b4815d026e092c19483330d690c0e00884c5089e007c181451b9232240c54289d886070044262804d089e12ec1d280150a32021c5e783a10b0a35742f18691152a39048a0851b22ed00462c280110a2e170c82280110606113c00c81bb0a3e139c274851d0f5a47e43ab8f6902711eb62c280110a2e0c0c22780190a5a0f8c2e881bb0a3e18bc00a801709d214740fe804d0496003c4fa8b591e221eb43c18b728a2f36742a540118b0a00442a483030376147c273844f08a613a46368f691e2500460dd844f0a3a0c0c28f84e909ce161418385c30a5e14c4822852d07c6151c0078b590a42181c721851717ea25e45ad8b6f081a3b142c5859b002233dc24589f28a2f145c2f58089107914762278303037616142f1851d0a9647e42e485d10b860104624868c8a3b113c01f845300dd08b67348e6b045a372228dc91d00f228c228bca971b722d2c3f988e486f70b547704303833e44520e1c8c7147906ee28e85170b0a181c0dd85850bc6402c5718c470606167a0ddc1bb03861614317844f111620c41bd85e30a364312575c48d1f85146e54a8ca686f7161428d85170a3a113c1bd888b91162b9e3038d9e86f716140e181bb089e0dec0ac8015060d2b8e2f185851092113428d8a68814723c447e8a8501452b761a786c6959307ac5ff90148d630c7c3584ac39ede3d347748eff1f3a374c72349b5893641145a1495383b23622490c9b5126624840fb8952957733244d48a2703da2a4255ccc0f18b6167a558c9a719f5086e10d8e4295532d045f381ab12391ac67a386b117e9157e03c855f02d21a043554a8fa0360efa544c4ad010d2a1647e83d111cd29ee2e78547090d28768bf8f3913da013461549d9881a3eea0e7c5df039d26be815873b0d820b7c2d6853e8dd33a44374480f93422ccc5f18a1d15fe099454446f3925e26bc4b389a71c0a2512377cf771caa08c479a46c98d923dea358c80f1f21194e75b8efb02c639fa046c32f21a100de01b8c550dde1bcc8118653011a1ac2476c2810cd20212394c335107513fe39490250de90f9e26584fe820f033c1f340318062041a465c8ed119510a61f7842913b129c61378d1c8dbb346c70443239926324431842d385a608f429386dd21660c8a338ce9b1bb608b475146678cce19c23d5c45b01c61eaa4f0c4e713c10b862ee82e0841b37541064a69a2b218c2533c33921f1298e7a1843b218503be077801e837f1c240df4a5b82e220b2022c1c709d20cec29a804514b5295e0598c1e94ab27d488848c7918e038c55d49c193823502520c0a70cd21152456c4cb09f91b4645689c8838b1b440e280aa9473080468789a7934e349251bc04503fd269e4d38a8f1996272226ac4d509f9289616882d31265269e4d38a8f1449066e01186190c2e436c0cd8094946b07ac04343198c3a46c43c141018bee0c64080905a888b14b42fa844518ee02a415790271e3128ce1098dc1056a40f22beca110529099615a8264864715f4191456d8bf2178c30c8f7d05aa1a32132c1ed04ca15b49234a2d891612547754a298982218250dc1fd0dc11e2e3c58a7c94271fc42ff87670d720b7c5304a11863e07242054a0b94f2251c54983d113e512b60fe81fb004d0bfe2e185d1095a0bfa4ffc8f300f2280a418c5850c0d1c9e39386491d52463c0198831191d27ce7b78e47045e3d324c1cf4b091a3b32303cff51b89108e20583390175043e15782fd021e0bcc2b442d793fa260c53441a581e63f9421181a50c0d087630c82d7043a45ea303c0f31b9a181a483c04d008e44e2303c57f0369108e29b92110c6e108c24d8d7d1e2206d2211c5372422181c4838611036b108c0da8e14920f2a5c80989068c0f181c68f49f181ee00123b5c76b177527961f1800e8a0b067c28247c18bbe07b43e049e386b6) (ReplayFast.packedGroup 6 0x10ae02a89cc869317941a4403187e200c21fcc5b91bb2187c31186210ffa28dc13990bb033a185c8b443e1825a27a2078c5e501e101f619e807c87bf160c43a43c589d22acc4eb42b7863a131415b425d84b609740b543198af60bb62ec831883e316140f840e79c922d3a017c27b0b12039c01781f19bbe48144f683910889039e5808a8b20ae170c2fa8e77068607ac5f08ad517fe1adc3618b1b134500be5f0827b1516039c18f83e5222e00bc1e28b8f03e217bc2f88abe83e32c040f8858907ca2a6c07382b9044a0f7c1ad82ed0eca0f82176c6150bbe14842d78e770a9234640f583a50d8a2ffc1768b1b0d7e126c596898c87c30f842ac898c87c3185422c82f51fa20e9435b8ca50e5d0f7e58081f10c2a177c403880b12a22afc46d849f08b23f0c7a68fc11a3208440908135025a04cc39f818f2476352477f8ad101c6155c52b43c595162a6c580802f04f6039c18f84c11a4641140f5835b0bce2ffc35b86c315aa0bb61768b1b19fe26320f8c6150bbe2aac4ba8b5916be17c458d86c50d7234645ff845903d6348c5c7402f84f61624017872f104e07f429783410686036419a82dc805f34a413d8a8b01ce0c7c1d2834101ce0ae411285890bc60d0c54a83df1cee348c6cb85210ba22e3c24d8121098e04d409681330c9a13541e28be107c2254455f87c703e2352466d826d005d0f861678be516ca2ecc30882f4878b38f41e2870b0d82438c56a43df86860cd41d283410b1207ac0fe80d90c9a0b7416685c707660ed45c789b51c7a2d141e2c34309ea1ffc5e387af11e9039e15c82250b123d1c00283c50c12171c2e18e7701ce3dec1a1826b8c9a036613580d90b3d039e1ad88cd066a163c07343c597be2b4a1e0c2c508a20f021d0c01508760b1419c840b2242325c73143479e8610ec1a38a63081509ee13d8ff3063a2f9a13dc58915160e846ef920503d63d0c2c985950dba0f142058ad50bda09ec1a78f711602025c80e8cd884f7268c19c90730cbe200c2fd82c501563dd405f801f16ca243413d847f0c910f160dc86d887430b141d083c194c618cc7a1843b0d0e0aac05581b9181a102a1d0cff30bf6298c508427b84f62e3a1c2c3171fe50cae2bd911c865317bc75040ef8b0a03ba181cda501bd0b860f580de85b30c1c0238c38846f07cc15a86eb046d0a4e1d5857f03e6389c115421b90c2075e2c28ddf13da0fe41c884451e7106ee19c82c5219105d635c822a82231e9474740d39d7e3bfc6548e46818336641f68d8c81473bfc77e83ed1be900460ef908104fd003e22780110b0a0b6441884e102ea178c007802300320ddc3488307152a41da007c01109c2161416c883109be028c84281750376178c22985150526003c54a81d6801f06ec008883109c2161416c84df01461454229829309f613e40889027210a05d4060889301a6086c00787570f75086e833858504360e942a8854903d6170c822897911ce27dc03c88b90abd0a4e3078eec8223161436e81110b3d075e7cd813881a705d400884e10b0a0b6441884df09f6145427c90270146178c42481bb0446120c8078f0f0666055406e83a520e6350c01380d30a96075c18f886104360a4c33f8917114223243e588fe8527276c4988a2b0f96283a10dc9f90cfe23a2051c58500220b6405184e10bc6462c30b885f02ea137c853801519aa0b8418340a3802213842c282d902ea178c0dd80a3152a114c30384df214e3e6c28a801500de386a051c58500220b6430b80a3240a45e484440a38b0a004416c81750182138430384df0a2a028c2e185f70a96145c2a483a5043603746be9074843728c433f891c8147161400884e105b2181c26f85150c2e1534181858502ea224c00884e105b203042f18849037611342298ae709f61454676821b1b5a0a4c5fa86170bc60cfc1aa82d5237205543f585d5062a2d34297811d02262dcc4f280a3009a08b433881631ad10c0e00884e10b0a4114767851515cd05d62f18585002221240a580fb0376113c2268453003e428c16c9215028e14544bb81751b2e183c09c42d988be3572060c5e9010e004427085e30b0a212416c8549060614bc2e78ddf018218446e284df0fe2113c22985150c1e27941c243038b0a152429885c30ba2377c2f18339152a09c472180051966167c4cf831485b3021c2a3804d05b2178c2c2801109c2113c81791ef1aba366c3488a9503fd0b66008845f1aa60044043845f018218440f585d90bc6161442484e10c2e151c16c8a95065617542f385ff22e61d9c3b480dd0d720b944e3875a85b3004416c82e18a2a088a16ccaa10021030617080050022030404391cd08be07ac2c2861706ee0b6484487f10bfe1d9c35c9173195a2a5a170c011018213842c285e323161632060c44f1b72021c0f585e30022138430187670d72030454b856b17fe3172060ca95152e15ac61a8583018106c663183550009061607182e0822b045421584331f7904567dc842d1f89039e891859e805f00bc05980ad1cbd00be0178f031d1a3bbc7998163030e1ec47218f54805f063c08a8495019e3a1477f8f2902c606c401783c50d1219ac07341159cb63b1c76581630f62390c768404987522d62008c44f002201242e084bb0b0a170c2a491ef0a2e0e942a581eb0bce178c28381ff0cd2045424d8dcd030a)) (q (ReplayFast.packedGroup 6 0x12ec3548cb10a3d025604a88908197052c2b840958196025431b80950fb6208c03987f91bf21ef204ac07502f201c404a8471053e0d24743417982f201c404a8073053e39c4238834882f305e423886ca869321ac43d84f110e50a7e23884fc82f318640bc42518a361fe210ccce1109905e619e8587171202846c2807510e6215c2ee8ce1208e14743bb40d19b861fe204ac17b0129032e27480cb012b36a43fe86170c3208640468251012a02a420a40cb80ea01cc065910d01a1032e024844f098a032c3ee87bf00e2003c3f68861110e148c1e387a68197131406587e1244d032e19b8c210fb6032c40a8813102e127c43083371026205c038888707ca0f440bc8e82819701cc75281f703da003c3da40498092032c0fcc4c5140d032e024829f0fc222240248d7b0e9e1d3436a81f90fae11d4065881f10a618641a441f99af61d3c35685790f7201c403981f88197032c3ce80710d0234bc3fa40cb91121fd406580490a9a21fc6bd874f0daa370c40f834f069a33a22a6c00f00910a7e007887e81971fd402481c70816153440f804911be0acc03880730fae1ee40f68215059a335c0a2829f019515366e186cf208615343eb92470f71153602481c7081511d66e187f4809311d443d80491121146e6ad8dc2809321cc50384c1098e126c03a851b108e0124764451b89e2117418e8a07098e130428d871b0e1e126c8b1888720ba210a28dc07519c23f74423447580e222442f08a0708ea2a2c26384c110b620dc5c787e107261e54697904b14c911d628d85e108ea1f841c987a088eb0ccc3f090010ff2215c503849b00e2038c697867d0e0a11d480c84c70091146e28d8823140e01c43fc87a11b861b4c34084c11a5e215a28ec57b1119146e2f0833b0fc2125a238c4e50c2e36a20d2c489034a160480e91a50c0907160b781c486a30d4423845198c32278a27ac4eb0bca228a076c0ed027113ce2d282dc89ab457414344c38c5615843158b7d2271108e2c382c5084512963ec8cbc888b111454541b78a4620aa0b7c1b702dd12866298bc088e7117c88a438d871a1c543774299844e02a43cf409f83da07cc4928923013e27f2114c0550531078611481e1180e1932231c1f30a35104e143803f182d0906120916c86ff0cec8744303977a2b6c5cd8b6d08b2127c6b042e188261a4214bc91701c62e6a120cc070e2a0dfa111ca3b01c6231210ec5db1281078e626838282830f143478223222904f609e814103c6003c7f28bbf06062eea0f1c1410936078c2f58e0f0b5a37346fb91cf1b25078e2bd813d0afe003c5f7414183c612845ba81410afe383a0a0c1e309422dd40a08b910af6383a0f1cbbf028232e414b8b7f0af2322423688548283003c09ed01d028227c409e84a503c62f5c30885eb036a1e0a0f1c08703d6050409e84a515aa461c545413d836a050409e8abf14462eba09ec1b5028212bc5ac81e31b96173409e41e3836a05044f88ac114462eda0dac14113e206d425784a516b2119c2bd8bb6836b05045458ad5230e07ac04384f88283050406e80f30482078c54b821d05c206d210ec0dd10aa15fc2338bb683c70504079830303c618440a080dd0af61e0c42a896283c718440a080dd010e07ac0da857b05da29e20dac4a50bd61a745454141893635f42e6821d03c6118c0f58141098613542bc81b501bd118e0f1821d1516126c6be85cd09f20bb20f1c21d1516126c6be85cd010e07ac17681e30a9d087625784a516b2348425284af16b2126c6be85cd028207ac27941418282126c6be85cd0bca037c31b8d35077221a428c821d036a11ca0a0c49b1afa17340a08463095e12945ac80df03d63484279c4f309ea0bb2279ca9721aa29d2231c14115162c0406f81eb17fe1b043b885ff0bd62eca0a0c49b1afa173423181412422383c0da84f314ea263c28dc1ed14110506231849b1a6a0e946be85cd0bb20cf433280770a321d8470781b50dfa2edc0a08ba48a3313d425284f98afe449a27ac57b0afe2eda231c49b1a6235f42e6808720da07ac52c82ed0616118c2308a8889e70bb44b1878289ab279c5b543dd9b9a287c6a283dc83ab094c0ea444597fe2c02216c33d0c5646fa215c2cf0ef244d21afc0e3037f07cc172835f037e1afa17ac1f105a7003c1a340d3a0c2130422285850936075c21584c712f62584216854909e61484069893907520bd2069c5850a92170c3048135025a04840998a490a42075c24d82d30b0a1524298852109e615440f582cf0be6419487186b70d7e18ec39584590a22034c4c242d3929225341d482d2885b25ec0eb858509360e942168e770a42292426a84f305a60bd64998943127217cc1e882f50e1a28942788935029a24f2169c58509e6075c24d82d3129a255c22c857b21990b4e2c284f3093617842f982cf09ea35cc4c2871112fe125c0a680fb12b60b4c49344f5935616ac4c344f38c26184485b87af13311356524893712d625244b784590ffe184426a442d874a126c0f5842c89ab1c242da442d92b2262c4a38d950ffd10ae26384c1088a25ec4c588a112e210b44a340d387a2034c7748f4d1c8e192c0c380b30f0244dc0468ab91ec23ed4279842a888b131c2c2831d098218247f98278887b184c3d5442d81c610b2219cc99226910b62548009075220a20b6c62f02d9) (q (ReplayFast.packedGroup 6 0x56c5e9808702b62f4c09886030ece1ae454081eb17fe2bec565876f0e560fa40ba8b2b003e003c4828009178d05d618b87d3069621040be415b82b605d42608b8720be075c08f8bca82eb21840adcbcd02b62f2c0ba8acb0fbe2f1c3c68baa82eb266c0ad8bcb179a2a040ba873f02f1064e109817503e61dd20bccb3d1755056e5e6899b07d21614830906515962eac4b087ca826304c45e984a7175504c64cd849b02622b2c0ad8bcb175621845e68b3d0e7e05d4540415b9756128c0078bc682631f7c5e384a31755047e540899b023e2a045a98bd2823f266c08f8b5d075a04c4565905f179a247c5d541318526266a08fcbab08b2113c1c49057098e2f1c56585f5093a2f346d8863c822f131c5ae41079cda095c12c8f16816f03140008dd51cf601bc3078e45007a3c847bf8eaf02b63e3c0bc8f87085e041c32c8689022e3e3408f81311db6063c77b8d15019e125405780b7191e06bc3768f6b04a60d9414482ca822f0e2c23683eb09fe0f5c76d81171ded05e6037801902f2409a0adc06f0032056c61d8f8682b7183c6ea8e4500de005401e815b03263abc7bf8f2103a6126c23683eb1a6a25ec52981ed03e627bc3978b6a82b73dfc73d816102b5064e03780190872064c8138f8682b70f240ad41939c8a3dfc307819303a70d147c6419389360fac30680df11cd05e67228f7f1baa39ec21a815b883a3e22083d0e1217e1bd47c6811f020e3b6a0acc4d519e503467088e470aaa395204ad07719aa0b82049cac522da264a048c4391725023e0ad8159002a13ca03acbff20f6447a039c0dd13b901c62ee861c809322ec03c89c8800301cc049808f0ece1bec000819310a10006039857f00ea01c437d90050e3201246a980008093024c03a845708be13444374001812600040248877012a180c3b3867b0d9a1c6468988630f320534048409380e600040498d7a812b04f40004073911a000403980938e921da404540738126221c441800100920d9400285f900ea01c403985e30a5a481410f80d10c320b5404a88fb1ec629c474440d180ea01cc85688311ec5025630b85850a5a145c6ef92050bc600040248365000a17e403a807305aa0e5c2328a7d03b23d8a049c07500e6149c2bd85748093024c0248093012a1fe2049c093110502560f987bc8127003c049800110e621ec70b886a8127024c000809510861fe43de8fe710f6003c06881f30093012444640d18002024c06885eb10b903462ff8000812b20bc00080d105ce03dc05a8095110503464178001016a07ac40880950402074c03987f91d4a208a04ac07500e2178c2288585072630644188e88812720bc3b380d101261a940388073012a06640bc87ed0fa248441e3826682f31d1c352807100e635ec3ea86930b0232ac13340958e8e1b3433d80951af605e410188151b861f8a101c6fb032701d46ba417980e205343cc8a971a5e214204ac0710fda02544268d2f029a1e5a049c7670e32000403a8179042a024c0c980f7043221b20c9c07500e21f4c1a582030ade080400388a50d8e29f40c98c5914b6056210ac7670e321d1c0008251042a03da128c07310da21f47f585af065508560bc81eb0e8e1b343998d7b0dee024437586190faa001c3428b89088102563f68dc31035024e38c86cd00ea024c10a8dc30129085638c86cd102a370c0494179816a0002068c0d102f2085412882630002021c007858505de09bc0dd434989a61022177c5850bc6462c03a807109ae3a22131c15517d909463b3871904c6000404381eb04a1098e03a87e70fd1094638c86b900ea438c402904909a108d600784ec842b00042c2878b042a254c043421580ea01cc7b141798002021c0b3c34b0fa60ccc2b78e2081a3208c3b386cd01a102566708818812701d43f18ce10fd1024654b8dc31039023e000808b827a180a024cfd31b6e35ea000c00100921ea400080490fba0d243fd82510f8a01c40398dc103da1af4224914c8003094404a87bf04a202543d1847104a2025400087cf1a2619f4382889101161f0c67387c91d261f32045c251012a11c400087cf1a2619f4821889121c6213c11581eb0f92348c3e84001812a0944448808b0126023c048800f0fa21f7c26287c310c20b3c3d18887045607cc10985f10a461af435b873722361d043618e590a8208d42ad82ef0c360fb400084930c7902563de847100e202540b386810dca311204ac09503da11c40d58a8b012a07b40f7800f0fd9025615a834908e20254038807304c61a9c35590430d02344c23a81a70ff234bc10a82e5101605e4400447588921b8c62243c783da1ed210ac2cf00e201cc15a81ed04290946128809500ea01c443987a108ea215c67087210d060f1a23ac47510f602543d0825110e601d4038886b08ba134438b8721034e1a0c0b4817981ba05e223ac0950f420124128807500e221cc41781ab0e2e117443542518ff209444118335009220bc238851b10f6344c23a867d10ae1c14071901910d5146e1288823066a224404a8dd90fc20a7a23ac7e1200111c604a87a084a3025412887a086934184448425191220d24238887b1b7a0374128447180e2215c06886d30d020f1e69787f886930d24689867921e603421a4c891012a0124038878f0fba370c36986811a5e05a44e18824853f1384611417989ce) (ReplayFast.packedGroup 6 0xf6402083a515161324830807b177a1164170407b8936003c545807b01c643d41678671059901ee470889911ea1f2c46140298ba200ec3268243066a14b429785c30a42173c30c82b9019a003c2c485e304a605840a68dcf028a05246e6802903fa01fc5f6895d0aa201f4091828707c6007c1d28a8f0eae01042139061208a05c4842849b1bba06a403d8a8b17c22e3c5d18bc70e02116c8b08ad480f706c403d80d3132901ee2138d69045a06240d6807b087619541c6829d042906c61318d69054a08b20d4c00f09360acc2c48551074a007c6e680cd04a606c40d481fb039a0934131c0d312d909367d18b551ad208b40c5859c83f7477c7d141cd871e0da436f87031b0d06c65c78ba30e0e1c2c3a086e706d22cbc5868b1f0eca0ca201dc0cd0362233404e83350a5e162483081cd0076055419784ad050a33442a841cd8776007a01dc5e3152a003c01d846709d900ee2f181b1019a23348308a95001e00ec20f84c88077029c066809d001e07342f18a95119a14bc2c4843b0b3e07ec17b803b09d906c62e8852d0b8618642f1920f0a5a0cd42e8858f0b86033400785890b3e0b1c5898d3d06aa06c47b890570d61085e24d825703aa38f4165889683ab003c1318a8a838b15ec5fb41918bb22c248808a96822b183c0e6813681d7178c2768a94810743e47b3801701061352066c38501d60bd42c485e3067204547a182ab058a03ac00f878904de093431881eb08761b74007827b0322094c1a384ed234611546ef846906ee11fc06284ad019a1c9c4bd89b3095e42f20d7cdd50a69045608a80eb97da114415c8f43002a008c21d80eb0d0e25540d782b102860d8a0d7c43b03220ce42c485e3074229a2075cf4308762fb400a82b908a2064416283390b120aac0d781c518c603ac1e041af8556003c2f18083049a18c42768d810b2d064616283390b1203ec0c882a903aa11447ba90f906a606ba0eac589001e06ec7f98317035f33740c8c33901f6108c0c88f4305563f320c8c295062e06440cc8589143a0b4a0c8c589058a003c2be9234822b003c2c481ba80a3003c159826703d6014458e8a4b164206bc552874511a901460078051015a38ac5454051801e0acc02880ad852e0c0a028ca8b17fa22da015c58503f6197c14d91310b0a07ec18483e520ca003c0b084e509fa00062cd8e2515fa126408880d104a6109c0c88051005602b403d8655042a000414e8f56814716140fd830907ca419400785510a9244c42e485d10b861824822829b024204cc31784e51bba0cc441884fd0c8e2be402d80a307a2166c71281891c8e319408a82171e9a07547b0430987ca1614832800f0612139427e8fa30eba1d942cd8fa48613198414dc58521321a7c12c41a9858a2c7415c85891c8605841298e770e5e0c1c6cb85c30a5e0104014860907c6048412b8ddd1ad208b42cd81ad035201ec1c68655042a0a6c14e8f48846b0cd430c8235107505d60fb817485e73e8c2848ef885df28d45ff42ed8ece022a049c31f01250b8656780f512110b36007894f01a62542165c00f01a62262144c8c111a6225c45388b1146623e2133caad11c629745a48b5f1d722c3a131c0d312750966712859e84af003c5c780d312f9026604c8c8b246902f663480bd194215420fdc75321821542078c5850a96003c3a984b6812f025c17580f101161d9c35c852d010e07ac2f185f903f616c412b8621211e175212bc08703f609640f580f101161d9c35c85b11bb2095a12cc5fb012e007a12bc52d0bc617e47be85d50ba60b348b58486812f14b412c82a7074a03c404381fb04ae025c04587670d7207ac16f82cd0b6616b42f185f90e0617643a8813d08de11ac0078465171e385c820425984b203c404587670d72021c0f582df0b4e16cc2d68703027a377c1d28b6914d5096604587670d72021c0f580f105ca03746c0862b180103c629682591ffe14b412c80870bf2003c2c28ddf151629641bb8517212a03c41cc91df09fa197c7e78f8f05e6404212cc08b0ed2176412c85771bee1d6a12cc08b0ece1c0c53c8cb914de1ffc1d2917e82b7022c3b385d90ea2184c0ad425783fa021a128c20101bd08a617685a10b5a43b2000c001045101a6000806881ff000407f421f800242aa10cc0011bd90856000872c8407000431f41e18c5a152c90285311c85074e1d781be8127024c5fa41af962e12a4597419596760ebc58e417d919a06520bcc3ab0cb505d62c0853e82633754209411f83ee150a08bc84b229d041615c8585020a3d9c15f859e801304c45e9811700122d7408f883f17962a040ad8acb10c22f340ba8a1522321af439b88a9133505d60988bd300122d7408f883f179615fc08b8861179a148c0ba90450b8218345038b2b178e2a040ad8acb0bbe2e2448281ab18ce2bec0f0899b03e6084c69687ee82eb00242278b5c823f2e1c08f8bcb001e2e1c5e38bab093a05e40ba899a82f32a042ef90431b9a2f442bd875a82eb056c56585f302622f4c08b811f17962a0416790e31b8207ac50a8d391e7e0e946e685211ae5045e0988bd30012045a0adc13117a600241c48b5c82632a040988bcb010e07ac6e6831917a104c6184913c8013266c0ad8bd300122f2c5a98a808013056c5e981310c061d9c35c800902ea07ac8718a8082eb056c0438bd28013))))) (q (q (q (ReplayFast.packedGroup 6 0x283c56381cf14f101fe4e08bbd00f71d947d2402f805e00a42c2859f20c2086c21d800f03b618dc45991970812163c3178051098e48d2028cd97208a33542e28de0805f16142cf8029005e079c124402f80521614830821b005e0c745268e3304f21822017c02920c20d6c2c281db0b3e00bc02884c720ae20c46cb85c519aa137c45982fa80a316142cf843b001e035a017c02f00a2003c2c280e680a300a42c2859f098e365c66a80ae805f18bc014906106b616140ed859f001e028445980e7098e365c66a82fa805727044ca4029801e16140668001005600a42e485c30a5a426430481050636415c04b8f7118f6151c1ac80a301cd00a601585c3208a1824099800f019a00bc01585c90b86411430480d300a213b4000807b0b12308c03f8029026a0ae42968e43011e0b1c15f827104ee15446948401025a3dc4830845506b2024a047c00f019a00bc01585c3208a1824069800100f6162403f8135057214b472187c70f0a41842638f7118f60d6404740d38056170c5ec40978b12154415c833d19360b6203fca4900fd014601585c901f6034c625800100a20ae42c48551120e130a028c58901f6034c01585c90bc6400400081051da6170c8228609026a0afc159849b057214b472185cf005e03340f5854700f632cc865809705fe054482b81450796014406c8bfd192a234489b8aae81b3036457c86470f962a9a06cd1370ebe291a069c02b0b92170c2e885cf0bc618bc014839f09bd023e30490450936418404780d304c625a43228896811f0f844688f6c8057023c2c4854b005609c4830859f0876003c0f880d798f6165a047c02b054e41cc19e8001019a003c200845101b22fb2015c0cd054e0004015808f01ae2fb4007840120e6114406cccb301aa2cda06bc00f205e26ea057c8b302ad023e2c4808f11562f62047c589054e11ec0158001107e41142fb80cd020a0d6c800800f1ee2023a015c00120c2162406688310a32312c057802b020a035c831859b02f60a0a06bc14317d900ae430802a815f418426381d700570a9c83980cd06b616242a5800f01ce0afc015805b0611025e29782b90b1212b401389070aa100be000800f20c200ba03fc49b0c2a034c1318991112e15ec6f8407b80022c24918807b0bbe000401d80470b1201fc24d90451b2e17dc0f5875b2086438c54f407f80f6177c000800f160200ec02380cd00fe0acc5728df1071e4184468407f80f6000401d8047019a16242cf878903d62b942ef800f160237c461b82cf20c222fa03dc001148900ee00085d90116021c3b481eb00761d6c1148a42807717ec023800f010e07ac000803b0bb201ec04b81b50fe201fc66c923080ff022c0c88766808f07140008cdf007616240238a990bbe187436a8b0b225e07ac79f85510ba2170c1de8d43021214ec193834104720c540f08560808f0004023407b9612022c043876703d61ae43a8901517fe1084172404795322c2458581c5123a2a0c5d0403b819a000418f800506b61b22014c439001e3cea000c0010572003c27e802917da005401185d68053000400dc00f222d000606685890052152c153803b008e000484a85c70bea17e4350831f000a159c2c99123136641cc9164001805200ec02382a7074a16242a581eb066a1864066800f04a6258403d807f01ae0ddc06d901b01b241cc0738331057e44c42e390850c124114096813301d600ac11a821702a634f4213801b1e923a8c77980011cd5006e1098211155e34340c780f9003639f47598ef9015e01a207ccec71dd23a5472d83d102c6230200dcd0d0036376c6e48cc71be9006e0c78063043201a485f8e971a92006a075d131001e01440a683090eba35e468640db863e3d3a06bc3350b12145c2a580d905b901fe066807b00760d84466800f08a901ee01d8029054e16242a58619001e178c16a807b00fe0ddc1ca839723920c0417c801f099203e409d407f86ae162428b82a70a960cd430c80cd001e178c256807f0292036c06b80d50a6604541638c41050501fe2c480d90a9501ee16a8589005209ac2a54047866a0ae4023822505aa265a023c5890a2e0a9c19a82b9008e42440ef833105ba0e442b440478b12145c15382b90ad900ee01482a7076616242a58335077600ec50d815305523dd201dc3bb0052003c7ff80ea805316242e8852d0076193406c85c30a5e00ec01486190bc614b42e785d10c9a090c023812300fe2fb40aa837b01aa035c066800f225608d439e831f153218d44638eac808f1744296803b005201ec06685c30a5e18642f185cf0c9a090c091807f008e41843049045026a0f8c2c480d90aa204cc09684c1066a406c007823501ce31040a982b31a7a0514049c0930159051606982cd03aa098c12b8eb9112d024e6b4843b01260e32056c0ad1525024e11687650ce200060b1800080ff0334002837b1436021a023c0cd07c60cd415c800f0b122fd403f81fd0aa20ef40238b4109922d0c14382b317fa2a147e0407f97ea0f8c41086e1062a1cf418f809324062dca03dc52f0a5a0f8c01485d10076193412185c30b9e186415c80cd001e16242f1812300f6208418a800500fe411406c84c1060d01fe5fa8b6313422ec43e58ad280f7003c2c481fd0aa2021c02083bd00f641145a18e6f134101ee007858903fa15441de8b8f002a) (ReplayFast.packedGroup 6 0xeac044400b80160a620a1c00b11d9043e005810e8277002c520412d80160e72091c00b092d046e00586688233002c7f4411580160bf2084c00b1059041e005908a820b002c85d40fb801634da07cc00b047503de005837881d7002c8c540e98016465206dc00b19090366005863081af277468b892081a72a641688b0a818f451c68d81df044207fc04d8a66805f0b2479b4005805e0012060c4bb03462782017c867018e03dc04480d3005e037c0f580c1095e461c56640c181be07ac07b860115b100be06980c701ee2b640448bdb1fce1d9c38184af0bda00bc05a81eb19b22c1427a814d01822e52069c0d301ee002c5f784e9038e0ce42c388490cd2422c20580090052143420a820c81a7031c07b8ef501be07ac8c3831915ad031e07b8a9081830c4c00440b99bd21134282406d8756113c044403f8b022a3201cc3ad011100de0058a94806b06ac28740318afe056a005c0d7001600c46b686250c5204a409a811d0c4e0c8c6d78cbd007236d2005c0311ada189431480350bc6080401f8cbf0252002c26a811d017204bc1cc806d0b6e16fc626831501b100d60368031080a030403680370062178c2f085e51b5e00d41fd8d0f1b1a11b45bc8a6c806b03046d780c701ba01b46b68031023a00d422781d080db00c400586290c4a034c438806c81a7442c018406d806237540188d6d025204d40368089006e189c31485e10bca060c06980db01d233146218d0b02c6235c06340e9806e178c2f089a681b7002c6398c7d04b6395a069c0890bc2179450086d1191a127c506406d9ada04bc01840379ada00c409780370182037406980d91ada00c4036811d088e16dc2df8c4d062a0abc5c940d9806201b46b6811d026a002c31485e103c631d2069c0c10112034c6b68031026a36ba069c4a7018d03066b680e9006100de6b68031006e030409a85e5006204a480e8c8c8183030401886270c5203740c18dd51ada00c409a803107fe036a060cd6d0182036406940db9b6a36bc6cc848b018d03662f285e30912252a069c6270c52189419140c1825200c201bcd6d0062189c09a851e806300c40cf8037089e327a01bc03701a6036201bc0370182036601b80890bc617842f291c1183a04f443c4037806e30a401885150f0d00de01880d3006e110c28a8f3a81a702242f185e5077e0dc401885e10a2a1322026c55517e900de2f185e5077e022406d8dae806300c42f185e5077e00c46188d8d0bca178c04483ed0016189401b859f1b3212cc11782311a56046c687403780163562018cd6d186200c46da840107fa0fa4090812d0c4e18a43128d991b1a32f4191842f092a00da018c0311b5e113c203804d01a6343a06bc00b0c4a167a018c911006236d422785e30bc217946d78cbd091a03641d78b7e806336d46188d6d08a2113c00586250b3e00c46b6811919d500c64888daf00161794284803109222e3c545864f01c61a2c06b811318fa0d9c32e8c8281af062c0d940c384462ad2060c437011230bc06d40afa10a383409c404d809a178c2f291068017166c00580af0112030461880c3218201bc6c6801907c636641f591c31b5d030600580af0ef630c40618dea8017030405785e30b7616dc61983e5086e0094005859b0aca0a846018e2510ce035a060c0af0112178c2f283bf0181036e1f88d8c81b3415459440d38bc617842f288cb160607440f99055177102be05783e90c4e18a431280d305ce35b406d8135026604b40908c3119d6129419140d3889e179462b85e313e241542fe87670d72034c5458acd133a37040058a1681a703ac2f28c570bc627c482a85fd0ece1ae42dd85b70b7e16f407c903909de0364321843501f6263c53a8ac10fe6370447b8a09028e0af406940fb8bca315c2f189f120aa17f43b387031bce03742f28c570bc627c482a85fd0ee21b9c3b7872b0ece1b3435c86270c52189481c851101b2069c4d48a9112962b640c1814d1b820df45828a27106602d40ca40f98bca178c4f88b9481d717942f189f1172a17942f189f120aa315c2fe87670e0603ac3748bba81d717942f18b8f0ffe2eb206bc629062e035c16182bd06a206e41c040e7875e150a057c00b015d036e09e8dae81b3178c2f0873d13e21daa06bc5e30bc2080455840d38016178418f85e304022aec67d40af8bc6178451c40a189d202ba044c0a101120c6c044900d01410226050801b16d62dc42bc8a61155e0b3c0448ae1186d03462a98240815f186476a40a3827a27ea050cb73014217640448a55011502865b980a116d61764044808b0ece1ae43a8857b00022a5c1778ae881432dcc04587670a6e17640448f40812f022c3b385d90ea2186c3088229152d025609a80b6809f148c0274093893e2a1a047ce6d020e095473a405184e602d2017c007016900a619d8310803b138c22f8cd5134a025200dd061003638cc10d8029003a003c2c2802e8037006c00e402f993e02944598258803b007452680291c660c741788608803b41840078029005e1d642c2821b20ca00bc0148c8b1786198c2639057017a20c46cb85c70b8607ac83b8cd50a921a7c4a987631b760434201807f003a2be402d84991d8a023c049848b1a95007600e83310c5e0142049c5551ea604440688a2d0851023e77491b7011e251c8438d9112b1023e7e0848d0956)) (q (ReplayFast.packedGroup 6 0x8cc3f7409795162c043a1912e81070d246c1407785a20b3c0da404d982605aa009c013009a00a400e81d48027032c0008611012e00a419a8587065e020c13f828500ee0acc05f8012810700a41a0804d03d6032c000821b012e020c05fc14d017d020e1288e41185a020a05fc0090002025c10d804d045a08842678e510361004e72083410c3a3f8434181ad002605a2041c083171d02ee0008251019608e46614083963a0db40ac4063814e3dd2026c587066a1864026802900c60d5c0d0831f089e03e409f40638b0e0cd408382a919d1013602680630052069c1a0800104a220e40fa80cb043615e43bf404d809a018c15983410002094401480cb043615e41c781d480c701340cb8029228501562c386ae809b161c0b9859e8053161c19c8029000a0b147a18ed3089a114c15580ab037a2b74041402980220334014823104a20b142c380cb029614947a181bb246a162c11c80bf0ae634fc29a403b867203342c3803b035d00461c281990672013427391530212032c014860b0336002419c82c506ca161c12990b10a1a00446ea84190dae1a5433986b306ea0a3402a840f21de199c101404d80c600a419c82c5019a161c05d8109069e04c402680bf019214d426a8007199e043420f8138809b0b14014804c81771434841845480c7102c01481c9058a01362c392348053032c7a1804d06720b142c3844b2186102c0148639017500a619c802901b205bc0bf8de3136d013606682510a4a113c7a1858b037201340318009045a08bc38e41b98b0e11447a18595089602ac1628339010606e456e401d8196011c1288579107218443ad8257003a082c545825508be138c89281f303cd0076023883901961844128857902460d9412b801d0112096c25186f084af13bc669822c803b032c023883904a215e409186110ec21cdc30e8683097e095c0658d7d164603741d28de51c6a007212dcb27041600d40c54257845a073c12ac009019618443be871f1f61048e0d880cb008e09442bc81230c22034c61b81f303c5048e02388390196073c0a68009045a0d72023c0ef008d01160d58122803b00740224251803a2fc2031c01d00c5034e00e80d2808f00740234049803a01220e1c01d0385093600e84a0849300744074243803a1b42120c01d0de508ee00e8aa8846b00745fa4233803a269a118c01d122908be00e8ba8845b007439e4229803a337a111c01d07e5004e00e801284430074320421b803a36b210cc01d2281085e00e8ca2842b00742584211803a12d2106c01d15ed082e00e8bb083fb007453b41fb803a227a0fac01d149d07c600e8a6c83cf00744d041e3803a26ca0f0c01d1401077e00e8a3083af007456941d5803a2d020e8c01d1615073e00e8bc0839b00745f341c7803a2b7a0e2c01d174106d600e8a9c8367007457741b1803a2a620d6c01d11b106a600e88ce834b00744b341a3803a24720cac01d125d064600e88ba831f00744a2418b803a23f20c4c01d1311056600e88f08297007406687f6819700745fb4097803a1fda045c01d001e0ebc5f8408788be0022028c0511dd500ee6ea875302b100c616b80e30ce900760188097010e007404587670d7200ec0c4401d810e025c0a58031000200744e391e9079a038c0fa401d8062000404b808b029647d42338089061600748f4876f0e560f742854087829600c404380010c6d021e01885fb012e022c3b386b9019603bc0438ac90849032e018809701161d9c35c80cb0313021c5b38ca5138d032e018814b0bf6022c3b387190d72032c043800903d611142348bfb23e22efa04bc031010e07ac04b416b93ca02220a5c00f006100760188087003a00ec22f814b16220ed4256401d806217ec077801c827b371464f9214803b00c40078031010e00740a98c9f19a500c60188a91027a00c45dd85eb0bfa1d9c8b78bee81bf2fbc5138b051676099454840a39ae20022026c029171100c64f8808b0ece00c40f5816a806300c405180df067a01320b5c36b1259058e26f8008814712240b180a30af228ba051c2ed0bb2028c584875082c70bb40d286eb0cae168a0b0d1731405056e1d283ab1abe022460d80088147028c29b8250820b0b9c1d78af0816b15fc33b40519e02331c7454045a0de22ea014c33b0c3e00a4162827f03820c3c66e8382805307041fc81c10c42185c30c833b070600a4137861f0ffa03346714005838e13a419d82b7078a113c0668045122a001405a8317079e2374028827502090116066844f078a0efc08d80451baa1a620abc49f011104ce1d38c5e82470484130816a80c70584031412184be3c2433e868120861b94172825d06dd01a622d84cc80c73274026c5870245003604481f3075600346818c6e801b02240f9857f0756151439c86f9001a0fd424d873b0d821cd42ed8537077e0b9406e8d7d1abe0022006c53703e602241d5857f0a8a055c0ad873b0e6e1db41f7860302c6003434d823304163c9478e83bf0982166c79a8567009900360b181f301120eac0ad8063001a01840ab853705663c8479287c7077e309c23b847d021e3a6c79a8291086204cc09084bb1de23b2c63d818704420b9c03441638112056c1f781f31e61056e04481f307563ca40abcd291e49054645080f508b226520a4c3a90111051e1d4889c809f11742f7804e828b) (ReplayFast.packedGroup 6 0x1174206875b1b161d5427881d6810b186408d80850196000412881230bb6071422d80cf1ff9014e0d880e3034500162278053000a07e4007802904a208cc12182010b020efc11885451e3e1ce439d83170dfe1b040e190e3020502ae21f80b6814307c40f081ed0311001606e80050302003c050819f0156237c084814308a6113428a902119da318c50382ad0f8e0902084c19f20e2005485c40ab85821042050c4e901ba0cec00281812172049c00a80a124b2036a050c4e901ba060400290b9002a4084093844d08a6223c00788df033a318c05580a1055a058c8b385c51fe20902029c0dd0d1e1aa40298472820f2934801410580fe058a081c3df032103f612881f3036103be0ca818f226607ea073c01b13510366043807f0905033e0e684f1039d0336007806d04a1019e1f4806681930fa410a40c587d20842044c3ef011103061e880888173128c04440b789961052058c4cb082d0286265815e8127132c0ae400982a60022048c4fb001102360aa8008810b0534004408389ca002203fc4e300110186270800880bf185c00440579eb602e2029c4e70181014600d80ee806715ec065402b819a0184028802b00fe2c9c02f9061003626545078bbb1a022b1a015c0c50c1a0474015803300a6015c626807b9f42123c7714057945a3bbc2478fce80a7031400d907320c20334081807f00562204306811d025241142e284850066014c21d80572186270202bd0450b8a12146268f991f263ac4236898a80a702347ce8fc11dd205f45754033803641cc83080cd02062204062860d025241142e2848500f6023408e859b0876017c042845507d2020c04883d307aa015c51680531ee63bac7a98ec11d160a3c0c6820f019e00cc058821e80a7123c0298eee812317142428fad1f823a1475f846d13fd0236227808907a21f2c0a38fac80f718340949073208a1714242859900fe418400d896900f6113c05084b301f101ee306812920e641142e2848500be006c55d89b1134626a408b898a80a722cc64f402b80fe0334081906100c20364822860d0b8e0234227844b00a60474015806b132a01ec79d849880f728b4082406b8e2a3d643c9402b86b625a403d8227014a327c015405380be41142e29073089e112c1f480c50c1a04a4242807f019a040c830801b01060804035812f023a024c029801b0402171c79d87930932024405b876a8123170c0aa8153048e024401340b78932148c0648153016d03262e184090746148c24c8247004e055405bcdcd1056287a049c01b208a1714316862f067e3d648328c8b193e126420484df1b9a287c0db876a810718340949073208a1714242807f019a040c02f906100360804097811d0c6e014e1ad80531dc63acc7ce8fa11f2e3be4236821680a70164029834315e22be40f78082811b031483080cd00c20364306812920e641142e2848500fe040c02f801b011201bc3078dd5025e005c00a822519e2044404680e7016e03247b88093029a341a046c225022233c482285c5090a006c04680c901fa024e04489ff01260a241d483da811b411400d80890b8e02dc1ad90a10b3e3d645a7857703060234125812b157605840a489cb144e1aec45740f9931625640a8894681cf233422a40d982060314202813500de11e465d40cd90c204d48b14061935a017c830907300360314030844f011201bc30784c5007a34140668beb110a07bc79240cd93aa27141498a20816f3e847ce83eb1f2d01865de805f20e6006c0308089080a415c8d385c50252121405b857f15762f845cd849d01cd020e24e8f3080c301fc02f801b018a01841f4860f010604d405b80cd09462aec79840cd9516286411b8b2e816f006c5f5408387d202da03fc051140d017e0068ff3026a281a006c00d00a3101404a400d818a18340949073208a171424290610b0e2184832810300a200dc19a861900360184097811d00be0224037860f1baa04c400c82850566166c04180d908aa48dc7b888cd00fe03e4004813d020e2c9c5de84ab019a00345fe884512bd0036545898d001a2eb2083c08910c24194056849907a20416774848d1f8103e604484cb01f204145f0875d020e128c7e440d98a260a7c913800901b2337403f80f901120414083840d0ca622145f54107952e26ac0068be8820b3b1424c83d1081a3ba4174898281f32ef4762840d152e26440068bb681b303640668bbc81b302244798093122d017e83080c510c241142e3907300a20cd408180370b0e112c035805f0b1e167c0ce8bc2812310241d1405f866a171c1989121048a020c1d1802680a3017c202860d023a04bc822806b089e41cc2e28129090a41841ff835b04a6006c04880d900aa014419e88bd003627045938bb31f423be40d5850911d623dc1d78f9481b3017c20290450b820a040bd8da88123017c202860d023a04bc82280c5025217041ff844f20c241cc15f859b01220a041368c69085a36a2048d0450b8a12142c3886120ca0d6c129801b012201461a18af915e2016424e8fb31d8204140284091812201fa02fd06120e6006c062806f0c1e375400b8015003200f44e7913b01b20afc2cd8095137a017c2b3835b018a1834064811d0ace01fc182813b112903662c3827d0b3d033646088971162064c47b40c981122be45398af10f36016205fc2510a46))) (q (q (ReplayFast.packedGroup 6 0x460008019009621840b5400f803600060078001008e00ca007c01103aa00040078033005201fc043802f0086004401a81b10432077c0e781cd0476068c2ef80b900f204cc6f84035806601fc04380011ffe44ac298852f14f6472c0388052805f00cc02880008053086401486130002003c0678103005e07f4105818b0bbe00d2017c45d0002003c06781b10bbe0442014c00103a2003c0e781b1019e11742ef909a800300cc008802903be000402481a300c607340e782510bb615fc1148777208e2fec3be8681047601bc0b280dd097e0362014c0490022018c11d81a30066094c03c802f0c2600a48b883a7187e314409280d8805f094c02481a304a215fc2ed877d0dfe00bc1ef4063889e01ba024c109006601bc02481cd01a606c40e8822904a215fc826912f01ba08cc592833d0b96454a024c109045209442ed857f0eee411c2838033039e01bc25f80f301b2033c432402f8346077c03c82330022075412885db074a01b411d802904d20ad40f140298066184c03f808700860e9c2404011802200cc273802f066600a402f80db0066004401780290d1e02440e586c7069a33b2017c0330052004425d868f01220502014c02900220014007825100c6032c2928233005e03340248b34805f003c017825080c73f94019402f80da1a8a00fc4bf08c236ac6278320802300cc008801f011a08cc100802f0196095c0398063127e022a031c04500c63cea039c4db09b900be017801f107201cc05b8229036201dc5c681e2805f007c0198011046601d40178073016e17e404282b30d2e032c114883904d23fbc11e81a8810b00bc00f80330022080403a80b70bf20c5c449808f167204aa03ac0330022007c119825109d6032c0818073016e01d40d881d1248e0b4411e86bd0f6e02143a5841d1cf101d61148033031e049c0d28075010d023600f806f84a2051409d401f805e16140198011240a36fc175801f1bbe14b41bb8517018e33540ff9095160e028c2e28593238e023403740738066004410c406f80fe1a42017c02900e600cc2c2802f01ba04d40ef81e30b061f040d8402f816201cc0198585026a025c1d2800f076e007c07783bd03b639dc298802f1c8601bc91a8e2f05760282058c0730066161404b83b7003e335410381dd01e2028c050c0730066161404b83b7003e003c01780a12469028e19980eb025e01fa050c65f006616141bb800f011a01fc08580f71731025e019858506ee003c051808d819602c406788ad081a3f2a045c087020901ce0198011046a088c10d8033002202fa038c08d004d014e03f80870261011605290588067011401980290116014c08181b100e202840d940718362022c0298103008a01c4014831700ee01cc02f8083196e032c1288233227d01ce0d8808b00a6040c0388045062e01dc1148e41005200cc3ad904305be07ac1198e770a4204fa029c053008a00a40198073039e071480c849d0e161e4436085ad0362077c7d581e280e7022c0e64071808a00a404b820100e606c404b81eb1c8200cc03880450052025c2c2833301d6078c0b381c70b22034411a8ddf12a645e40b68b07236a36ca039c1b1012e07ac022802900660cec1008cd50b0a497c11481c107020e1c05e80731969025e0d881e3012e07b402280b78052077a04bc09719fa00cc02989dc812f022c0198103225e0742045c0cb0116078c00780fd008a001404b81fd08b208fc1284097801e011400281d304a1022e0f1800f01fa0114002825103e2032c351844f046101c6114861d0d8202da022c1b100e2022c02281c50066390430a877d0e12073c3ff849d0399022e045811701760742045c045006607140c281a280e307140d8800f008a00cc04b86c1011618540384097801e094404b883503c5025e00780450066022e0e881850212068a022c1d5038a06c40228117017600cc0458587074a0ebc128855113be0742045c045022e02ec019808b023a094401c844f0066025a08ec1170176003c12440bb866e02ea045c507020608a41d2808b01a630da045c1eb23f208ca022c033023a071404581cd0362077c029813d13ba01140f681fa827b16b40e781e303461274171408b8116071208ec1c5000208a472081b1006604f43ad87050286047480c820c828700cc0a181b0827b000472081b1006604f40a1c053207504f61148033023a2c043ad800f2086094417281f3034902ee30c8c4b021102de5ff811d05c90286050912e810b491c0f68650803b021c03f84bf01b212041d88130802731fc5de4001802601840ea801d000101860308036800307340ea80850346000412880cb0af2086c2ed813c8027004c05b82d50176193205bc00104a2032c10d8085036202dc02985790bb618743608e1d1c7102de0d8800104a2032c29285790bb60cd430c9153016e0074593413f849a08847fb413d8e4a014e02981c48277094464480ca826b184c114807f01d504c606a90070d2104be01082db03b246d43d940d781ae251a095c30d03ca093a093c18f1c3e0652091c1571ae504760d480e30365045e01980830c2613ac7208777208e045c08e91130195047627581c4822f13a4067808282233ff40654109820606c4128810903ee02140658c2d0cae0712084c103010a032c0078251046630b47f281e08207021431b40b78c22) (ReplayFast.packedGroup 6 0x14c241804300ed01ee03d8f9c80ef3e74000807a80db009c02b406b8c5a01da02bc029001a00ee01d84828003044c000404780ae000201ec129000100a60928000803310ec21b80190acd009601c88ee800300448428000802f020c03540158b02047a000c025002a00d400d80170052003c36b8001040201ac0b88177026d000600080291c5e31ec1134017802a009c0078001004a024400b801b011a00bc00a849b00da0b3c0238e4d007a023a023c047177501b65458a9314f22a4410985f10182406429c89d0802f024401280dd002e006c7a3801500da00bc0618039012a3dfc6d08e2e80db084c05640178002089c112809b00da005c7184091806a0052047cacd21be2eb2046c02f003628fc0238ad8810b0034241404d98d60132002c00501bd01e60028a7280ef001412c4075800a1462000d02d000101ce002896880e300141a1406f800a2be2036c0051ce501ae6d4800080cf35ac0004059800a016202dc00500b50196684800080c7415c000405d9bd2000202bd10500010156822800080a717d40004051897a0002027c00506b501360028a508093001459d40458972000201fcb15000100d6263800080672a8c000402380ce1b6c062401d803a000403f805f0e51007e053809d015210e4011400b800a000403f8087004e12041d880d900be006c55d8201002a00fc00f831b024a113c82b88610b8e170c0058c8b0cc604643b1850303d200cc19680da80170004430844f010e017c3e3800b021e04540358045006a3bc201fc129002900b67988e0101123ca2013c4c10001006e0168049003622840138637216d009e000801b114201344c58027010e3422013c00100362284026898b1a121714000804d131641ac000804d131613044ca802d134613c445680491262251c05c8f8b06362564167803f01cd006e0008049009a262c4ca802d13461304006804f01ba036424188ad09e217142e585d30036218482b8abb040204b4013404f800a25c401689a3128e012449881ab024232bc1924049800201344c5804911422e242e58d088093001400089b1003626a42bc8587210e01344c58995128e177c01689a312e201241b680fb19ce25a2026c995005a268c22c849d001e421c8dd89a8805b421c2278001001e26a42bf8947005a013402b898a809b000400789a9028a251c4d885250fbe256416789950be6048a025c4c5000100b6000802d13160ebc262905301f100b60008ce712b212e44ca804b01ba03640168a291359012e2ef91351a2e1af482185a90e6e056c29e404980fe003424d89648087003483c839a803f007c4b9403b99f20002018ca29000100be0008011157a29bc4c5801b172a1f945cf402d8c26013a015ca05000100468308000800f15fc4d7400580020c740038995000e00444c58001000a001c719802f0056006c018402b8076001c017802b0e161b0442788a0800b000401d8007002207e40158a0709360014016403b800e25644048000806300040158a070936010a016d0df171d001e000801b005e001c7f98049000200ac0fc801103da1d0c23182d7005a393404f810113a500b601580110061001e0008e33004a00bc00883650096013410080071b420ce401d82c510b23aac71483731eca00b40328f46809b000401581f31c66012c00883bf1e3d012e0008e33028901267f982011e41011e01c81be800b0014017802b00222602021c7ff1d2600e444d404185a20b3c54f403d8072443a017c00103f200bc404837f067607041c382a31fe618dc7b88362805f38cc000402b800238cc000801b002229bc0158011077e2a44000831d1ac6281c24d857f121500ae00881790cdd00968b180008047380c04540198002089c07485cf1dcd00465268000801b00040158001003241142e28023001a11fc317801b002217dc2758c410896015415f80ae8033000482285c500460044006801b09d6139c5038c27040a400c00c4023800241142fb807f09d6139c3158a070046026401490850f66400c07640238002006c100807f09d6139c55d8893115a00a4011840707ce3cc47998e691e523804796848b0851008e0008a07005211442258023208a17dc2fa85c700fe184c317862b1a521d8c4de802501ba00bc2cf90af21420cc2017c0010036080431590650b361f1c49480d6804700bc03f84eb09ce000482285f70036080455d88ad089600cc3b18023012500d60008a0706b63cc47998f230a120d0a019c001140e0d6c7988f331e463ca42458af8805f000482285f7140e0d6c00d820109ce2aec2fa862b20ca00a463d8e250f8e25a4791402980560002013c0011e4e3cbc044802b1bfd008643080008033003462080010c5e18ac1438ce70036003423f84e700320f0c86081391ee2043200cc00d0762112c317862b050e00442b08d3d0032009c0a79138803301fc010824501250036240900f090a46640088001002a003c27b80dd00fe18bc3158a07001a218445680552402411402685f7004a229409280191ad200043098a07005222d42b18d1715b100a602e89bf0a122a2c27c87728033000450389a9043a006445089a3035625c200cc57f134615744ca40158c1a0002008c0010032004443083b9090a00f46094011802a121401e8010802b000478784eb09ce005423f8041020e3dc482285f7156d)) (q (ReplayFast.packedGroup 5 0x5c8dd4025804e008424d801f002e003400d8175121e28ba00bc613002e2c22011c00d0046006c4878024804f001c000800d000e00445f58adb003608ac0f986bd0e6e02d200fc01f001100060008b9a804b00045cf402380022e5200fc023001a007c00d4023800200bc008891315b20094003800d059e03d487a8459093600845de401f80720d7c487891a803b011c1454007801e008c008801f003a001c489805d0016046c05580748047007c0038913000e2f6c0008007172a008c24e8bba804700040038b950022003400d801d0bbe002c56c861308660b3c07280e1004e008c8d68068804f084c2f8845b0c2611bc61e87010a5214ac82386c317f603fa011c41b1aa22eea00fc001005e0034071801b003a001c007801115b217c4109842b00b2007c5ed8061087a149c5f7401f800200bc00780e31c9a2eea00ec0110036001c006800f144e01245198ad8800f003400d81f3000d005e00589fa801b006c006800f15210036000800d0a6e007410080171576272c54985810a4634443f7401d889e00042c380171516004401a906514de28fc53c8a93042612747a9401780a6018c000800d952e05e4644400b80be005a004c001005d000e0008bbd052e3932000c0310002113c000800f00ce0114005900f0006309c66740038002019c01e80450016403c694802d0002139c0078003006e2aea000c00b0002009c01e808480030004001800f003a002401b800c803b009c021400d804e2aec100802c8013009c006400180a20034005848301aa015400488ad0b8e000c01b8ec30f6602940ce88b3000201ac8da40018006003401b800b090234a4241800100da186419685011a3a036c3e38081158628b44ca40098012022c104801d00a2101c1d88dc4803b0024045807f1372002c00e80270901007600789ea8013007c00180090a05002e2e2802700a9000e008806d0076000c2838023115a021c2338065003a002a011c03b00a2003401984670006013c020808701b2120406e83a50046016402d802900990106309803b0066119c001804f004601bc02c805b08ba17bc2bf804d00e607cc020873080470144011403b804e015402980430006141c0279117004601bc03c80b91f81008e1798fa08007000c0388023008a139c28f8fe509b100a66aa80728047000c038804500ad000e01880030076013c1f28bb3008a019c5bb8e371f4202247ce4003809e00ec028800d08d201542e291d10902000401484031f423b8c71b8ef9019202cc0c38713004619b4001403b809e01dc028800d00f6000401d407b80a2003402a85c509020fdc03d4077809e009c00680550b8a) (q (ReplayFast.packedGroup 2 0x2e004849b093a00840038bbc800300040058a2b075e0052005c5070002002c30980130afe01a2002c00f003e005c00c801d0c6e001400d401d8056009a00cc0270042012c00f8027002e3bd40068011003a2b6463d8f71003201f40f585631b2100660298018802f008c01380210936007c012800b08b6) (ReplayFast.packedGroup 1 0x1401f8007000200142278be08003002c0008005001e001c01f8bea800300140038001002200d40108ada8003001401f80070012177400680010005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31762 : (runProg 6 (evenMask 217) (s31762,get4 s31762 0) p31762).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h52 h63 h64 h76 h77 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s31762 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4331,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5275,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 Z1855 104),Z5962,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6804 u52 52) u116 116),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4690 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1125,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1125,Z1125⟩,⟨Z2183,(R Z6130 u28 28),Z2183,Z2183⟩,⟨Z3456,(R (R Z7014 u52 52) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R Z517 u12 12),(R Z5032 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1379,(R (R Z5571 u63 63) u127 127),Z1379,Z1379⟩,⟨(R Z2451 u127 127),Z6370,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3707,(R (R Z7484 u52 52) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z696,(R Z5150 u84 84),Z696,Z696⟩,⟨(R Z1655 u128 128),Z5761,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u62 Z2790 62),(R (R Z6596 u52 52) u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3878,(R Z7748 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4418 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u84 84),Z5298,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6002,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R u126 Z3198 126),Z6832,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),Z5431,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2245,Z6188,Z2245,Z2245⟩,⟨Z3524,Z7103,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z582 76),(R Z5058 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1447,(R Z5620 u107 107),Z1447,Z1447⟩,⟨Z2507,Z6422,Z2507,Z2507⟩,⟨Z3741,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u71 Z748 71),(R Z5176 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1704 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2938 57),Z6660,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R (R Z4119 u63 63) u127 127),(R (R Z7792 u52 52) u116 116),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4510 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R Z5333 u90 90),Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6044,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3331,Z6863,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z365 71),(R Z4957 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1217 120),(R Z5475 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2284 76),Z6230,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3570,(R (R Z7168 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u76 Z598 76),(R (R Z5082 u84 84) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1553,(R (R Z5652 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2584 u52 52),Z6478,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3789,(R Z7590 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u76 Z796 76),(R Z5201 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1760 u102 102),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u121 Z2954 121),Z6720,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4194,(R (R Z7828 u52 52) u116 116),Z4194,Z4194⟩⟩⟩,⟨⟨⟨Z141,(R Z4603 u107 107),Z141,Z141⟩,⟨Z1095,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1095,Z1095⟩,⟨(R u121 Z2117 121),Z6090,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,Z6946,Z3385,Z3385⟩⟩,⟨⟨Z450,Z4995,Z450,Z450⟩,⟨(R (R Z1311 u28 28) u30 30),Z5509,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2377 126),Z6328,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3616,Z7262,Z3616,Z3616⟩⟩,⟨⟨Z652,(R Z5108 u84 84),Z652,Z652⟩,⟨(R Z1604 u127 127),(R Z5689 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2658,(R Z6536 u28 28),Z2658,Z2658⟩,⟨Z3840,(R (R Z7671 u52 52) u116 116),Z3840,Z3840⟩⟩,⟨⟨(R u65 Z851 65),Z5229,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1814,(R (R Z5846 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6761,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4342,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5279 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,Z5974,Z1871,Z1871⟩,⟨(R (R Z3119 u116 116) u128 128),Z6810,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4715 u117 117),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1129,(R Z5401 u90 90),Z1129,Z1129⟩,⟨Z2188,Z6142,Z2188,Z2188⟩,⟨Z3471,(R (R Z7025 u52 52) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z522 76),Z5037,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1387,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1387,Z1387⟩,⟨Z2461,Z6380,Z2461,Z2461⟩,⟨Z3713,Z7494,Z3713,Z3713⟩⟩,⟨⟨(R u7 Z713 7),(R Z5155 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5768,Z1659,Z1659⟩,⟨(R u126 Z2816 126),Z6614,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3939 u107 107),(R (R (R Z7757 u28 28) u52 52) u116 116),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z35,Z4450,Z35,Z35⟩,⟨Z969,(R Z5303 u117 117),Z969,Z969⟩,⟨(R u7 Z1990 7),Z6014,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3206 126),(R Z6840 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4931,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5445 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2253,Z6198,Z2253,Z2253⟩,⟨Z3531,(R (R Z7126 u52 52) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z586 76),(R Z5067 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u77 Z1476 77),(R Z5628 u117 117),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨(R u57 Z2521 57),Z6440,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3760,(R (R Z7550 u52 52) u116 116),Z3760,Z3760⟩⟩,⟨⟨Z768,(R (R (R Z5182 u63 63) u84 84) u127 127),Z768,Z768⟩,⟨(R u38 Z1723 38),(R Z5794 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z2942 57),(R (R Z6668 u52 52) u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4139 u84 84),Z7799,(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4562,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1070 u69 69),(R Z5346 u90 90),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2061 104),Z6052,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3341,Z6870,Z3341,Z3341⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4965 u63 63) u127 127),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u120 Z1228 120),(R Z5484 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2289 u107 107),Z6298,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3579,Z7202,Z3579,Z3579⟩⟩,⟨⟨(R u77 Z631 77),(R Z5089 u84 84),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R Z1579 u63 63),Z5667,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2607 u116 116),(R (R Z6488 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3805,(R (R Z7603 u52 52) u116 116),Z3805,Z3805⟩⟩,⟨⟨(R u76 Z801 76),(R Z5206 u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1764 u102 102),(R Z5824 u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2958 121),(R (R Z6729 u52 52) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z4215,Z7837,Z4215,Z4215⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z4618 u63 63) u107 107) u127 127),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1102 u30 30),(R Z5376 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2136,Z6100,Z2136,Z2136⟩,⟨Z3412,(R (R Z6957 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5001 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1358,(R Z5528 u117 117),Z1358,Z1358⟩,⟨(R u126 Z2390 126),Z6340,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,(R (R Z7276 u52 52) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z5114 u63 63) u84 84) u127 127),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5696,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2663 u116 116),(R Z6554 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3860,(R Z7693 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z859,(R Z5243 u117 117),Z859,Z859⟩,⟨Z1818,(R Z5853 u117 117),Z1818,Z1818⟩,⟨(R u57 Z3020 57),Z6781,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4283 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4367 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z924,Z5285,Z924,Z924⟩,⟨(R (R Z1919 u69 69) u102 102),Z5982,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6816 u52 52) u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4731 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2202,(R (R Z6162 u52 52) u116 116),Z2202,Z2202⟩,⟨Z3501,Z7046,Z3501,Z3501⟩⟩,⟨⟨(R u76 Z574 76),Z5045,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1391,Z5596,Z1391,Z1391⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6395 u52 52) u116 116),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3722,(R Z7502 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1689 65),(R Z5775 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6632,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z4082,(R (R (R Z7768 u28 28) u52 52) u116 116),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4474,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z982,(R (R Z5312 u63 63) u127 127),Z982,Z982⟩,⟨(R u7 Z1996 7),(R (R Z6022 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6848,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4943 u90 90) u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1175 71),(R Z5464 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2263,Z6208,Z2263,Z2263⟩,⟨Z3546,Z7138,Z3546,Z3546⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1495,(R Z5634 u117 117),Z1495,Z1495⟩,⟨(R u121 Z2542 121),Z6448,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,(R (R Z7562 u52 52) u116 116),Z3775,Z3775⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1740,(R Z5800 u107 107),Z1740,Z1740⟩,⟨(R u57 Z2946 57),(R (R Z6695 u52 52) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4162 u84 84),Z7812,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4575 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R (R Z5351 u63 63) u90 90) u127 127),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R Z6063 u28 28),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3357,Z6880,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4978 u63 63) u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1242 57),(R Z5490 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2320 u13 13) u46 46),Z6308,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3594,(R (R Z7225 u52 52) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u77 Z638 77),(R Z5095 u84 84),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨Z1584,(R Z5673 u107 107),Z1584,Z1584⟩,⟨(R Z2612 u116 116),Z6508,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3818,(R (R Z7621 u52 52) u116 116),Z3818,Z3818⟩⟩,⟨⟨(R u1 Z814 1),Z5215,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1773,Z1773⟩,⟨(R u121 Z2962 121),Z6739,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4231,(R (R Z7851 u52 52) u116 116),Z4231,Z4231⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4646 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R (R Z5382 u90 90) u107 107),Z1113,Z1113⟩,⟨(R Z2159 u46 46),Z6112,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3425,Z6979,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z477 76),Z5019,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1368,(R (R Z5550 u63 63) u127 127),Z1368,Z1368⟩,⟨Z2402,Z6350,Z2402,Z2402⟩,⟨Z3649,(R (R Z7409 u52 52) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u77 Z682 77),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u77 Z682 77),(R u77 Z682 77)⟩,⟨Z1633,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1633,Z1633⟩,⟨Z2740,Z6570,Z2740,Z2740⟩,⟨Z3864,Z7719,Z3864,Z3864⟩⟩,⟨⟨Z878,(R Z5249 u107 107),Z878,Z878⟩,⟨Z1833,(R (R Z5862 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u57 Z3033 57),Z6786,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4299 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4391,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z943,Z5293,Z943,Z943⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5992 u28 28),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6827 u52 52) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4914 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2212,Z6178,Z2212,Z2212⟩,⟨Z3512,Z7086,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z578 76),(R Z5052 u117 117),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1427,(R Z5613 u117 117),Z1427,Z1427⟩,⟨(R u104 Z2491 104),Z6408,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3735,Z7515,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5168 u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1698 65),Z5781,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u104 Z2907 104) 120),(R (R Z6646 u52 52) u116 116),(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,⟨(R Z4107 u117 117),Z7778,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4490,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5320 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6034,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3322,Z6856,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4948 u90 90) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1206 u56 56),(R Z5469 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2280,Z6222,Z2280,Z2280⟩,⟨Z3564,Z7148,Z3564,Z3564⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5078 u84 84) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1541 126),Z5641,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2567,Z6462,Z2567,Z2567⟩,⟨Z3782,Z7581,Z3782,Z3782⟩⟩,⟨⟨(R u76 Z790 76),(R Z5195 u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1753,(R Z5805 u107 107),Z1753,Z1753⟩,⟨(R u121 Z2950 121),Z6708,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4183 u84 84),Z7820,(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4594 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1082,(R Z5356 u90 90),Z1082,Z1082⟩,⟨(R u57 Z2086 57),Z6078,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z6909,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z428 65),Z4989,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),(R (R Z5498 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u77 Z2334 77),Z6320,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3610,(R Z7254 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1600,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1600,Z1600⟩,⟨(R Z2635 u52 52),(R (R Z6526 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3830,(R Z7633 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z843 65),Z5220,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,Z5841,Z1788,Z1788⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6745,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z4670 u63 63) u127 127),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1119,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z1119,Z1119⟩,⟨Z2171,Z6122,Z2171,Z2171⟩,⟨Z3451,(R (R Z6990 u52 52) u116 116),Z3451,Z3451⟩⟩,⟨⟨(R Z491 u90 90),(R Z5024 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1374,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1374,Z1374⟩,⟨Z2429,Z6360,Z2429,Z2429⟩,⟨Z3658,(R (R Z7459 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u77 Z686 77),(R Z5136 u84 84),(R u77 Z686 77),(R u77 Z686 77)⟩,⟨Z1643,(R Z5755 u107 107),Z1643,Z1643⟩,⟨(R u62 Z2777 62),Z6586,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3874,(R Z7738 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z884,(R (R Z5257 u63 63) u127 127),Z884,Z884⟩,⟨Z1846,Z5954,Z1846,Z1846⟩,⟨(R u121 Z3059 121),(R Z6796 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4334 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z5276 u63 63) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1857 104),Z5964,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6807,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R (R Z4691 u63 63) u127 127),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1126,(R Z5397 u90 90),Z1126,Z1126⟩,⟨Z2185,Z6134,Z2185,Z2185⟩,⟨Z3458,Z7018,Z3458,Z3458⟩⟩,⟨⟨(R Z518 u12 12),Z5034,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1381,(R Z5573 u117 117),Z1381,Z1381⟩,⟨(R (R Z2452 u107 107) u127 127),Z6371,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3708,(R (R Z7486 u52 52) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z704,(R Z5151 u84 84),Z704,Z704⟩,⟨(R Z1656 u128 128),(R Z5764 u117 117),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6600,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3879,(R Z7750 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4419 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z5299 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6004,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u126 Z3199 126),Z6833,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4921 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),Z5433,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,Z6192,Z2247,Z2247⟩,⟨Z3525,(R (R Z7105 u52 52) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u76 Z583 76),(R Z5059 u84 84),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1469 u30 30),(R (R Z5621 u107 107) u117 117),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u57 Z2509 57),Z6424,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,(R (R Z7537 u52 52) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,(R Z5789 u107 107),Z1706,Z1706⟩,⟨(R u57 Z2939 57),Z6662,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4123 u84 84),(R (R Z7794 u52 52) u116 116),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4511 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,(R (R Z5336 u90 90) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z6046,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3333,Z6865,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z366 71),Z4959,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1222,(R (R Z5477 u107 107) u117 117),Z1222,Z1222⟩,⟨(R u76 Z2286 76),Z6232,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3572,(R (R Z7170 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u77 Z626 77),(R (R Z5083 u84 84) u90 90),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1554,(R Z5663 u107 107),Z1554,Z1554⟩,⟨Z2585,Z6480,Z2585,Z2585⟩,⟨Z3792,(R Z7593 u28 28),Z3792,Z3792⟩⟩,⟨⟨(R u76 Z797 76),(R Z5202 u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1761 u102 102),Z5817,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 Z2955 121),Z6723,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4195,(R (R Z7830 u52 52) u116 116),Z4195,Z4195⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4607 u107 107) u117 117),Z160,Z160⟩,⟨(R Z1097 u30 30),(R (R Z5373 u90 90) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u121 Z2119 121),Z6092,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,(R Z6949 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z459,Z4997,Z459,Z459⟩,⟨(R Z1312 u28 28),(R Z5517 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2380 126),Z6334,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3617,(R (R Z7263 u52 52) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z663,(R Z5110 u84 84),Z663,Z663⟩,⟨(R Z1605 u127 127),Z5691,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2660 u116 116),(R Z6539 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3854,(R (R Z7676 u52 52) u116 116),Z3854,Z3854⟩⟩,⟨⟨(R u65 Z853 65),(R Z5231 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1815 u107 107),(R Z5848 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6762 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4343,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5281 u107 107) u117 117),Z917,Z917⟩,⟨(R u38 Z1877 38),Z5976,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R Z3120 u128 128),Z6811,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2194,Z6148,Z2194,Z2194⟩,⟨Z3472,(R (R Z7032 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z525 76),(R Z5038 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1388,(R (R Z5586 u63 63) u127 127),Z1388,Z1388⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6386,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3715,Z7495,Z3715,Z3715⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1663 1),(R Z5770 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,Z6618,Z2825,Z2825⟩,⟨(R Z4050 u84 84),(R Z7763 u28 28),(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4453 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z971,(R (R Z5306 u63 63) u127 127),Z971,Z971⟩,⟨(R u7 Z1992 7),Z6016,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3207 126),(R Z6841 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4933 u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1171 71),Z5447,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2254,Z6200,Z2254,Z2254⟩,⟨Z3533,(R Z7129 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u76 Z587 76),(R Z5068 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u77 Z1479 77),(R (R Z5631 u63 63) u127 127),(R u77 Z1479 77),(R u77 Z1479 77)⟩,⟨(R u57 Z2522 57),(R (R Z6442 u52 52) u116 116),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3762,Z7554,Z3762,Z3762⟩⟩,⟨⟨Z774,(R (R Z5183 u84 84) u117 117),Z774,Z774⟩,⟨(R u38 Z1724 38),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2943 57),Z6670,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4142 u84 84),Z7800,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4566,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5347 u90 90),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6056,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3351,(R (R Z6872 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4970 u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1229 u84 84),(R (R Z5487 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z6300,Z2295,Z2295⟩,⟨Z3589,(R (R Z7213 u52 52) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u77 Z632 77),(R Z5090 u84 84),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1580,(R Z5668 u117 117),Z1580,Z1580⟩,⟨(R Z2608 u116 116),Z6492,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3806,Z7614,Z3806,Z3806⟩⟩,⟨⟨(R u76 Z803 76),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1765,(R (R Z5827 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2959 121),Z6731,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4218 u107 107),(R (R Z7840 u52 52) u116 116),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1103,(R (R Z5378 u90 90) u117 117),Z1103,Z1103⟩,⟨Z2145,Z6102,Z2145,Z2145⟩,⟨Z3415,(R (R Z6969 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z467 76),(R Z5012 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1363 u28 28),(R (R Z5531 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2393 126),(R (R Z6342 u52 52) u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3642,(R (R Z7288 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5117 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5697 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u116 116),(R Z6558 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3861,(R (R (R Z7695 u28 28) u52 52) u116 116),Z3861,Z3861⟩⟩,⟨⟨Z864,Z5245,Z864,Z864⟩,⟨Z1820,(R (R Z5856 u63 63) u127 127),Z1820,Z1820⟩,⟨(R u57 Z3021 57),Z6782,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4287 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R Z5288 u117 117),Z926,Z926⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z5984,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6818,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4904 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R (R Z6164 u52 52) u116 116),Z2204,Z2204⟩,⟨Z3503,Z7049,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5046 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1392,(R (R Z5597 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u104 Z2482 104),(R (R Z6396 u52 52) u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3725,Z7508,Z3725,Z3725⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R (R Z5163 u84 84) u107 107),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u65 Z1692 65),Z5777,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2857 120),Z6638,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4086 u107 107),Z7769,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4478 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5315 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),(R (R Z6024 u52 52) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3318,Z6849,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z339 7),(R Z4945 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1182,Z5466,Z1182,Z1182⟩,⟨(R Z2264 u12 12),Z6212,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3547,(R (R Z7143 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5073 u84 84) u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u126 Z1530 126),Z5636,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2547 121),Z6452,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3776,(R (R Z7564 u52 52) u116 116),Z3776,Z3776⟩⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1741,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1741,Z1741⟩,⟨(R u57 Z2947 57),Z6698,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4166 u84 84),(R (R Z7813 u52 52) u116 116),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4583,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5353 u90 90),Z1076,Z1076⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6066,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3359,(R (R Z6881 u52 52) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z415 65),(R Z4982 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5492,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2323,(R Z6310 u28 28),Z2323,Z2323⟩,⟨Z3595,Z7240,Z3595,Z3595⟩⟩,⟨⟨(R u77 Z641 77),(R Z5096 u84 84),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨Z1585,(R Z5674 u107 107),Z1585,Z1585⟩,⟨Z2613,Z6512,Z2613,Z2613⟩,⟨Z3821,(R (R Z7628 u52 52) u116 116),Z3821,Z3821⟩⟩,⟨⟨(R u1 Z817 1),Z5216,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1779,(R (R Z5837 u63 63) u127 127),Z1779,Z1779⟩,⟨(R u121 Z2963 121),Z6740,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4234,(R (R Z7852 u52 52) u116 116),Z4234,Z4234⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4647 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R (R Z5383 u90 90) u107 107),Z1114,Z1114⟩,⟨(R Z2161 u46 46),Z6114,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3427,(R (R Z6980 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5020 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1369,(R Z5551 u107 107),Z1369,Z1369⟩,⟨Z2406,Z6352,Z2406,Z2406⟩,⟨Z3651,(R (R Z7421 u52 52) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u77 Z683 77),(R Z5128 u84 84),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1637,(R (R Z5707 u63 63) u127 127),Z1637,Z1637⟩,⟨Z2741,Z6572,Z2741,Z2741⟩,⟨Z3866,(R (R Z7728 u52 52) u116 116),Z3866,Z3866⟩⟩,⟨⟨Z879,Z5251,Z879,Z879⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z3034 57),Z6787,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4399,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z954,(R Z5294 u117 117),Z954,Z954⟩,⟨(R u38 Z1930 38),Z5996,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u62 Z3181 62),(R Z6829 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4915 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),Z5424,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z6180,Z2242,Z2242⟩,⟨Z3515,(R (R Z7093 u52 52) u116 116),Z3515,Z3515⟩⟩,⟨⟨(R u76 Z579 76),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1430 76),Z5615,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u104 Z2495 104),(R Z6410 u28 28),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3737,Z7518,Z3737,Z3737⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u65 Z1700 65),(R (R Z5782 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z6648 u52 52) u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z4114,Z7779,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4494,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1027,(R Z5321 u90 90),Z1027,Z1027⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6036,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3323,Z6857,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z362 71),(R Z4950 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u56 56),Z5471,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u76 Z2281 76),Z6224,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3566,(R (R Z7150 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u126 Z1542 126),(R (R Z5642 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2570,Z6464,Z2570,Z2570⟩,⟨Z3783,Z7582,Z3783,Z3783⟩⟩,⟨⟨(R u76 Z791 76),(R Z5196 u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1754,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1754,Z1754⟩,⟨(R u121 Z2951 121),(R (R Z6710 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R Z7821 u52 52) u116 116),(R (R (R Z4186 u63 63) u84 84) u127 127),(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4595 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R Z5357 u90 90),Z1088,Z1088⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,(R (R Z6915 u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R (R Z4990 u63 63) u127 127),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1279 121),(R (R Z5502 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u77 Z2336 77),Z6322,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3613,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z5105 u84 84),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R Z1601 u127 127),Z5685,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2637 u52 52),(R (R Z6528 u52 52) u116 116),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3833,Z7639,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5221 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1790,(R (R Z5842 u63 63) u127 127),Z1790,Z1790⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6746 u52 52) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z4671 u63 63) u127 127),Z268,Z268⟩,⟨Z1121,(R Z5390 u90 90),Z1121,Z1121⟩,⟨Z2173,Z6124,Z2173,Z2173⟩,⟨Z3452,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z493,(R (R Z5025 u107 107) u117 117),Z493,Z493⟩,⟨Z1375,(R (R Z5565 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2431,(R Z6362 u28 28),Z2431,Z2431⟩,⟨Z3672,Z7462,Z3672,Z3672⟩⟩,⟨⟨(R u77 Z687 77),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1646,(R (R Z5757 u107 107) u117 117),Z1646,Z1646⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6588,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3875,(R (R (R Z7739 u28 28) u52 52) u116 116),Z3875,Z3875⟩⟩,⟨⟨Z897,(R Z5268 u107 107),Z897,Z897⟩,⟨Z1848,Z5956,Z1848,Z1848⟩,⟨Z3071,Z6800,Z3071,Z3071⟩,Z4319⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4339,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5277 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1862 104),Z5970,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3107,(R Z6808 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z4706 u63 63) u127 127),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1127,(R Z5398 u90 90),Z1127,Z1127⟩,⟨Z2186,Z6136,Z2186,Z2186⟩,⟨Z3469,(R (R Z7020 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨Z519,(R (R Z5035 u63 63) u127 127),Z519,Z519⟩,⟨Z1384,(R (R Z5576 u63 63) u127 127),Z1384,Z1384⟩,⟨(R (R Z2453 u107 107) u127 127),Z6374,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3710,(R (R Z7488 u52 52) u116 116),Z3710,Z3710⟩⟩,⟨⟨Z705,(R Z5152 u84 84),Z705,Z705⟩,⟨(R Z1657 u128 128),Z5766,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6602,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3881,(R Z7751 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4431,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u84 84),Z5301,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6006,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u126 Z3204 126),Z6835,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4927,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),Z5438,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R Z6194 u28 28),Z2248,Z2248⟩,⟨Z3528,Z7121,Z3528,Z3528⟩⟩,⟨⟨(R u76 Z584 76),(R Z5060 u84 84),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1470 u13 13) u30 30),(R Z5623 u107 107),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R u57 Z2512 57),Z6428,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3757,(R (R Z7544 u52 52) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5179 u84 84) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R Z5790 u107 107),Z1712,Z1712⟩,⟨(R u57 Z2940 57),Z6664,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4126 u84 84) u90 90),(R (R Z7796 u52 52) u116 116),(R (R Z4126 u84 84) u90 90),(R (R Z4126 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4554 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R (R (R Z5339 u63 63) u90 90) u127 127),Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z6048,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3337,Z6866,Z3337,Z3337⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4960,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u120 Z1223 120),(R Z5479 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2287 76),Z6294,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3574,Z7195,Z3574,Z3574⟩⟩,⟨⟨(R u77 Z628 77),(R (R Z5086 u84 84) u90 90),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1558,Z5665,Z1558,Z1558⟩,⟨(R Z2586 u52 52),Z6484,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3801,(R Z7594 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z798,(R Z5203 u90 90),Z798,Z798⟩,⟨Z1762,(R Z5819 u117 117),Z1762,Z1762⟩,⟨(R u121 Z2956 121),Z6724,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4203,Z7831,Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4614 u107 107),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1098 u30 30),(R Z5374 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z6094 u52 52) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,Z6953,Z3388,Z3388⟩⟩,⟨⟨Z460,(R Z4998 u117 117),Z460,Z460⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5520 u63 63) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2384 126),Z6336,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3618,(R (R Z7270 u52 52) u116 116),Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R Z5111 u84 84) u117 117),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨Z1606,(R (R Z5692 u63 63) u127 127),Z1606,Z1606⟩,⟨(R Z2661 u116 116),(R Z6542 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3858,(R Z7689 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5234 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1816 u107 107),(R (R (R Z5849 u63 63) u117 117) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6779,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4350,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z919,(R Z5283 u107 107),Z919,Z919⟩,⟨(R u38 Z1879 38),Z5978,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6812,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1135 7),(R (R Z5404 u90 90) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2196,Z6154,Z2196,Z2196⟩,⟨Z3498,(R (R Z7034 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5041 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1389,Z5591,Z1389,Z1389⟩,⟨(R (R Z2477 u46 46) u64 64),Z6390,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3716,Z7497,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5158 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5772,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2837,(R (R Z6622 u52 52) u116 116),Z2837,Z2837⟩,⟨Z4062,(R (R (R Z7764 u28 28) u52 52) u116 116),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4466 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,(R Z5308 u117 117),Z973,Z973⟩,⟨(R u7 Z1993 7),Z6018,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3208 126),(R Z6845 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4935,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1172 71),Z5449,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2256,Z6202,Z2256,Z2256⟩,⟨Z3534,(R Z7134 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5069 u84 84) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u77 Z1481 77),Z5632,(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨(R u121 Z2535 121),(R (R Z6443 u52 52) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3763,(R (R Z7555 u52 52) u116 116),Z3763,Z3763⟩⟩,⟨⟨Z778,(R (R (R Z5186 u63 63) u84 84) u127 127),Z778,Z778⟩,⟨Z1726,(R Z5796 u107 107),Z1726,Z1726⟩,⟨(R u57 Z2944 57),Z6672,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4150 u84 84),(R (R Z7801 u52 52) u116 116),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4567,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5348 u90 90) u117 117),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6060,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3353,Z6878,Z3353,Z3353⟩⟩,⟨⟨Z387,(R Z4975 u117 117),Z387,Z387⟩,⟨Z1235,Z5488,Z1235,Z1235⟩,⟨(R Z2316 u46 46),Z6302,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3591,Z7220,Z3591,Z3591⟩⟩,⟨⟨(R u77 Z635 77),(R Z5092 u84 84),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1581,Z5670,Z1581,Z1581⟩,⟨(R Z2610 u116 116),(R Z6496 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3808,(R (R Z7616 u52 52) u116 116),Z3808,Z3808⟩⟩,⟨⟨Z808,Z5210,Z808,Z808⟩,⟨Z1770,(R (R Z5831 u63 63) u127 127),Z1770,Z1770⟩,⟨(R u121 Z2960 121),Z6733,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4219 u107 107),(R (R Z7842 u52 52) u116 116),(R Z4219 u107 107),(R Z4219 u107 107)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4627,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1105,(R Z5380 u90 90),Z1105,Z1105⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨Z3422,(R Z6972 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z470 76),Z5015,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1364 u28 28),(R Z5547 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2396 u102 102),(R (R Z6344 u52 52) u116 116),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3645,Z7289,Z3645,Z3645⟩⟩,⟨⟨(R u77 Z679 77),(R (R Z5118 u84 84) u107 107),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5701 u63 63) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2665,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2665,Z2665⟩,⟨Z3862,(R (R Z7703 u52 52) u116 116),Z3862,Z3862⟩⟩,⟨⟨Z875,(R (R Z5246 u63 63) u127 127),Z875,Z875⟩,⟨Z1822,(R Z5858 u117 117),Z1822,Z1822⟩,⟨(R u57 Z3022 57),Z6784,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4383,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z938,(R (R Z5291 u63 63) u127 127),Z938,Z938⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z5988,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6822,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4905 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1143 7),(R (R Z5413 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z6174,Z2207,Z2207⟩,⟨Z3505,(R (R Z7051 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z576 76),(R Z5047 u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1393,(R Z5608 u107 107),Z1393,Z1393⟩,⟨(R u104 Z2485 104),Z6398,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3732,(R (R Z7510 u52 52) u116 116),Z3732,Z3732⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),(R (R Z5778 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2858 120),Z6640,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4095,Z7773,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4486,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5318 u90 90) u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6026,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3319,Z6853,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z340 7),(R Z4946 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1193,Z5467,Z1193,Z1193⟩,⟨(R Z2266 u12 12),Z6218,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3550,Z7145,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5074 u84 84) u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1535 126),(R (R Z5637 u63 63) u127 127),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2548 121),(R Z6454 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3778,(R (R Z7566 u52 52) u116 116),Z3778,Z3778⟩⟩,⟨⟨(R u76 Z785 76),(R Z5193 u90 90),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1746,(R Z5802 u107 107),Z1746,Z1746⟩,⟨(R u57 Z2948 57),(R (R Z6702 u52 52) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4167 u84 84),(R (R Z7815 u52 52) u116 116),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4586 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R (R Z5354 u90 90) u107 107),Z1077,Z1077⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6068,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3372,(R (R Z6883 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z4986,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u121 Z1274 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u77 Z2325 77),Z6316,(R u77 Z2325 77),(R u77 Z2325 77)⟩,⟨Z3596,(R Z7250 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u77 Z644 77),(R Z5097 u84 84),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨Z1590,(R (R Z5676 u107 107) u117 117),Z1590,Z1590⟩,⟨Z2632,Z6520,Z2632,Z2632⟩,⟨Z3823,(R (R Z7630 u52 52) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z823 1),Z5217,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1782,Z5838,Z1782,Z1782⟩,⟨(R u121 Z2964 121),Z6741,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4654,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,(R (R Z5384 u90 90) u107 107),Z1115,Z1115⟩,⟨(R Z2162 u46 46),Z6118,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3428,(R Z6982 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z481 76),(R Z5022 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1372,(R (R Z5555 u107 107) u117 117),Z1372,Z1372⟩,⟨Z2423,Z6354,Z2423,Z2423⟩,⟨Z3653,(R (R Z7442 u52 52) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u77 Z684 77),(R Z5131 u84 84),(R u77 Z684 77),(R u77 Z684 77)⟩,⟨Z1638,(R Z5753 u107 107),Z1638,Z1638⟩,⟨Z2744,Z6576,Z2744,Z2744⟩,⟨Z3868,(R (R Z7730 u52 52) u116 116),Z3868,Z3868⟩⟩,⟨⟨Z881,(R Z5254 u117 117),Z881,Z881⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5868 u63 63) u127 127),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u121 Z3046 121),(R (R Z6791 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4407 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z958,Z5296,Z958,Z958⟩,⟨(R u38 Z1931 38),Z5998,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6830,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4917 u84 84) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),Z5429,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z6182,Z2243,Z2243⟩,⟨Z3519,Z7098,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5056 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1439 76),(R (R Z5616 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u104 Z2498 104),(R Z6412 u28 28),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3738,(R (R Z7520 u52 52) u116 116),Z3738,Z3738⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5172 u84 84),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u65 Z1701 65),(R Z5784 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6652,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,⟨Z4115,(R (R Z7780 u52 52) u116 116),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4498 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z5325 u90 90),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z6042,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,Z6860,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1210,(R (R Z5472 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2282,(R (R Z6226 u52 52) u116 116),Z2282,Z2282⟩,⟨Z3568,Z7154,Z3568,Z3568⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5080 u84 84) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1546 126),(R (R Z5646 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2581 u52 52),Z6468,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3784,Z7584,Z3784,Z3784⟩⟩,⟨⟨Z794,(R Z5198 u90 90),Z794,Z794⟩,⟨Z1758,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2952 121),(R (R Z6712 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R (R Z4187 u63 63) u84 84) u127 127),Z7822,(R (R (R Z4187 u63 63) u84 84) u127 127),(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4599 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1089,(R Z5358 u90 90),Z1089,Z1089⟩,⟨(R u57 Z2095 57),Z6086,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3382,Z6939,Z3382,Z3382⟩⟩,⟨⟨Z440,Z4992,Z440,Z440⟩,⟨(R u121 Z1280 121),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u77 Z2339 77),Z6324,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3614,Z7258,Z3614,Z3614⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z5106 u84 84) u107 107),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R Z1602 u127 127),(R (R Z5686 u63 63) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2652,Z6532,Z2652,Z2652⟩,⟨Z3835,(R (R Z7641 u52 52) u116 116),Z3835,Z3835⟩⟩,⟨⟨(R u65 Z847 65),(R Z5226 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1791,(R Z5843 u117 117),Z1791,Z1791⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6757,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨Z287,(R Z4679 u117 117),Z287,Z287⟩,⟨Z1123,(R (R Z5393 u90 90) u117 117),Z1123,Z1123⟩,⟨Z2177,Z6126,Z2177,Z2177⟩,⟨Z3454,(R (R Z7007 u52 52) u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z514 u12 12),(R Z5027 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1376,(R Z5568 u117 117),Z1376,Z1376⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6363 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3675,(R (R Z7466 u52 52) u116 116),Z3675,Z3675⟩⟩,⟨⟨Z689,(R (R Z5148 u84 84) u107 107),Z689,Z689⟩,⟨Z1649,(R Z5759 u107 107),Z1649,Z1649⟩,⟨(R u62 Z2781 62),Z6592,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3876,(R Z7745 u28 28),Z3876,Z3876⟩⟩,⟨⟨Z909,Z5271,Z909,Z909⟩,⟨(R u104 Z1849 104),Z5958,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6802,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4341,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z5278 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1868 u116 116),Z5972,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6809,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z4707 u63 63) u127 127),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1128,(R (R Z5399 u90 90) u117 117),Z1128,Z1128⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨Z3470,Z7024,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z520 76),Z5036,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1386,(R (R Z5580 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2454,Z6378,Z2454,Z2454⟩,⟨Z3712,(R Z7491 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5153 u84 84) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u128 128),(R (R Z5767 u63 63) u127 127),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6608,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3935,(R (R (R Z7752 u28 28) u52 52) u116 116),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4434 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z968 u84 84),(R (R Z5302 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1977,Z6008,Z1977,Z1977⟩,⟨(R u126 Z3205 126),(R (R Z6837 u52 52) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4928 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R (R Z5442 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R Z6196 u28 28),Z2250,Z2250⟩,⟨Z3530,Z7124,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z585 76),(R Z5063 u84 84),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R (R Z5624 u63 63) u107 107) u127 127),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R u57 Z2518 57),Z6434,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,Z7549,Z3759,Z3759⟩⟩,⟨⟨Z758,(R Z5181 u84 84),Z758,Z758⟩,⟨(R u38 Z1718 38),(R (R Z5792 u107 107) u117 117),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R u57 Z2941 57),(R (R Z6666 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4127 u84 84) u90 90),Z7797,(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4555 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1060,(R Z5340 u90 90),Z1060,Z1060⟩,⟨(R u71 Z2023 71),Z6050,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3339,(R (R Z6867 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z368 71),Z4964,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u76 Z2288 76),Z6296,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3575,(R (R Z7200 u52 52) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u77 Z629 77),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1574,Z5666,Z1574,Z1574⟩,⟨Z2596,(R (R Z6486 u52 52) u116 116),Z2596,Z2596⟩,⟨Z3803,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3803,Z3803⟩⟩,⟨⟨Z800,(R (R Z5204 u90 90) u117 117),Z800,Z800⟩,⟨(R Z1763 u102 102),(R (R Z5822 u63 63) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2957 121),Z6725,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4206,(R (R Z7832 u52 52) u116 116),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R (R Z4617 u63 63) u107 107) u127 127),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1101 u30 30),(R Z5375 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2128 121),Z6098,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z6955,Z3390,Z3390⟩⟩,⟨⟨(R Z461 u12 12),Z5000,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1341,Z5524,Z1341,Z1341⟩,⟨(R u126 Z2386 126),Z6338,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3619,Z7275,Z3619,Z3619⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R Z5113 u84 84),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨Z1614,(R Z5694 u117 117),Z1614,Z1614⟩,⟨(R Z2662 u116 116),(R Z6548 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3859,(R Z7690 u28 28),Z3859,Z3859⟩⟩,⟨⟨(R u65 Z856 65),Z5241,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),(R (R Z5852 u63 63) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3018,Z6780,Z3018,Z3018⟩,(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4366 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z921,(R (R (R Z5284 u63 63) u107 107) u127 127),Z921,Z921⟩,⟨Z1885,Z5980,Z1885,Z1885⟩,⟨Z3124,Z6814,Z3124,Z3124⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4730 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5406 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2198,Z6160,Z2198,Z2198⟩,⟨Z3500,(R (R Z7036 u52 52) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z573 76),(R Z5043 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1390,Z5593,Z1390,Z1390⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z6394 u52 52) u116 116),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3719,(R (R Z7499 u52 52) u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5159 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R (R Z5773 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2849 u56 56) u63 63),Z6626,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z4071,(R (R (R Z7766 u28 28) u52 52) u116 116),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4467 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z976,(R (R (R Z5309 u63 63) u117 117) u127 127),Z976,Z976⟩,⟨(R u7 Z1995 7),Z6020,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4936 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1174 71),(R (R Z5453 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,Z6204,Z2259,Z2259⟩,⟨Z3545,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z589 76),(R Z5071 u84 84),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u77 Z1487 77),Z5633,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R u121 Z2541 121),(R (R Z6444 u52 52) u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3764,Z7561,Z3764,Z3764⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5188 u84 84) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u38 Z1729 38),(R (R Z5798 u107 107) u117 117),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2945 57),(R (R Z6694 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4154 u84 84) u107 107),(R (R Z7806 u52 52) u116 116),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨Z88,Z4570,Z88,Z88⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5350 u90 90),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6062 u28 28),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3355,(R (R Z6879 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u1 Z389 1),Z4977,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5489,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2318 u13 13) u46 46),Z6304,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3593,Z7223,Z3593,Z3593⟩⟩,⟨⟨(R u77 Z637 77),(R (R Z5093 u84 84) u107 107),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨Z1582,(R (R Z5671 u63 63) u127 127),Z1582,Z1582⟩,⟨Z2611,Z6500,Z2611,Z2611⟩,⟨Z3809,Z7619,Z3809,Z3809⟩⟩,⟨⟨Z811,(R Z5213 u107 107),Z811,Z811⟩,⟨Z1771,(R Z5833 u117 117),Z1771,Z1771⟩,⟨(R u121 Z2961 121),(R Z6738 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4227,(R (R Z7849 u52 52) u116 116),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4635 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1108,Z1108⟩,⟨(R Z2157 u46 46),Z6110,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3424,Z6978,Z3424,Z3424⟩⟩,⟨⟨Z473,(R Z5017 u117 117),Z473,Z473⟩,⟨(R Z1365 u28 28),Z5549,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2401,Z6348,Z2401,Z2401⟩,⟨Z3647,(R (R Z7290 u52 52) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u77 Z680 77),(R (R Z5123 u84 84) u117 117),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5703 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R (R (R Z6564 u28 28) u52 52) u116 116),Z2735,Z2735⟩,⟨Z3863,(R (R Z7716 u52 52) u116 116),Z3863,Z3863⟩⟩,⟨⟨Z877,Z5248,Z877,Z877⟩,⟨Z1827,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1827,Z1827⟩,⟨(R u57 Z3032 57),Z6785,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4387 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z940,Z5292,Z940,Z940⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z5990 u28 28),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6823,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4912 u84 84) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2210,Z6176,Z2210,Z2210⟩,⟨Z3509,(R (R Z7080 u52 52) u116 116),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5050 u63 63) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1426 76),Z5612,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u104 Z2489 104),Z6404,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3733,(R Z7512 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z739 71),(R Z5165 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),(R Z5779 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6644,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4099,(R (R Z7774 u52 52) u116 116),Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4487,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5319 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6028,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3321,(R (R Z6854 u52 52) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z342 7),(R Z4947 u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1205 u56 56),Z5468,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2279,Z6220,Z2279,Z2279⟩,⟨Z3563,Z7146,Z3563,Z3563⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5075 u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1536 126),(R Z5639 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2560,Z6460,Z2560,Z2560⟩,⟨Z3780,(R Z7578 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z787,(R Z5194 u90 90),Z787,Z787⟩,⟨Z1752,(R (R Z5803 u107 107) u117 117),Z1752,Z1752⟩,⟨(R u121 Z2949 121),(R (R Z6704 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4170 u84 84),(R (R Z7817 u52 52) u116 116),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4587 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5355 u90 90),Z1079,Z1079⟩,⟨Z2083,Z6070,Z2083,Z2083⟩,⟨Z3373,(R (R Z6899 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z4987 u117 117),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u121 Z1276 121),(R Z5495 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u77 Z2330 77),Z6318,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3609,(R Z7253 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R (R Z5098 u84 84) u117 117),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1591,(R Z5678 u107 107),Z1591,Z1591⟩,⟨(R Z2634 u52 52),Z6524,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3825,(R (R Z7632 u52 52) u116 116),Z3825,Z3825⟩⟩,⟨⟨(R u65 Z840 65),(R Z5218 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z5839 u117 117),Z1787,Z1787⟩,⟨Z2965,Z6744,Z2965,Z2965⟩,Z4247⟩⟩,⟨⟨⟨Z247,(R Z4659 u117 117),Z247,Z247⟩,⟨Z1116,(R (R Z5388 u90 90) u107 107),Z1116,Z1116⟩,⟨Z2164,Z6120,Z2164,Z2164⟩,⟨Z3430,Z6988,Z3430,Z3430⟩⟩,⟨⟨Z484,(R Z5023 u107 107),Z484,Z484⟩,⟨Z1373,(R Z5557 u107 107),Z1373,Z1373⟩,⟨(R Z2426 u63 63),Z6356,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3656,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u77 Z685 77),(R Z5132 u84 84),(R u77 Z685 77),(R u77 Z685 77)⟩,⟨Z1640,(R Z5754 u107 107),Z1640,Z1640⟩,⟨Z2772,Z6580,Z2772,Z2772⟩,⟨Z3873,(R (R Z7732 u52 52) u116 116),Z3873,Z3873⟩⟩,⟨⟨Z882,Z5256,Z882,Z882⟩,⟨(R u104 Z1845 104),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u121 Z3048 121),Z6795,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4415,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z961,(R (R Z5297 u63 63) u127 127),Z961,Z961⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6000,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u126 Z3197 126),Z6831,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4919 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R Z5430 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2244,Z6184,Z2244,Z2244⟩,⟨Z3521,Z7100,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z5057 u84 84) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5618 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2503 u128 128),Z6416,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3739,(R Z7523 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R (R Z5174 u84 84) u117 117),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u65 Z1703 65),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6658,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨(R (R Z4118 u63 63) u127 127),Z7791,(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4506,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1044,(R (R (R Z5326 u63 63) u90 90) u127 127),Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z6043,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,(R (R Z6861 u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4952,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u120 Z1212 120),(R Z5474 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u76 Z2283 76),(R (R Z6228 u52 52) u116 116),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3569,(R (R Z7156 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5081 u84 84) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R Z1547 u90 90),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R Z2582 u52 52),Z6472,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3786,(R (R Z7586 u52 52) u116 116),Z3786,Z3786⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5199 u90 90) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1759 u102 102),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u121 Z2953 121),Z6716,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4191 u90 90),Z7827,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1092,(R Z5361 u90 90),Z1092,Z1092⟩,⟨(R u121 Z2115 121),Z6087,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,(R (R Z6944 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z446,(R Z4993 u107 107),Z446,Z446⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5508 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2342,Z6326,Z2342,Z2342⟩,⟨Z3615,Z7261,Z3615,Z3615⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5107 u84 84),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R Z1603 u127 127),Z5688,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2657,(R Z6534 u28 28),Z2657,Z2657⟩,⟨Z3837,(R (R Z7665 u52 52) u116 116),Z3837,Z3837⟩⟩,⟨⟨(R u65 Z849 65),Z5227,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1813 u107 107),Z5845,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6760,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨Z290,Z4687,Z290,Z290⟩,⟨Z1124,(R Z5395 u90 90),Z1124,Z1124⟩,⟨Z2180,Z6128,Z2180,Z2180⟩,⟨Z3455,Z7010,Z3455,Z3455⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5028 u63 63) u107 107) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1377,Z5570,Z1377,Z1377⟩,⟨(R (R Z2450 u107 107) u127 127),Z6366,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3677,(R (R Z7472 u52 52) u116 116),Z3677,Z3677⟩⟩,⟨⟨Z693,(R Z5149 u84 84),Z693,Z693⟩,⟨(R Z1654 u128 128),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R (R Z6594 u52 52) u116 116),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3877,(R (R (R Z7746 u28 28) u52 52) u116 116),Z3877,Z3877⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5273 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1851 104),Z5960,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6803,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4330⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31762 ok31762)
