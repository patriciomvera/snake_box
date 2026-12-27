import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s21907 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125351037042740) (lf 155653) (lf 155653)) (node (lf 7449468967) (lf 137999850668070) (lf 7449468967) (lf 7449468967)) (lf 1108016365720617126) (lf 1035911486507892760)) (node (node (lf 614411) (lf 136347495497786) (lf 614411) (lf 614411)) (node (lf 4362592311) (lf 134702926594110) (lf 4362592311) (lf 4362592311)) (lf 958549) (lf 1117009265149542484)) (node (node (lf 101715631349897) (lf 1053958868151566420) (lf 101715631349897) (lf 101715631349897)) (node (lf 15772246211) (lf 7305676339897124077576) (lf 15772246211) (lf 15772246211)) (lf 3244301) (lf 94564442800168)) (node (node (lf 88859811084653856798556166) (lf 1130500272888872972) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6510321755) (lf 90166933520420) (lf 6510321755) (lf 6510321755)) (lf 3522881) (lf 1026915279751774252))) (node (node (node (lf 1335431) (lf 1117018059967332404) (lf 1335431) (lf 1335431)) (node (lf 11215841098488869093392) (lf 1130494776941264932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 59930564976683) (lf 94561892663303)) (node (node (lf 81605370723245044590002182) (lf 1117018059967332410) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 5033730115) (lf 1130534361105285182) (lf 5033730115) (lf 5033730115)) (lf 2023607) (lf 954846689523728408)) (node (node (lf 1279072873453092876) (lf 1117021358502264928) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 5704933395) (lf 6272559594774731063308) (lf 5704933395) (lf 5704933395)) (lf 3244315) (lf 100060390408232)) (node (node (lf 57727649128485) (lf 134700913033236) (lf 57727649128485) (lf 57727649128485)) (node (lf 6913040483) (lf 101166881767472) (lf 6913040483) (lf 6913040483)) (lf 3391835) (lf 1026915279751872556))) (node (node (node (lf 4630683653) (lf 1026920777310011446) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 1130500274633703462) (lf 1499191) (lf 1499191)) (lf 16040943847) (lf 100064886734902)) (node (node (lf 12013707411) (lf 1117009263874179136) (lf 12013707411) (lf 12013707411)) (node (lf 14295802051) (lf 1130525565817438282) (lf 14295802051) (lf 14295802051)) (lf 2105565) (lf 954846689523875864)) (node (node (lf 10805821592) (lf 1103472077786349576) (lf 10805821592) (lf 10805821592)) (node (lf 1098999269653364932) (lf 765688909446594572) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3195179) (lf 6040322088)) (node (node (lf 1417261) (lf 137999715434518) (lf 1417261) (lf 1417261)) (lf 59930430971973) (lf 3424615) (lf 1116987273641721900))) (node (node (node (lf 1368199) (lf 1053942375477149750) (lf 1368199) (lf 1368199)) (node (lf 1107989974220161190) (lf 1130512369530224682) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 2007267) (lf 136348502523962)) (node (node (lf 116558434312324) (lf 1117009263874179144) (lf 116558434312324) (lf 116558434312324)) (node (lf 57729259987013) (lf 7305604282303086018568) (lf 57729259987013) (lf 57729259987013)) (lf 3195139) (lf 1053925882802536472)) (node (node (lf 29140078370853) (lf 1130525561388253192) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933972287513) (lf 101165405241370) (lf 48933972287513) (lf 48933972287513)) (lf 3408183) (lf 1053958868151468072)) (node (node (lf 103915728511141) (lf 1130494776270176282) (lf 103915728511141) (lf 103915728511141)) (lf 61029942616135) (lf 3539321) (lf 6040272948)))) (node (node (node (node (lf 286731) (lf 116554273030196) (lf 286731) (lf 286731)) (node (lf 12819243183) (lf 16845832352) (lf 12819243183) (lf 12819243183)) (lf 57731273498665) (lf 94567328481320)) (node (node (lf 1663115) (lf 1035944469373550650) (lf 1663115) (lf 1663115)) (node (lf 105015575691422) (lf 138002266783818) (lf 105015575691422) (lf 105015575691422)) (lf 2007253) (lf 136348770959450)) (node (node (lf 101165808427144) (lf 9150611997831264501844) (lf 101165808427144) (lf 101165808427144)) (node (lf 13624713357) (lf 101164197412872) (lf 13624713357) (lf 13624713357)) (lf 3260687) (lf 1116987273641295912)) (node (node (lf 127005875364007) (lf 1103489670241091596) (lf 127005875364007) (lf 127005875364007)) (node (lf 794717) (lf 855785095410728998) (lf 794717) (lf 794717)) (lf 3211591) (lf 819749696221659180))) (node (node (node (lf 1597579) (lf 100060390441014) (lf 1597579) (lf 1597579)) (node (lf 1466419) (lf 134702523777060) (lf 1466419) (lf 1466419)) (lf 1126030764498763978) (lf 1026915282369413164)) (node (node (lf 1433759) (lf 116553870278720) (lf 1433759) (lf 1433759)) (node (lf 13356277955) (lf 1130525565414785092) (lf 13356277955) (lf 13356277955)) (lf 1693419988264583256) (lf 1053925882802274328)) (node (node (lf 4228112411) (lf 16845635701) (lf 4228112411) (lf 4228112411)) (node (lf 14295916739) (lf 7231790286609372577804) (lf 14295916739) (lf 14295916739)) (lf 3391773) (lf 1116992771199516712)) (node (node (lf 58827831877675) (lf 1103478675661520916) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772459235) (lf 1071961177267748926) (lf 15772459235) (lf 15772459235)) (lf 3244383) (lf 1053936877918814252))) (node (node (node (lf 13221568645) (lf 100062001168438) (lf 13221568645) (lf 13221568645)) (node (lf 65425170161703) (lf 1103490771497566246) (lf 65425170161703) (lf 65425170161703)) (lf 2105583) (lf 9060220986)) (node (node (lf 945853788618653843) (lf 136347495645248) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 14295801989) (lf 16442523736) (lf 14295801989) (lf 14295801989)) (lf 1810621) (lf 1035911484024504344)) (node (node (lf 1335331) (lf 1130496974085505032) (lf 1335331) (lf 1335331)) (node (lf 1098999269653250196) (lf 101165808386068) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3391789) (lf 128649974513704)) (node (node (lf 24741897609229) (lf 16443179030) (lf 24741897609229) (lf 24741897609229)) (lf 107598678076773038304280644) (lf 3309935) (lf 100059450884148))) (node (node (node (lf 79791760533807327459983364) (lf 4832362554) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 136351858475160) (lf 1130525563669954602) (lf 136351858475160) (lf 136351858475160)) (lf 2023651) (lf 9060483136)) (node (node (lf 10256632912558071889926) (lf 125351037239368) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 57729259986953) (lf 6125057697579801018376) (lf 57729259986953) (lf 57729259986953)) (lf 3293443) (lf 8634031073187070640152)) (node (node (lf 55528894275589) (lf 1130534357481406472) (lf 55528894275589) (lf 55528894275589)) (node (lf 66526963769369) (lf 101166211137574) (lf 66526963769369) (lf 66526963769369)) (lf 3440955) (lf 136347495645224)) (node (node (lf 846773498580123788) (lf 138001058578458) (lf 846773498580123788) (lf 846773498580123788)) (lf 61029808365607) (lf 3391869) (lf 128649974464564)))) (node (node (node (node (lf 548899) (lf 6443188276) (lf 548899) (lf 548899)) (node (lf 16040452267) (lf 138001998151750) (lf 16040452267) (lf 16040452267)) (lf 66527500738633) (lf 9328656424)) (node (node (lf 11610988677) (lf 125351037190202) (lf 11610988677) (lf 11610988677)) (node (lf 105015575691422) (lf 16443179112) (lf 105015575691422) (lf 105015575691422)) (lf 974951) (lf 136348770959456)) (node (node (lf 50031738740763) (lf 136347495694426) (lf 50031738740763) (lf 50031738740763)) (node (lf 5302214727) (lf 8191246156226359771144) (lf 5302214727) (lf 5302214727)) (lf 3162391) (lf 4832264232)) (node (node (lf 8486322024707295297670) (lf 1103503963892465676) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510338139) (lf 101166210547750) (lf 6510338139) (lf 6510338139)) (lf 3342663) (lf 94562832302124))) (node (node (node (lf 7158066364012550996100) (lf 1026920777309962294) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959873587) (lf 1130514568150859812) (lf 3959873587) (lf 3959873587)) (lf 9224444022773874507946) (lf 9328607284)) (node (node (lf 3288473609) (lf 126450682888256) (lf 3288473609) (lf 3288473609)) (node (lf 13624729795) (lf 1130514570432561222) (lf 13624729795) (lf 13624729795)) (lf 136905708437688) (lf 83567715975192)) (node (node (lf 6375858207) (lf 138004682154094) (lf 6375858207) (lf 6375858207)) (node (lf 1744981) (lf 8191020978444014092300) (lf 1744981) (lf 1744981)) (lf 3227941) (lf 6040272936)) (node (node (lf 90068884478223274941366282) (lf 1103489670777962516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15504007363) (lf 130854232637528) (lf 15504007363) (lf 15504007363)) (lf 3490145) (lf 8634031084182186917932))) (node (node (node (lf 11074183301) (lf 1116992771199664182) (lf 11074183301) (lf 11074183301)) (node (lf 101717107957927) (lf 137999850078246) (lf 101717107957927) (lf 101717107957927)) (lf 974947) (lf 9060433978)) (node (node (lf 5704687637) (lf 1117018059967332416) (lf 5704687637) (lf 5704687637)) (node (lf 1630279) (lf 138004682096744) (lf 1630279) (lf 1630279)) (lf 7986733119) (lf 1026904284635594776)) (node (node (lf 11208532131) (lf 1103486371437723656) (lf 11208532131) (lf 11208532131)) (node (lf 16510599378) (lf 84668301131798) (lf 16510599378) (lf 16510599378)) (lf 3309873) (lf 125351037042728)) (node (node (lf 59926672416781) (lf 16442392598) (lf 59926672416781) (lf 59926672416781)) (lf 107598678076773038304034852) (lf 3391859) (lf 100061598367796))) (node (node (node (lf 83572078723204) (lf 125351036977210) (lf 83572078723204) (lf 83572078723204)) (node (lf 34638576050203) (lf 1130507971886301232) (lf 34638576050203) (lf 34638576050203)) (lf 2056403) (lf 136347495432203)) (node (node (lf 13745439023113) (lf 1035953265466703944) (lf 13745439023113) (lf 13745439023113)) (node (lf 57730333745161) (lf 7010501413119470108680) (lf 57730333745161) (lf 57730333745161)) (lf 3514795) (lf 1116976278525394968)) (node (node (lf 94569074278532) (lf 137998104707084) (lf 94569074278532) (lf 94569074278532)) (node (lf 52232909905995) (lf 6494001601647080685604) (lf 52232909905995) (lf 52232909905995)) (lf 3244351) (lf 1053967664244621352)) (node (node (lf 3288719403) (lf 1130514567479771162) (lf 3288719403) (lf 3288719403)) (lf 108203214782563847118798886) (lf 3506557) (lf 6040322100)))) (node (node (node (node (lf 1335429) (lf 125351037239348) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 16442982504) (lf 1450033) (lf 1450033)) (lf 1925227) (lf 125353654517800)) (node (node (lf 647185) (lf 125351037239354) (lf 647185) (lf 647185)) (node (lf 21475369022) (lf 1130514569895690302) (lf 21475369022) (lf 21475369022)) (lf 2040055) (lf 774702701744554008)) (node (node (lf 86871821664394) (lf 1117019159478976602) (lf 86871821664394) (lf 86871821664394)) (node (lf 7449731143) (lf 5682263784414951669772) (lf 7449731143) (lf 7449731143)) (lf 3293463) (lf 128649974415400)) (node (node (lf 26940786663433) (lf 1130534357749841932) (lf 26940786663433) (lf 26940786663433)) (node (lf 1826974) (lf 792726999885283370) (lf 1826974) (lf 1826974)) (lf 3424597) (lf 1116987273641410604))) (node (node (node (lf 2483101701) (lf 100060390490166) (lf 2483101701) (lf 2483101701)) (node (lf 1387172460461703204) (lf 134701181108260) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1957999) (lf 125353654517812)) (node (node (lf 1812127763) (lf 116554675683392) (lf 1812127763) (lf 1812127763)) (node (lf 1613893) (lf 138001997692998) (lf 1613893) (lf 1613893)) (lf 2105595) (lf 1116976278525083672)) (node (node (lf 12819095707) (lf 134699301388296) (lf 12819095707) (lf 12819095707)) (node (lf 102762974726248130400632852) (lf 7010501415318493364236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3260711) (lf 128649974464552)) (node (node (lf 783720904639398026) (lf 137998642249748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8634112179769926238370) (lf 122052770775128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391845) (lf 1035922479141044268))) (node (node (node (lf 188423) (lf 1026920777310224438) (lf 188423) (lf 188423)) (node (lf 9076653869361651925158) (lf 1130534359494672422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 679987) (lf 125353654517818)) (node (node (lf 83572884127876) (lf 116554675683400) (lf 83572884127876) (lf 83572884127876)) (node (lf 12027736546106338197510) (lf 720657313366704136) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 210014640521278) (lf 83568924098584)) (node (node (lf 11476983971) (lf 1130514566271811592) (lf 11476983971) (lf 11476983971)) (node (lf 53332287332425) (lf 891800697484918810) (lf 53332287332425) (lf 53332287332425)) (lf 3473717) (lf 116554273030184)) (node (node (lf 103915728511147) (lf 138004682096662) (lf 103915728511147) (lf 103915728511147)) (lf 1099004218327990436) (lf 3424633) (lf 1116992771199516724))) (node (node (node (lf 1138699) (lf 116553870278714) (lf 1138699) (lf 1138699)) (node (lf 1414162721943142426) (lf 138000521166896) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 1728691) (lf 9328918600)) (node (node (lf 1261056275853246472) (lf 1026937269984641108) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 12175256455500754599946) (lf 828753600028393480) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 3260681) (lf 94561892663336)) (node (node (lf 125355869642884) (lf 1103472078054785036) (lf 125355869642884) (lf 125355869642884)) (node (lf 12765570287955625001034) (lf 765702103586127908) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3375425) (lf 94562295382060)) (node (node (lf 3154468903) (lf 137999044902938) (lf 3154468903) (lf 3154468903)) (lf 1108016365720846534) (lf 3408255) (lf 136347495432244))))) (node (node (node (node (node (lf 286725) (lf 126450682888244) (lf 286725) (lf 286725)) (node (lf 7449600047) (lf 138000119103530) (lf 7449600047) (lf 7449600047)) (lf 9076870067985174806694) (lf 94560953106439)) (node (node (lf 1155211) (lf 116554273030202) (lf 1155211) (lf 1155211)) (node (lf 4362592287) (lf 138001461477438) (lf 4362592287) (lf 4362592287)) (lf 958517) (lf 126452897726554)) (node (node (lf 87971199090824) (lf 1117009263874277460) (lf 87971199090824) (lf 87971199090824)) (node (lf 128656485138570) (lf 828759097586614280) (lf 128656485138570) (lf 128656485138570)) (lf 3162383) (lf 1026915279751708712)) (node (node (lf 88859811120685952419553286) (lf 138001058463756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6241869909) (lf 828755801064947750) (lf 6241869909) (lf 6241869909)) (lf 3547567) (lf 1116987273641361452))) (node (node (node (lf 1597575) (lf 1117019159478976564) (lf 1597575) (lf 1597575)) (node (lf 11215908654132681310224) (lf 1103475378200330276) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 61030076801099) (lf 94567328596012)) (node (node (lf 1302667) (lf 1053968763756265530) (lf 1302667) (lf 1302667)) (node (lf 5033746499) (lf 1130512371275055172) (lf 5033746499) (lf 5033746499)) (lf 2039929) (lf 83568923836440)) (node (node (lf 156136825323532) (lf 9150621013826612281444) (lf 156136825323532) (lf 156136825323532)) (node (lf 6107586627) (lf 6493920523659648335884) (lf 6107586627) (lf 6107586627)) (lf 3277083) (lf 954863182198259752)) (node (node (lf 57727112224777) (lf 137999447916564) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181475939) (lf 891817192172601406) (lf 7181475939) (lf 7181475939)) (lf 3440987) (lf 1116987273641459756))) (node (node (node (lf 9463472261) (lf 1053942375476887606) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680295) (lf 134702523793446) (lf 34638307680295) (lf 34638307680295)) (lf 16040943791) (lf 100064886849590)) (node (node (lf 14161191059) (lf 6443188288) (lf 14161191059) (lf 14161191059)) (node (lf 15369543875) (lf 138002266128458) (lf 15369543875) (lf 15369543875)) (lf 2105533) (lf 83568923983896)) (node (node (lf 1319070) (lf 1130493675550572552) (lf 1319070) (lf 1319070)) (node (lf 1098999269653364884) (lf 792710507210866700) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3244331) (lf 6442975272)) (node (node (lf 26941055131685) (lf 137999849668630) (lf 26941055131685) (lf 26941055131685)) (lf 59930430971941) (lf 3457383) (lf 9150611975841031946284))) (node (node (node (lf 1630343) (lf 1116992771199860790) (lf 1630343) (lf 1630343)) (node (lf 136901614297241) (lf 1130514568553513002) (lf 136901614297241) (lf 136901614297241)) (lf 2007251) (lf 136348770959418)) (node (node (lf 30238650343447) (lf 6443188296) (lf 30238650343447) (lf 30238650343447)) (node (lf 40136939708425) (lf 693629115311538184) (lf 40136939708425) (lf 40136939708425)) (lf 3219847) (lf 1116976278525247512)) (node (node (lf 55528357437477) (lf 134699302060040) (lf 55528357437477) (lf 55528357437477)) (node (lf 66526426865689) (lf 8191264180520473935898) (lf 66526426865689) (lf 66526426865689)) (lf 3424567) (lf 1117009263874179112)) (node (node (lf 97318390243469) (lf 1130496975293464602) (lf 97318390243469) (lf 97318390243469)) (lf 61029942616103) (lf 3187075) (lf 6442926132)))) (node (node (node (node (lf 548875) (lf 116554675683380) (lf 548875) (lf 548875)) (node (lf 16040468655) (lf 138001461280830) (lf 16040468655) (lf 16040468655)) (lf 66527500755017) (lf 9328558120)) (node (node (lf 1155085) (lf 1053958868151468090) (lf 1155085) (lf 1155085)) (node (lf 12819284142) (lf 16443179096) (lf 12819284142) (lf 12819284142)) (lf 991351) (lf 125353386082400)) (node (node (lf 1269787) (lf 9150621005030519259220) (lf 1269787) (lf 1269787)) (node (lf 1810629) (lf 7305766411889671651336) (lf 1810629) (lf 1810629)) (lf 3293455) (lf 100059182432296)) (node (node (lf 819750800901554310) (lf 1130512367516958732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 761941) (lf 882806693175001126) (lf 761941) (lf 761941)) (lf 3227975) (lf 819749696624312364))) (node (node (node (lf 1335443) (lf 954863182198292534) (lf 1335443) (lf 1335443)) (node (lf 3691421747) (lf 1103486373316771876) (lf 3691421747) (lf 3691421747)) (lf 1126030764498763946) (lf 1053936880133685292)) (node (node (lf 95668115947654) (lf 6040387648) (lf 95668115947654) (lf 95668115947654)) (node (lf 13624713411) (lf 134703328591940) (lf 13624713411) (lf 13624713411)) (lf 1693419988130267224) (lf 1116976278524985368)) (node (node (lf 6375596059) (lf 138001460928574) (lf 6375596059) (lf 6375596059)) (node (lf 14295916691) (lf 7305577262904345001996) (lf 14295916691) (lf 14295916691)) (lf 3440925) (lf 4295442472)) (node (node (lf 58827831894059) (lf 134702523645972) (lf 58827831894059) (lf 58827831894059)) (node (lf 15369789635) (lf 111063023157322) (lf 15369789635) (lf 15369789635)) (lf 3318163) (lf 1116987273641525292))) (node (node (node (lf 10000375941) (lf 1026920777310076982) (lf 10000375941) (lf 10000375941)) (node (lf 65424633159703) (lf 1130512369261789222) (lf 65424633159703) (lf 65424633159703)) (lf 1958065) (lf 9328656442)) (node (node (lf 1220629) (lf 125351037239360) (lf 1220629) (lf 1220629)) (node (lf 15369543813) (lf 138004682096728) (lf 15369543813) (lf 15369543813)) (lf 1153058959936684220) (lf 1053925882802421784)) (node (node (lf 2617548835) (lf 1130500272620437512) (lf 2617548835) (lf 2617548835)) (node (lf 14967005383) (lf 891800697082265620) (lf 14967005383) (lf 14967005383)) (lf 3178801) (lf 136347495432232)) (node (node (lf 59926403964965) (lf 138001460477974) (lf 59926403964965) (lf 59926403964965)) (lf 107598678076773038304280612) (lf 3342703) (lf 100059853537332))) (node (node (node (lf 79791760605864921497911300) (lf 116553870213178) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 136351858475160) (lf 138000118644778) (lf 136351858475160) (lf 136351858475160)) (lf 2023635) (lf 125353654517824)) (node (node (lf 10256632915856673923078) (lf 126450683084872) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 57730333745221) (lf 6272631650169745866760) (lf 57730333745221) (lf 57730333745221)) (lf 3318163) (lf 9150539907251877609496)) (node (node (lf 88255274378863047984037892) (lf 666609718516678668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 66526426767385) (lf 104465953980478) (lf 66526426767385) (lf 66526426767385)) (lf 3506491) (lf 125351037239336)) (node (node (lf 846771849111306380) (lf 1130507970409906202) (lf 846771849111306380) (lf 846771849111306380)) (lf 56631493189671) (lf 3416479) (lf 136347495383092)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351037190196) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12819226791) (lf 138002266587210) (lf 12819226791) (lf 12819226791)) (lf 66527500738601) (lf 9328721960)) (node (node (lf 94567463469188) (lf 126450683035706) (lf 94567463469188) (lf 94567463469188)) (node (lf 105015575691422) (lf 138004682702958) (lf 105015575691422) (lf 105015575691422)) (lf 974903) (lf 1117018061242564708)) (node (node (lf 85232590957989897410068490) (lf 1053967664244621402) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 6375989323) (lf 999873890375893000) (lf 6375989323) (lf 6375989323)) (lf 3211543) (lf 116553870114856)) (node (node (lf 26940786663461) (lf 1130525561656688652) (lf 26940786663461) (lf 26940786663461)) (node (lf 6376087631) (lf 999900283486847014) (lf 6376087631) (lf 6376087631)) (lf 3195211) (lf 954857684640153644))) (node (node (node (lf 1089541) (lf 1035927976698921014) (lf 1089541) (lf 1089541)) (node (lf 12282388643) (lf 134701180977188) (lf 12282388643) (lf 12282388643)) (lf 7315742821) (lf 9328656436)) (node (node (lf 1204243) (lf 128649974579264) (lf 1204243) (lf 1204243)) (node (lf 14161600707) (lf 134703462678598) (lf 14161600707) (lf 14161600707)) (lf 2056427) (lf 83568923934744)) (node (node (lf 10805829787) (lf 1103458883646619656) (lf 10805829787) (lf 10805829787)) (node (lf 48933972369429) (lf 666609717644263436) (lf 48933972369429) (lf 48933972369429)) (lf 3162407) (lf 6442926120)) (node (node (lf 90068884532267570048622602) (lf 134700107235348) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15504007331) (lf 104460584681534) (lf 15504007331) (lf 15504007331)) (lf 3514795) (lf 9150539918246993887276))) (node (node (node (lf 13221666949) (lf 954863183003811894) (lf 13221666949) (lf 13221666949)) (node (lf 105015777091751) (lf 1130525563401519142) (lf 105015777091751) (lf 105015777091751)) (lf 974931) (lf 9328869434)) (node (node (lf 83418980840614172431630340) (lf 1117019159478976576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12027628456416746422278) (lf 5460866824533992112136) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 7449862207) (lf 1053925882802470936)) (node (node (lf 11476967587) (lf 1130507969201946632) (lf 11476967587) (lf 11476967587)) (node (lf 16510501062) (lf 12349341718) (lf 16510501062) (lf 16510501062)) (lf 3375413) (lf 126450682888232)) (node (node (lf 59926403915789) (lf 138003608223766) (lf 59926403915789) (lf 59926403915789)) (lf 125909316706469) (lf 3252619) (lf 100062001020980))) (node (node (node (lf 83572078723204) (lf 126450682822714) (lf 83572078723204) (lf 83572078723204)) (node (lf 1414164371814629418) (lf 1130512369932877872) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 2056371) (lf 136348770959424)) (node (node (lf 48929945346069) (lf 1117018059967332424) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663051) (lf 7305649318299359805448) (lf 1663051) (lf 1663051)) (lf 3383707) (lf 1053925882802733080)) (node (node (lf 125355869642914) (lf 1130488178260787212) (lf 125355869642914) (lf 125355869642914)) (node (lf 52232909905947) (lf 828753601907441700) (lf 52232909905947) (lf 52232909905947)) (lf 3277119) (lf 1117018059967332392)) (node (node (lf 3288719399) (lf 134700509888538) (lf 3288719399) (lf 3288719399)) (lf 127008828350631) (lf 3539325) (lf 6442975284)))) (node (node (node (node (lf 1597573) (lf 126450683084852) (lf 1597573) (lf 1597573)) (node (lf 35737416605737) (lf 16845635688) (lf 35737416605737) (lf 35737416605737)) (lf 61030211084363) (lf 126452897726504)) (node (node (lf 385055) (lf 126450683084858) (lf 385055) (lf 385055)) (node (lf 21475369008) (lf 134702925807678) (lf 21475369008) (lf 21475369008)) (lf 16712130743) (lf 83566373699608)) (node (node (lf 1812111373) (lf 1117021358502264922) (lf 1812111373) (lf 1812111373)) (node (lf 7449862223) (lf 720657313635139596) (lf 7449862223) (lf 7449862223)) (lf 3326231) (lf 136347495333928)) (node (node (lf 57727649128487) (lf 134700106694676) (lf 57727649128487) (lf 57727649128487)) (node (lf 1585320401457348696) (lf 882798992432857130) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490133) (lf 94562832351276))) (node (node (node (lf 4630585349) (lf 954863182198341686) (lf 4630585349) (lf 4630585349)) (node (lf 1387172460461703188) (lf 1103512761596231716) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 7449960551) (lf 126453166161972)) (node (node (lf 3422773267) (lf 1026937269984591936) (lf 3422773267) (lf 3422773267)) (node (lf 55531042054213) (lf 1103512763877933126) (lf 55531042054213) (lf 55531042054213)) (lf 2056413) (lf 819738699897421848)) (node (node (lf 14966579355) (lf 1130488177992351752) (lf 14966579355) (lf 14966579355)) (node (lf 102762974726246480931749908) (lf 738667311682322444) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3309863) (lf 136347495383080)) (node (node (lf 1053937981860438154) (lf 1130534358286712852) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1876069) (lf 130849266532440) (lf 1876069) (lf 1876069)) (lf 3424613) (lf 1053936877918961708))) (node (node (node (lf 319495) (lf 1035927976699183158) (lf 319495) (lf 319495)) (node (lf 1107989974287311026) (lf 1130500274902138922) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 13651122103079349665842) (lf 126453166161978)) (node (node (lf 116558434312338) (lf 1026937269984591944) (lf 116558434312338) (lf 116558434312338)) (node (lf 15503777987) (lf 6124985639985762959368) (lf 15503777987) (lf 15503777987)) (lf 210014103650366) (lf 83569326751768)) (node (node (lf 12013854883) (lf 134699301928968) (lf 12013854883) (lf 12013854883)) (node (lf 66526963769429) (lf 87971265708058) (lf 66526963769429) (lf 66526963769429)) (lf 3506485) (lf 116554675683368)) (node (node (lf 97318390292621) (lf 137999447965722) (lf 97318390292621) (lf 97318390292621)) (lf 134155788124324) (lf 3449251) (lf 4295442484))) (node (node (node (lf 106507) (lf 6040387642) (lf 106507) (lf 106507)) (node (lf 1564735) (lf 1130525564072607792) (lf 1564735) (lf 1564735)) (lf 9224480056518695862450) (lf 125353654517832)) (node (node (lf 88520954912905) (lf 1053958868151517268) (lf 88520954912905) (lf 88520954912905)) (node (lf 12175328513094792527882) (lf 7010510420318724866056) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 3293449) (lf 94562295316520)) (node (node (lf 1368103) (lf 1130493675819008012) (lf 1368103) (lf 1368103)) (node (lf 12765570287955625000986) (lf 828759099465662500) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3408193) (lf 94562832252972)) (node (node (lf 4228243499) (lf 1130534358689366042) (lf 4228243499) (lf 4228243499)) (lf 1108016365720846502) (lf 3441023) (lf 116553870278708))))) (node (node (node (node (node (lf 548869) (lf 128649974579252) (lf 548869) (lf 548869)) (node (lf 11879702699) (lf 138000521756720) (lf 11879702699) (lf 11879702699)) (lf 66527500755045) (lf 94567060045864)) (node (node (lf 1269899) (lf 116554675683386) (lf 1269899) (lf 1269899)) (node (lf 4228341815) (lf 134703329247300) (lf 4228341815) (lf 4228341815)) (lf 2040053) (lf 126453166162010)) (node (node (lf 101165808427156) (lf 8486529211176512684116) (lf 101165808427156) (lf 101165808427156)) (node (lf 1663173) (lf 792708308187611144) (lf 1663173) (lf 1663173)) (lf 3211535) (lf 1035922479140667432)) (node (node (lf 88859811120685952352403462) (lf 1103486371706159116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 761947) (lf 828759099599880230) (lf 761947) (lf 761947)) (lf 3178821) (lf 819749695013699628))) (node (node (node (lf 1204363) (lf 1117021358502264884) (lf 1204363) (lf 1204363)) (node (lf 11879702701) (lf 1130496975964553252) (lf 11879702701) (lf 11879702701)) (lf 61030076604459) (lf 94567328710700)) (node (node (lf 1433739) (lf 1117019159478976570) (lf 1433739) (lf 1433739)) (node (lf 5570650179) (lf 1130514570298343492) (lf 5570650179) (lf 5570650179)) (lf 13872496543863466164312) (lf 83569326489624)) (node (node (lf 1302559) (lf 9150639028225121796196) (lf 1302559) (lf 1302559)) (node (lf 6107586579) (lf 828743704692031500) (lf 6107586579) (lf 6107586579)) (lf 3293467) (lf 1026920777309929512)) (node (node (lf 57727649128457) (lf 1103472078591655956) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181492323) (lf 104465953390654) (lf 7181492323) (lf 7181492323)) (lf 3490139) (lf 954857684640268332))) (node (node (node (lf 10000343173) (lf 1116992771199598646) (lf 10000343173) (lf 10000343173)) (node (lf 30239992635415) (lf 138001058676774) (lf 30239992635415) (lf 30239992635415)) (lf 16040911023) (lf 100064618610742)) (node (node (lf 12013756563) (lf 125351037190208) (lf 12013756563) (lf 12013756563)) (node (lf 125908377182403) (lf 1130534361910591562) (lf 125908377182403) (lf 125908377182403)) (lf 2007261) (lf 83569326637080)) (node (node (lf 10805821592) (lf 1130494775062216712) (lf 10805821592) (lf 10805821592)) (node (lf 1098995421161226388) (lf 101164465717260) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3260715) (lf 125351036977192)) (node (node (lf 26941055131661) (lf 138000118136854) (lf 26941055131661) (lf 26941055131661)) (lf 57731139018789) (lf 3391851) (lf 9150620983040286703660))) (node (node (node (lf 1122313) (lf 8486529194683838267446) (lf 1122313) (lf 1122313)) (node (lf 12416630936) (lf 134701583630378) (lf 12416630936) (lf 12416630936)) (lf 2007219) (lf 9328721984)) (node (node (lf 84022336846697872777953286) (lf 125351037190216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 57730333745223) (lf 101165808287752) (lf 57730333745223) (lf 57730333745223)) (lf 3252619) (lf 954846689926742040)) (node (node (lf 55528894308389) (lf 137997836943368) (lf 55528894308389) (lf 55528894308389)) (node (lf 66526963769417) (lf 101166076919844) (lf 66526963769417) (lf 66526963769417)) (lf 3359035) (lf 126450683035688)) (node (node (lf 846773498580123812) (lf 1130500273828397082) (lf 846773498580123812) (lf 846773498580123812)) (lf 65427989127207) (lf 3219847) (lf 125351036928052)))) (node (node (node (node (lf 286739) (lf 1026937269984591924) (lf 286739) (lf 286739)) (node (lf 11745452199) (lf 134703329050692) (lf 11745452199) (lf 11745452199)) (lf 66527500754985) (lf 9060171816)) (node (node (lf 24740152582149) (lf 1117009263874179130) (lf 24740152582149) (lf 24740152582149)) (node (lf 12819284126) (lf 16845832280) (lf 12819284126) (lf 12819284126)) (lf 8121147495) (lf 126452897726560)) (node (node (lf 6107127827) (lf 9150639019429028773972) (lf 6107127827) (lf 6107127827)) (node (lf 1613965) (lf 855758701897170952) (lf 1613965) (lf 1613965)) (lf 3326223) (lf 3892740136)) (node (node (lf 1035923583015338118) (lf 1130514566540247052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1810645) (lf 891813892429758502) (lf 1810645) (lf 1810645)) (lf 3260743) (lf 8412535047308448284716))) (node (node (node (lf 1597587) (lf 100061598400566) (lf 1597587) (lf 1597587)) (node (lf 3959857203) (lf 1130507971080994852) (lf 3959857203) (lf 3959857203)) (lf 1126030764498567338) (lf 1116987274916986924)) (node (node (lf 1140957193) (lf 6443040832) (lf 1140957193) (lf 1140957193)) (node (lf 14161584323) (lf 138001863475268) (lf 14161584323) (lf 14161584323)) (lf 140754200477940) (lf 83566776451096)) (node (node (lf 4228112407) (lf 138002266234954) (lf 4228112407) (lf 4228112407)) (node (lf 1728707) (lf 7453151215494289850380) (lf 1728707) (lf 1728707)) (lf 3490077) (lf 4832313384)) (node (node (lf 58827831861283) (lf 1103486372243030036) (lf 58827831861283) (lf 58827831861283)) (node (lf 15369789603) (lf 122058139484248) (lf 15369789603) (lf 15369789603)) (lf 3408225) (lf 954857685445673004))) (node (node (node (lf 11074117765) (lf 1035927976699035702) (lf 11074117765) (lf 11074117765)) (node (lf 11437512784544503578662) (lf 1130514568285077542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 2105521) (lf 9328721978)) (node (node (lf 3556974613) (lf 128649974775872) (lf 3556974613) (lf 3556974613)) (node (lf 125908377182341) (lf 138003608305758) (lf 125908377182341) (lf 125908377182341)) (lf 7986864223) (lf 1116976278525132824)) (node (node (lf 2885984291) (lf 134702523547656) (lf 2885984291) (lf 2885984291)) (node (lf 135254830104774) (lf 828753600833699860) (lf 135254830104774) (lf 135254830104774)) (lf 3211569) (lf 116553870278696)) (node (node (lf 26941055082509) (lf 138001997414422) (lf 26941055082509) (lf 26941055082509)) (lf 107598678058756990325784612) (lf 3482023) (lf 100060390408244))) (node (node (node (lf 79791760605869319544422404) (lf 6040322106) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 16644513944) (lf 1130534359763107882) (lf 16644513944) (lf 16644513944)) (lf 2023603) (lf 126453166161984)) (node (node (lf 10256632915856606773254) (lf 128649974775880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 48933166948361) (lf 6493992579054663139336) (lf 48933166948361) (lf 48933166948361)) (lf 3350935) (lf 83569326899224)) (node (node (lf 125905692565667) (lf 1103463281961631756) (lf 125905692565667) (lf 125905692565667)) (node (lf 52233044189211) (lf 12349341784) (lf 52233044189211) (lf 52233044189211)) (lf 3522875) (lf 136347495694376)) (node (node (lf 846773498580074636) (lf 1130511268944838682) (lf 846773498580074636) (lf 846773498580074636)) (lf 65428391780391) (lf 3441021) (lf 4832362548)))) (node (node (node (node (lf 1138821) (lf 128649974726708) (lf 1138821) (lf 1138821)) (node (lf 16040452263) (lf 16442982488) (lf 16040452263) (lf 16040452263)) (lf 57731139051561) (lf 9328869416)) (node (node (lf 253969) (lf 128649974726714) (lf 253969) (lf 253969)) (node (lf 175926223028272) (lf 1130511271360757822) (lf 175926223028272) (lf 175926223028272)) (lf 7986798647) (lf 1117019160754192486)) (node (node (lf 10604470410) (lf 1117018059967332442) (lf 10604470410) (lf 10604470410)) (node (lf 7449731147) (lf 1071931485487562760) (lf 7449731147) (lf 7449731147)) (lf 3227927) (lf 6442876968)) (node (node (lf 22542605918217) (lf 134699570495500) (lf 22542605918217) (lf 22542605918217)) (node (lf 6376087583) (lf 101166210678822) (lf 6376087583) (lf 6376087583)) (lf 3375445) (lf 94564040261676))) (node (node (node (lf 872488965) (lf 1053942375476838454) (lf 872488965) (lf 872488965)) (node (lf 12282388627) (lf 1103503965503078436) (lf 12282388627) (lf 12282388627)) (lf 7315742765) (lf 9328721972)) (node (node (lf 1543675923) (lf 136347495497792) (lf 1543675923) (lf 1543675923)) (node (lf 15235342531) (lf 1130525565549002822) (lf 15235342531) (lf 15235342531)) (lf 893021) (lf 83569326587928)) (node (node (lf 12819112095) (lf 1130480481410842632) (lf 12819112095) (lf 12819112095)) (node (lf 48933972254741) (lf 8781316788803793485836) (lf 48933972254741) (lf 48933972254741)) (lf 3211559) (lf 125351036928040)) (node (node (lf 90068884532267569981440010) (lf 1130525562193559572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15772442819) (lf 909834883848290372) (lf 15772442819) (lf 15772442819)) (lf 3539297) (lf 94564443177004))) (node (node (node (lf 13221798021) (lf 9150539923744552026166) (lf 13221798021) (lf 13221798021)) (node (lf 135802102669479) (lf 137999850209318) (lf 135802102669479) (lf 135802102669479)) (lf 974899) (lf 9060483130)) (node (node (lf 117108257235091) (lf 1117021358502264896) (lf 117108257235091) (lf 117108257235091)) (node (lf 98531217785703672605851654) (lf 720652915320127496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 210014640652382) (lf 1116976278525181976)) (node (node (lf 12013838499) (lf 1103489669972656136) (lf 12013838499) (lf 12013838499)) (node (lf 16510599366) (lf 101166210138134) (lf 16510599366) (lf 16510599366)) (lf 3391797) (lf 128649974579240)) (node (node (lf 11068532859376786292772) (lf 16442523670) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 134155788370116) (lf 3375481) (lf 1026920777309929524))) (node (node (node (lf 9195012228) (lf 128649974513722) (lf 9195012228) (lf 9195012228)) (node (lf 1414164371814629402) (lf 1130514568956166192) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1859795) (lf 116557561364552)) (node (node (lf 48929945346057) (lf 1117019159478976584) (lf 48929945346057) (lf 48929945346057)) (node (lf 58829979639883) (lf 738665112659066888) (lf 58829979639883) (lf 58829979639883)) (lf 3178761) (lf 1116976278525444120)) (node (node (lf 125355399856260) (lf 134700912967692) (lf 125355399856260) (lf 125355399856260)) (node (lf 52232909840411) (lf 747687705076613156) (lf 52232909840411) (lf 52232909840411)) (lf 3309887) (lf 1117019159478976552)) (node (node (lf 4228259887) (lf 137999044771866) (lf 4228259887) (lf 4228259887)) (lf 131407143297191) (lf 3359103) (lf 125351036977204)))) (node (node (node (node (lf 1138823) (lf 128649974775860) (lf 1138823) (lf 1138823)) (node (lf 35737416572945) (lf 138004682506350) (lf 35737416572945) (lf 35737416572945)) (lf 61030211084331) (lf 126453166161960)) (node (node (lf 647199) (lf 128649974775866) (lf 647199) (lf 647199)) (node (lf 1597507) (lf 1130525565012131902) (lf 1597507) (lf 1597507)) (lf 2023655) (lf 83566776352792)) (node (node (lf 6241345549) (lf 1053967664244621408) (lf 6241345549) (lf 6241345549)) (node (lf 1728595) (lf 6051198665889813790732) (lf 1728595) (lf 1728595)) (lf 3490073) (lf 100059450884136)) (node (node (lf 57727112241161) (lf 1103466581033435156) (lf 57727112241161) (lf 57727112241161)) (node (lf 193520556818524) (lf 855785096081817648) (lf 193520556818524) (lf 193520556818524)) (lf 3539285) (lf 954857684640202796))) (node (node (node (lf 2483134469) (lf 100061598449718) (lf 2483134469) (lf 2483134469)) (node (lf 11363716796102272647188) (lf 1130534359360454692) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 7449960527) (lf 136348770959412)) (node (node (lf 5570256915) (lf 1035944469373550656) (lf 5570256915) (lf 5570256915)) (node (lf 11953868501719538221060) (lf 1130534361642156102) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2056381) (lf 83567179153432)) (node (node (lf 14966841503) (lf 134700912934920) (lf 14966841503) (lf 14966841503)) (node (lf 102762974726248130400518164) (lf 828753600296828940) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3326247) (lf 4832362536)) (node (node (lf 1053936882281627786) (lf 137999044263958) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 59930162520133) (lf 3457381) (lf 1026915279752134700))) (node (node (node (lf 581639) (lf 1116992771199811638) (lf 581639) (lf 581639)) (node (lf 1107986675685277862) (lf 138001058709546) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2023669) (lf 128651921014842)) (node (node (lf 954846693886673028) (lf 1035944469373550664) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 126457193447558) (lf 720660611901636616) (lf 126457193447558) (lf 126457193447558)) (lf 2105593) (lf 1026904284635660312)) (node (node (lf 15235080355) (lf 137997836812296) (lf 15235080355) (lf 15235080355)) (node (lf 53332287332377) (lf 828753601236353050) (lf 53332287332377) (lf 53332287332377)) (lf 3522869) (lf 1026937269984591912)) (node (node (lf 103915460059301) (lf 1103472078994309146) (lf 103915460059301) (lf 103915460059301)) (lf 1892455) (lf 3473785) (lf 4832313396))) (node (node (node (lf 221195) (lf 6443040826) (lf 221195) (lf 221195)) (node (lf 35738356244535) (lf 138000521297968) (lf 35738356244535) (lf 35738356244535)) (lf 991349) (lf 126453166161992)) (node (node (lf 101715631349909) (lf 1117009263874228308) (lf 101715631349909) (lf 101715631349909)) (node (lf 12175328519692063694858) (lf 7305658325498614562824) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 3178765) (lf 954857684640038952)) (node (node (lf 56628540153895) (lf 1130494775330652172) (lf 56628540153895) (lf 56628540153895)) (node (lf 12765570287955624935450) (lf 792723701350400036) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3440961) (lf 954857684640104492)) (node (node (lf 7449468971) (lf 134701181567012) (lf 7449468971) (lf 7449468971)) (lf 1071983720075411622) (lf 3506559) (lf 6040387636))))) (node (node (node (node (node (lf 155659) (lf 136347495497780) (lf 155659) (lf 155659)) (node (lf 11879702695) (lf 16443179168) (lf 11879702695) (lf 11879702695)) (lf 57731273498697) (lf 94560953106443)) (node (node (lf 1400971) (lf 1026937269984591930) (lf 1400971) (lf 1400971)) (node (lf 96111964126363120197550110) (lf 134703463465030) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 2007269) (lf 128652189450330)) (node (node (lf 101165338624136) (lf 8634103163766457532500) (lf 101165338624136) (lf 101165338624136)) (node (lf 1663117) (lf 101164197281800) (lf 1663117) (lf 1663117)) (lf 3244303) (lf 1053936877918584872)) (node (node (lf 127005875298467) (lf 1130507969470382092) (lf 127005875298467) (lf 127005875298467)) (node (lf 6510321749) (lf 792724800862027814) (lf 6510321749) (lf 6510321749)) (lf 3162439) (lf 7822239236948668891180))) (node (node (node (lf 1335435) (lf 100059853570102) (lf 1335435) (lf 1335435)) (node (lf 11879694508) (lf 1130500274499485732) (lf 11879694508) (lf 11879694508)) (lf 13355938164705535475786) (lf 954857688331354156)) (node (node (lf 1302663) (lf 1117021358502264890) (lf 1302663) (lf 1302663)) (node (lf 6644392003) (lf 134703328460868) (lf 6644392003) (lf 6644392003)) (lf 1693419988264583272) (lf 1026904284635398168)) (node (node (lf 2080595991) (lf 137999045009434) (lf 2080595991) (lf 2080595991)) (node (lf 1745107) (lf 7010429357724455305228) (lf 1745107) (lf 1745107)) (lf 3375389) (lf 1035927976698888232)) (node (node (lf 1400875) (lf 1103475377126588436) (lf 1400875) (lf 1400875)) (node (lf 15504023779) (lf 104465953521726) (lf 15504023779) (lf 15504023779)) (lf 3539291) (lf 94564443029548))) (node (node (node (lf 11074084997) (lf 954863182198407222) (lf 11074084997) (lf 11074084997)) (node (lf 34638307581975) (lf 1130507971215212582) (lf 34638307581975) (lf 34638307581975)) (lf 131407344877742) (lf 1116992772475125814)) (node (node (lf 14161240211) (lf 128649974726720) (lf 14161240211) (lf 14161240211)) (node (lf 15369674949) (lf 138003608223832) (lf 15369674949) (lf 15369674949)) (lf 2007229) (lf 1026904284635545624)) (node (node (lf 1319064) (lf 1103475376321282056) (lf 1319064) (lf 1319064)) (node (lf 9003002017000365523092) (lf 693635712381304852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3309867) (lf 126450682822696)) (node (node (lf 59926672416811) (lf 138000520839190) (lf 59926672416811) (lf 59926672416811)) (lf 59930162274341) (lf 3285391) (lf 9150638997438796218412))) (node (node (node (lf 79790579942186610048679940) (lf 9150639002936354357302) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16644513974) (lf 138000118513706) (lf 16644513974) (lf 16644513974)) (lf 2056439) (lf 116557561364544)) (node (node (lf 10256524826167014998022) (lf 136347495645256) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 48933166964745) (lf 891800696276959240) (lf 48933166964745) (lf 48933166964745)) (lf 3260675) (lf 954846690329395224)) (node (node (lf 55528894341157) (lf 1103512759717183496) (lf 55528894341157) (lf 55528894341157)) (node (lf 53332287234073) (lf 90170691747876) (lf 53332287234073) (lf 53332287234073)) (lf 3391803) (lf 128649974726696)) (node (node (lf 792728653582860428) (lf 134702523695130) (lf 792728653582860428) (lf 792728653582860428)) (lf 57731273252903) (lf 3375485) (lf 126450682773556)))) (node (node (node (node (lf 548883) (lf 1117009263874179124) (lf 548883) (lf 548883)) (node (lf 12819226795) (lf 138001863934020) (lf 12819226795) (lf 12819226795)) (lf 57731273269289) (lf 9328607272)) (node (node (lf 9887652990688889487364) (lf 6443188282) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819218590) (lf 138003608961118) (lf 12819218590) (lf 12819218590)) (lf 8121147447) (lf 136348502524000)) (node (node (lf 6107389979) (lf 128649974775898) (lf 6107389979) (lf 6107389979)) (node (lf 120959836651660) (lf 7453376393276635529224) (lf 120959836651660) (lf 120959836651660)) (lf 3195157) (lf 4295393320)) (node (node (lf 1035927981061849222) (lf 134699570364428) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1826911) (lf 909828290939273254) (lf 1826911) (lf 1826911)) (lf 3293511) (lf 9150404810258172526636))) (node (node (node (lf 1597603) (lf 100062001053750) (lf 1597603) (lf 1597603)) (node (lf 3557187619) (lf 1103492970386636836) (lf 3557187619) (lf 3557187619)) (lf 1126029114627145898) (lf 9060171828)) (node (node (lf 3288473613) (lf 125351037042752) (lf 3288473613) (lf 3288473613)) (node (lf 15235326147) (lf 1130534361507938372) (lf 15235326147) (lf 15235326147)) (lf 1153058410315284664) (lf 83567179104280)) (node (node (lf 6375596055) (lf 138003608412254) (lf 6375596055) (lf 6375596055)) (node (lf 1728659) (lf 666609716570521612) (lf 1728659) (lf 1728659)) (lf 3522845) (lf 116553870164008)) (node (node (lf 90067113590792198824411146) (lf 1130507970007253012) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772475619) (lf 12348883032) (lf 15772475619) (lf 15772475619)) (lf 3440993) (lf 8412670155297269645356))) (node (node (node (lf 13221601413) (lf 1053942375476953142) (lf 13221601413) (lf 13221601413)) (node (lf 11437512784544503578646) (lf 134701315194918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 17181819056) (lf 116557561364538)) (node (node (lf 5704458261) (lf 136347495694400) (lf 5704458261) (lf 5704458261)) (node (lf 1026937276495052932) (lf 1130534363252768862) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7986864191) (lf 83567716073496)) (node (node (lf 2886000675) (lf 138001058430984) (lf 2886000675) (lf 2886000675)) (node (lf 14899888326) (lf 8191120062033862934548) (lf 14899888326) (lf 14899888326)) (lf 3244337) (lf 6443040808)) (node (node (lf 59926672416805) (lf 138002265882646) (lf 59926672416805) (lf 59926672416805)) (lf 107598678076771388835266596) (lf 3359091) (lf 954863182198259764))) (node (node (node (lf 79791760605869320014209030) (lf 6442975290) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 34638576115739) (lf 138001058758704) (lf 34638576115739) (lf 34638576115739)) (lf 2056419) (lf 136347495432199)) (node (node (lf 1253401) (lf 136347495694408) (lf 1253401) (lf 1253401)) (node (lf 57729259970569) (lf 828752500516749320) (lf 57729259970569) (lf 57729259970569)) (lf 3449251) (lf 1053925882802683928)) (node (node (lf 125905692565637) (lf 1130484879725854732) (lf 125905692565637) (lf 125905692565637)) (node (lf 51133398212635) (lf 12349341800) (lf 51133398212635) (lf 51133398212635)) (lf 3211583) (lf 1035953265466703912)) (node (node (lf 1433647) (lf 1130512368456482842) (lf 1433647) (lf 1433647)) (lf 61029808136231) (lf 3473789) (lf 116553870213172)))) (node (node (node (node (lf 1204357) (lf 136347495645236) (lf 1204357) (lf 1204357)) (node (lf 16040583343) (lf 138003608764510) (lf 16040583343) (lf 16040583343)) (lf 66527500509225) (lf 9060483112)) (node (node (lf 385041) (lf 136347495645242) (lf 385041) (lf 385041)) (node (lf 175926223028272) (lf 1130512370872401982) (lf 175926223028272) (lf 175926223028272)) (lf 16712130791) (lf 1117021359777448042)) (node (node (lf 10403070090) (lf 1053968763756265562) (lf 10403070090) (lf 10403070090)) (node (lf 6375989319) (lf 666609712141336588) (lf 6375989319) (lf 6375989319)) (lf 3277079) (lf 126450682724392)) (node (node (lf 57727112241189) (lf 1103512759985618956) (lf 57727112241189) (lf 57727112241189)) (node (lf 12913153249393756454942) (lf 1071957877524906022) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391829) (lf 1053936877918699564))) (node (node (node (lf 1409359877) (lf 1116992771199549494) (lf 1409359877) (lf 1409359877)) (node (lf 100067571941522) (lf 1130525563267301412) (lf 100067571941522) (lf 100067571941522)) (lf 7315693613) (lf 9328918580)) (node (node (lf 1812111379) (lf 116554273030208) (lf 1812111379) (lf 1812111379)) (node (lf 15235375299) (lf 134703462809670) (lf 15235375299) (lf 15235375299)) (lf 208914994790492) (lf 1053925882802372632)) (node (node (lf 14966595743) (lf 1103463281693196296) (lf 14966595743) (lf 14966595743)) (node (lf 102762974726248130400632900) (lf 891800696545394700) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3227943) (lf 126450682773544)) (node (node (lf 129204227498147) (lf 134700107366420) (lf 129204227498147) (lf 129204227498147)) (node (lf 15772442787) (lf 1071964470836527172) (lf 15772442787) (lf 15772442787)) (lf 3375461) (lf 1026915279752085548))) (node (node (node (lf 73735) (lf 100062001315894) (lf 73735) (lf 73735)) (node (lf 855785096552530086) (lf 1103512761730449446) (lf 855785096552530086) (lf 855785096552530086)) (lf 811059) (lf 9328918586)) (node (node (lf 117108257235077) (lf 116554273030216) (lf 117108257235077) (lf 117108257235077)) (node (lf 12027736546106405347334) (lf 7305541231908302716936) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 210014640652350) (lf 954846689523990552)) (node (node (lf 15235063971) (lf 1103492968507588616) (lf 15235063971) (lf 15235063971)) (node (lf 135254830104774) (lf 12348751894) (lf 135254830104774) (lf 135254830104774)) (lf 3424565) (lf 136347495497768)) (node (node (lf 97318390292645) (lf 16845176854) (lf 97318390292645) (lf 97318390292645)) (lf 134155788370084) (lf 3408249) (lf 1053942375476805684))) (node (node (node (lf 10201669766) (lf 136347495432250) (lf 10201669766) (lf 10201669766)) (node (lf 1414164371814563866) (lf 134701986283568) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1859763) (lf 9328869448)) (node (node (lf 48929945329673) (lf 116554675732564) (lf 48929945329673) (lf 48929945329673)) (node (lf 58829979607107) (lf 6494001586253917896712) (lf 58829979607107) (lf 58829979607107)) (lf 3227913) (lf 819749693805658152)) (node (node (lf 1026915284114751620) (lf 137999447851020) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 50033349713947) (lf 6494019616045590200356) (lf 50033349713947) (lf 50033349713947)) (lf 3350935) (lf 819749693805723692)) (node (node (lf 7449485359) (lf 1130525562596212762) (lf 7449485359) (lf 7449485359)) (lf 135805189808295) (lf 3383707) (lf 128649974513716)))) (node (node (node (node (lf 1204359) (lf 136347495694388) (lf 1204359) (lf 1204359)) (node (lf 91880723694654925561987088) (lf 1103473179177041956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 59930565173291) (lf 136348770959400)) (node (node (lf 647215) (lf 136347495694394) (lf 647215) (lf 647215)) (node (lf 4765294659) (lf 138001460822078) (lf 4765294659) (lf 4765294659)) (lf 16577781943) (lf 83567715876888)) (node (node (lf 156136825372692) (lf 1117018059967332448) (lf 156136825372692) (lf 156136825372692)) (node (lf 6107603027) (lf 6124985642184786214924) (lf 6107603027) (lf 6107603027)) (lf 3195163) (lf 100059853537320)) (node (node (lf 26940786647049) (lf 1130488178797658132) (lf 26940786647049) (lf 26940786647049)) (node (lf 193520556802136) (lf 101166881636400) (lf 193520556802136) (lf 193520556802136)) (lf 3359067) (lf 94564040310828))) (node (node (node (lf 4630618117) (lf 100062001102902) (lf 4630618117) (lf 4630618117)) (node (lf 1387172460461588500) (lf 1130496976098770982) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 13503516619794991923246) (lf 100059450884103)) (node (node (lf 10403094675) (lf 1053958868151468096) (lf 10403094675) (lf 10403094675)) (node (lf 11953940559313576148996) (lf 138002265997386) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2105589) (lf 83567716024344)) (node (node (lf 999903581619609754) (lf 137999447818248) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117112149942421) (lf 8191120057635816423436) (lf 117112149942421) (lf 117112149942421)) (lf 3162411) (lf 116553870213160)) (node (node (lf 1053937981793255562) (lf 16845635606) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 59930162520101) (lf 3359079) (lf 1053936877919010860))) (node (node (node (lf 1122439) (lf 1026920777310273590) (lf 1122439) (lf 1122439)) (node (lf 1107989974287311014) (lf 1130507971483648042) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 2056437) (lf 128652189450298)) (node (node (lf 116558232961156) (lf 1053958868151468104) (lf 116558232961156) (lf 116558232961156)) (node (lf 48933166964805) (lf 6051225685288554807304) (lf 48933166964805) (lf 48933166964805)) (lf 3187075) (lf 1035911484024619032)) (node (node (lf 1351717) (lf 1103503963624030216) (lf 1351717) (lf 1351717)) (node (lf 66526426865737) (lf 8191120065332397817882) (lf 66526426865737) (lf 66526426865737)) (lf 3359031) (lf 1035944469373550632)) (node (node (lf 95119232770189) (lf 1130493676758532122) (lf 95119232770189) (lf 95119232770189)) (lf 57731273482279) (lf 3506553) (lf 116553870164020))) (node (node (node (lf 352267) (lf 125351037042746) (lf 352267) (lf 352267)) (node (lf 4362592315) (lf 1130534360165761072) (lf 4362592315) (lf 4362592315)) (lf 958565) (lf 136348770959432)) (node (node (lf 101715094446217) (lf 1026937269984690260) (lf 101715094446217) (lf 101715094446217)) (node (lf 99740291233317385788735498) (lf 747672311913824264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3195149) (lf 94564040146984)) (node (node (lf 88858040197222780681601030) (lf 1130496974353940492) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12765561280206010400794) (lf 101166076461092) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3506497) (lf 94564442865708)) (node (node (lf 4228243495) (lf 137999716450340) (lf 4228243495) (lf 4228243495)) (lf 1108012517094375590) (lf 3539327) (lf 6443040820))))))
set_option maxRecDepth 524288 in
private def p21907 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e403e807f13c228fc09c8c9298b302c4500894500be3162629c6031386314c0bc8cb703ee0a2c65ec241191132ee02c80e6997310945264cb789660c5418c8a4d17f2292a644c0591911316605880af128a31644be4c53816602e46294cb58472304c13a4cb38bee1592658c3e307de2ae2629cc5313c1262e2598bf9060e262a657c0b1127d31ee2a08c7b044132b625c844e92f7070c4bd4073808a01ca655ca4d07de2ac227fc5e509fd31366268220995312cc4f089f107de2fe44f74bd188b612dc5e885ce89e713cc26c46058796116c30285b689c7020402d85050a0e138c27285930a6e060400882f8994f14d4652c5e50a81322e64585369947016c64b4c85949a256464b80b117ed31b628185e309f914360418c6c89db0c5418c8ab089d7164405084ed0a19137e299853b09be13ac27a858f1909328628380a0993f0284281850709be139427a858b190b32140354c9d8ba6162a64dc05b00ba292a64cc149037d325e0a78180992b0a8c16c4c93986e083c647c02b037d2a4e25983150632297653a8bf914e5260e5fc8ab48c072a4c63386030c0e260c52e4a6f86362f5c53449838c0e282453781791526181c6338213026a323c4c14c9180ce00040724c8f80c2071405584b3011218ac2128a8898f717942a64a6f8c0e29ba635c08901552a4e109806118d6054463d8a93026a2822646c5d30a29322e2e985069913028428384e50a2a03b22a8c4eb0aa1321e093812b13a5321600282d4990701f403f89e2990301340b84c6b842631ac1474c7f93c6049c4e24c798106312263bc5e30a2131ae09a8c6b13fd31b6021809298d704d46358a049897019c0508c4b09e931ae0bc8213010631ac6368c79026a04e409e84bd03ca070c63b8307142531f6109806118f7094c0c54c79842601840c5825314b931b600c8c6c8a47171c2914c77896610943dd89db18eb0dd450b4c6d897a084c0418c6b03ca024a39bc1a908761cda635c4b302b206fa62dc3dd05b1181e129828a884f083c147417982f231ac53f4179884e05e425e821903ca083c62d44278c0e109a61acc4f04820a2a549c213051d109e5498c5113f631b40bc81df14da276409384268a1f143c2994a9398da05e40f18a7f009a30d452c819912d22a4c5f18a1c986b01841098151186a062a639c12701c931c6109825c98df178c2994c6d82f2319c635cc5f143931a62f2851e98cf12f425981e903da021c1078c6298cb07b4631c153037d31862f1858698bf04d462ec209051d05e60bc8c5b943a315609a828e98a704e461b417982f2180c53680a5041229fc0e181c5147a266461cc04d012530c628b85c70a711c1e07280670a22143e2f184f487ab179428741798c0e0a3c0bc83d50426082452c8a7f032605cc51e4607826a2872302c5f70b9d180e259808718a5109e21380b3017230e2213c05905160a3c12081ef042603b452c8519029e05fc0d6c4eb0a7505e6259847108ce1bfc0bc813d02722b3c4fd8375158a06ae5fc835682f312cc38386f90c12315453681ab035a0f5461884330746180c30286070dfe05e4239846704f60a2c14782410426082452c825d14fe05fc29b84e50a0e109c05080af0162266450e896918b304042e2c04300e1109e62382f509b6109c2fc85eb0b89315e29d80a109d6142a62ac4b318a7083c0dd417998a627ec09389d882e705cc00c817898a70494628c0850229313e0a7817e989b02842a58c4b8bc6140a624c04b0125311e25983170626311655e8bf915890f561ea828a988730fc51e4c4188e20d5261fc151031530f600d802f02e130ee0248bd8987330dc4fd44f38bea13cc2f3c5e7096d30de042811887ab30d4238846f08ce117c1ea83fb17b60d4a5e4c48b179130d61298a92986711c42338352986309ec61784db0bea13cc2bc82990f4130be2388467051b0e3c1a8428b851a02a41454c13982615920aec489095d056e0ad815d08f513c627885de985b0e241cd4c2b821e047a614c48b09b1302e6058564984f175c2aac5eb0aa9309610c82968aaf12dc1ce85570bd1308e24284dd095930860aa8030983f13cc2bc4c1d8926136260dc4f30af20a62127c299049e30662bc855f8bee157a60bc5970aaf17ac2d644ef8aae0a64277857c982b17d4609c5f70aa5304611d8157896e055c2ab44a988fa12a22ccc5db0b311476278851c981f16942d9856a981b16542cfc5f70b3d302e2fb85d4981312142564c078a5630162ed8556980717642ed85ae9803121c1ea4bff89260a0412641dd82a607740dc4bfd869603225fdc05f00e12fe604482b106052fde11085330bc6152a5fac49909612fce031849d05b901ce02f80fb00e52fc62e3851687a311fc1e88bef896e16ec0abc5db0bd905560aa815708f52fb604484b306052fae24c84ac97d311a423a835097cf125c2584be587220e725f1c05f020201c25f0c0a902850d562338350869f0d54235834e97bf25641ba896097bb0d441a7849d17b7018c15482dc97b3017c03a4bd7826e0e625eac05f05b92f4e25b82970bd217ac2bd4bd18bee179a5e7c15903712f3623e84a70796175c2dcc5eb0b712f2e1c0837a9793129c5e3c4d7178b17545e1c5f70be92f0623e841706ca12aa5dfc47d091e12a2195c329065600c25dec23104fa09ca252c47d0949) (q (ReplayFast.packedGroup 6 0x27845008c55026e09845238a531a7206ac692c2811a4934e6500813714a602a462a8a4708e6119c13086ef13c2028c2598d39147e06fc0178303149a0dd469dc83d050a21b269cca01026e294c0548c55148e1bbc4f08467096611c4138886d03570dd40d58a4c9a6b0664698c19d14f934a602b81950072019a68ec271050d337601a803b130e0c3454a4caf8152028c2598149029e337264cca6d19fe28f23f4c44714fd1bbe3778133027602a42598d031a6a32643f4831b062e311c69484469933119c259847100fe02040d58a628fd3340c0998a0302661fa46578c991a3a04e409280a9014e028c02b84b3022e00ac01680b30606039428b85c70a12163405081fb03fa063454c8aa107ba0fd464a8a96995f04cc0328caf015a34c45024d3783f607c45384d3182161adc0998977060e34c45094d35826604ec50b4c99826604ec64c8a169a6702a42598311062a2ad45678d2d87ea111a68bc4251581326664c86ef8dde04cc5004c998152028c2598d1706260c6c18b8c47088e0fd464c8ab09a2f345c68181331a5a280a697c20314d934b6696858b0ba6141c08586b70266049402b806500fe07ec0508caf140a34bc698c4251a4d34b66968d2e98b702a405380a309662a645fc8303152e00bc14e8c5b032134be12081330152029c05184b3031600bc1818a129a5b340c08586b7026634b42128a02987f02a40538c3e9887090405480a7188534b609980a909662874223805707ba3254694c3f51421346617182d499fb0f740c64c99860600b408b46ef9a3a04cc0328d290dde32bc50246ef9a5204cc377819914091bbe68c8133024a028c68b81ff0e0e33f43774c918152028c2598c4f02fe3264501470780ae32442d5853b02fe003400187069a5304cc09d8d29142d324602b84fb0a323242695c31b188d34a66948d169917322c0c14d298266134c693c44b1439349613f882c9a47284c5fc8a109a33346468e4d21833a2a7a68fc0a10a06178c2a582229a3b04cc4df49719a1225c268dc4b306260c5c4e78bf9139934660998139048e282a68bc1390266282a68aca71048e271a689ccdb10e9344628581af0a8f16ac2a34c638966289c52d808718c5343e68789fa99ff054c67f4d0f84e229b2686c30314e9342e0a981e88b2315dc2c84d09810612cc0ed81ba98db31b40504d0782a605c2682ca5b04e229c2681c0870de5340667c829a99ff12cc04381d7037933f607889be99ef054463e4cf38236261a678c4f70a0133b605c80e499bf09c40d74ccd82723172665c07f035d330e23e8cec995b086c14d499f84fe0a5a35bc115199e1ada3fbc4bd096607b40f58719840a06fa379c4b319e51ade08a80650d6e333408146ef9996268a374c12f025a30a413a86d38bf2159e2f585668d6f045438c84b30fd21ba436986ef052e067c67b86b68ddf12cc37786cb0af616042f585830ace17fc13a845509b20e4437947e9937e03c466689a28dd312cc3fb451183c6089a08ac115133e117c23384b9095a27a413680fd13b5045608a82410e32032c37480ef13d2276c08089bd127627d402c80370fd227ac66f812d195a14442f184f519862794103822719e201a4056897303c6277c0d189f899e30bc44fc47e984a6317c67846e98fd2277c374893b19f7017c023807099f317642be46e98dd212cc35b80f1137933de25986cb0da633d613f8cb48fd31ba43f447f78d9609fc36946e9819612ec22f84b308e20d0c37447e9822a1c6425987e90fee27a413f89eb04a627840cb89f899e7056410681be99e327840cc89e48dd3033406886e899df151c0098ceb8b5613a2421c2070315197e2538565896e175c2f585e889e3119c1a6c4710699045608a8cdb19c50d56278859a822b159414589eb0966197c08a847102760d522b2c56519d612cc4214ced8916129a03cc079148116862f585a099d730bc60e85f9183f17ac2b38cc88acb0a2c2b2823104ea15a42ed85630e32307c5ff819b153d33a624784a7049a066c14b4c1b991a150a3ebc439089d1596259828b0e3224ac3eb822d04ea15942fb85530af208e414b81a1153d1d2660d85648e3312cc39c874904fe0a6438c857a8bb3176c2ec4ce78a1602822cbc5eb0b2d1c662f585670e313396241822d04751c6625987190e7133760df8a5e99b712cc66e8cda99c712cc66e887499c3016c2598c4f02fe32644f14cdf93c227ac2398467096626f41308247106a337614284b304fe210a60fccc9052e307c2b24cdb850220d22a6c1b50a8615042e985e50a6e153466ccc4f0502088a66bc22d0471335654c83151541334e09c829299a30bbc01d806a999f04cc6284ccd810a332e05f8116999308c414282748e3309d411687188beb17dc2fa8c28998f11f411682750aca17dc2ea84a697bf278c21289f0872b2f7c49d411182220e544fb4cc597ae0d5a661c1a513f131260518c48996b120c65a4a25944a085c147813d188132d61168cb4990b100c5fc8c84995b039405c80b5133d289610c8cac92f728944bd897e986b12cc5318bf914c1139602d81f70142141c2728537186933060a783ef030932fe02d8c4f03060fbc5304c938ba614da62cc0b9191128960e681c51449314e4bb89a30236276a27bc5d309ed01e6301807918b2270c629812f14022f5c52940798966) (ReplayFast.packedGroup 6 0xbfa66dc1fb1a5d32f628385d30b160a74017805705c633f416a4c9f98b60c6418b8acf026e287262dc44b03651fa63038a8e836706cc3f48a71026a28123f4c1ab036602a43f48a9314fe29f4539831714f604dc50247e98356340c0d98a5b03f61bbc4f28c83024a02a402b84b3014214142f2851f0a82164c3f48a7317f229d450d8a7d14fe310e21282fa94fb12cc6964a1b83f609c4007801102260bdc0da47e98dde06ac6818c830366296c0fd812500ae028428385d30b16028c2598a7d05d21fa416a829d054634323f4c0a909660f741f087e88ae70b442338471054f04dc1ab41b38dde06ac6818c83024a02a40518057096606cc22383dd07ea0a9c0fa8a1b026e15cc05085070ba6162c6218c47192a2b0c16c829d0605311e0d282e909d5310e37781ab1a06320c0fa812500ae028428285e50a3e27bc55a8a61139a2ae413880b9034a044c6268375038a262c55845738356340c37784bd0ae627bc55a8a6115720c4c1388ab113160c1c18281c503d22a8c17787908ae706ac68186ef097a0c5c1888d3914d22b34560827105d20c1c4c981e90ae5286e15381f5096602a40d981ab088e0fd41ee86ef1a06320c09284bd13b6280c50d8a1104e2069417484eb0622284c18381e912ee15ce0e2879089d7015c64f42a7836606ac05484b3088e0fd41ee86ef1a06320c0928057049613ac5018a1b1422285c0f882a689d7092c0d981ab015212cc22383f507ba1bbc6818c83024a015c09a8c57153e2a5c54e82a785d20c5c27582d683671bbc0d58d031906049402b860318ae316c0d981ab1a06180c62b86ef1906049402b84b3188630fc05085730a0e276c50185d304e221d42c58425054d30fe18a8ce08ae704dc0d586031a06315c0d98c430dde320c09280570142140c28485e30b8e152c2b984d31a7229a41388287048230fc65e8a3698871bbc0d58d031906049402b8a1d14da343c09b8acf188e028428185090bc6171c2a58573050e310c65ec19f0386087a0d9c1ab1a06180c62b86ef190604940518057096632f40d989fb143a343c09b89d9159e02e462380a10a0a141c2f285d30a3e162c0898375158a2fe41818abd053a0aac16982e3155d06ce02b86ef0356180c6818c57197a320c09281b319b6109467080a10a0e174c2c582a799c2028c02b84b309a610ec153813714262fe41818a11053a0aac16a82e3141d0a9e051805709662b045fc8303156a0a7415582a699c312cc495831b1a35336e501813714df134c53441b39906049408a8cdb048206cc5018a6f18b331644e241b3824a12cc13884d319c206cc2a085e50a0a02844958d1b863204dc2854d1997f22b020d9c4b30366086c39c4ce1862a028428285e50a82164c0da801105f532f66818c83024a316e12589eb1542297c54e89c11396028405c85050bca164c62d842506ea0bf20e3c1c717a1316e09289c10142141c2e9858b197a316a276c4ed157a0c445624cdd8a06028262bcd3703ea297a617c0b1089628124e0c4b306260c5c54c898397f22a5a4b8c9710402080c523497194b207fc550450b93062b02153cd1915510a962698a5e852b109444a424584e210941ba889483570a540d586ef024a02a40518057096626f44e189d300fa091468d82a5138a06fc0a989c1032a0a9c4ec82010a1613a405880ad12e2271a285c3e313ad0a9e0d586ef137a0a544e980a3096602a415289c5037e270c0a989c1032a346c122807d024a015c22383dd185e13a40ff82a689d3315c0c042a583560a544e98d1b1386091437789bd00fa04940548057096607e427489d9088e0f7415281810a7616ac28580a1185f02c422589c689d306ac14a89d30152134c153c9cb18aa26fa152c19d13ad0a560d58137137d091605480a3096605240a781bf138906ae23984670356091414a827b04c2091c15284e9054d24ae25983150632348a274cd3b021e209a153c1ff0dde02a40518d3919c214cc2f1854b09a627ec22589e50162088a152c19d143604dc6178d42852b06ac14a8d210dde0a544f581ab0152092c6a282451a920a9455084b30152111c237846709d20ffa152c6ef13d601f465781250152015c259820106360a9468a892b030214ec2d5850b0b1e028415380ad1532261c1ba8d09118e32462128a5e925712cc1f78a9709d32fe454c83750e810a9610080570162347a14ac0a903561bbc62a89db1a7a3242122c6ef015234fc125824513d631544ed424b826e04f450542459a7e06ac0548245033a2a7c62a8a1a848b02a469f8d45035632446a4824503e608046938d14848b35241258245195e02e402b82a5030214ec2d5858f054e2a641898294854f028c2598bf906062a5c14e831705b10a9605484b307ba111c55083e3153d0a56495807d024a015c28584e9014202c466e8295002615ec15282a70ba317ac2e8845a9a9332bc05c812500ae35246a3817e9a9307cc1008a711a4f112c5504c91835602a462a828b048232440f982011a4e2812648c057017204946488d478a7616ac28c80ec9a8b2a7462a8a169a7f06ac377847308ce09ec1238261185e34e469f8d430e3b09fc38e4d43833a2b3269fc24703fe34fa6a0c1c1035d34fe09b80b9024a015c07685170b8e14e46488d3d833a286a69cc9f7026e276a0d5c6ef015211cc23384b308e2))) (q (ReplayFast.packedGroup 6 0x4342598ac1022202c40568a1714f6264c62f8083153a0fa4534842504e219743f4892f840e02aa3f4cacf14a61fa41f18acc8fd311bc23384b307f6228a1f4c2051a1104460d9834d159e2b0418a83e9153a0fb45348425022213963f48a52822306cc1a68acf07da29a403e810b096624b453d819909ca044439c492d821a31721f6c10d084d0fa60d9834d159e0c5403e80570252080c05085050bca147c2a0859307d2340c6218a6887d306cc1a68acf062a01f409480570406028428285e50a82294c1f48a69084a09c40a781b487d30d3452981b3159e0c5403e812900ae080c050836f06ee24b453d8199010e080c05085070ba614dc49784b3189a07040de814902a613a40bf8a3707da0fa412181cf17a124b604385030bc613f41a6807d0966081468481bb132607042994623838a14ca306ca4b07c2295203cc07914890dce0bc8aa0869b119c259837317f20d3229fc05714b22af453f8aaf033200ec171806a854f022408684b3015a30bc1534533806a023a1b9c375036634ac095807d158a14cc29f8a630c1a2a6410982090a9a0dca306c37503660f9229fc1b30a660dd4562820f0a7d1536058860d142514fe2698a988a6706cc1ba810d0c460f962698ac486e7293453a819909c906ce03e810d00ae12cc08781b306e602245fc89cd06062ad453482ab155200ec1718307132602b401181ef0416085453d8a53038a053c0cc81af00d613dc2a143738366043c03e805715820dcc0f7820b042a085c1088a7b14a62a7453480b1029e066409483e5156a14cc17a854c8a67015c05084e90a060f742f18bdb09ea2aa46688acc87cb0c4427483e715990dce0d98ac1021e01f4086844b14f630fc5668a69190e07c40d280b10966111c1ee805706da2ad453e8a53029e325c274853705ea174c2a181b486db02c41888c46838f043414741b380fa04ac0d981ef0416085410b81c7189229c45238c81153d071e0d9836d06e60dd4095810f00fa12cc0e38bf9060a31041f28aa305de2ae21f2c2e905c62ab21efc0b1015a26020e3c211042a082c0f78057125a298c53a8a4d0162053c0cc8445158632045588bdb154a00ec177806b09ea178c299853f192e05fc0d783e507be090c0e34c8181620c5c1f38c4683670dd408681b30c46008e259802298830e4443e4623851e2a62306cc5f14e906ce1ba810f021a12cc22383dd187e06cc306802381120c0c0118c6a8c1b04342258c3f14ea2b0c0d286230c1a02aa311ca75097a188a0d9c375025601f461a82a7036629ac18b80ad03ea311a61fc4b3010e30be0df802114e5188e041898d03d207143114a73810e02aa507c00f05a5273604384b3042206fc01783028ddf11bc23384b3010e1bcc10881ab87fe111a086c6ef021a02c405681ab13ca25cc183844b1a19268e53e844b14e506ae0d5897f826e31022b9c30713250a9e534897f06ea0c1c53141b38896296a0d5c1ab0ae604340568977060e284c0d982a1061a283a0d9c10d015a25dc1838a130356340c50181b3143a10940588a05012e1bbc6418a0b04e226fc05c82a713fe05440f18c80854f015c01c814d19de06d20d9cc2f021b06ac37780a9096604340d989ef17f229f468641b3821a06cc37781ab1a06320c09280a900ae0a9c4d18135026e30fc65e80a10a0a179428f85410b26273453e84b3139a2fe46968c5b1a4e02e408982711a5f2a6417ec42505f9316e4ec8c5b154134b652f8c9f94d2134c53649cd939a298454b8c5b817209c408949a3993e316c09e82a7021a12cc4d18d2d14222fe466a8271112a10f450e4d2d9346327c05481ab021a316c09e8c3f054e1bbc6818c83024a015c25980a10a0a179428f85410b2628745088bf91a4e02e408982711415349e4e589cf1a2f286c17f4c5b993e06ac08682a71a0615cc5018a1d141612cc1388a11112a2fe4504c4d31a2d0a9e08681b30dde06ac6818c83024a02a402b84b3054e04d409b8c49187e282465e80a10a0a179428f85410b26316c66d8bf91a3e310c2698ac09a47274c1ba89ce9a3f2b3c1ba8c4499b72af42698ab4987f30fc0fd81fd152e29f45504c3f9a06297c5308a7d19b50a9e1538c9f187e287268dcc35062a29b2153cd1b027a06ac6818c9f1a3e336c1534d1f9a36327c08686ef0356340c641812500ae12cc05085050bca147c2a08593134628445fc8a1d0496284c621ca1b1885346e50b810d09660dd46914cbd8966112c6958ab51a663462622c4b31889327e08681ab015229f45084c4989662a5c54e8bf906ea2a62504cc3506ea29a2153ca5f03fa2a82086c2d108ce11c4153810d035615ce3038a08821b282c0d58c5b0dde340c6418c9f024a015c66d80a1189215cc0864c49993e316c0d586ef0152029c05184b31a1a0c0c65e82ab13d9043608686ef0356340c6418c9f024a015c62d8cdb014214142f285410a3e268c1388113001a346a4d1c1ab1a06280a086c1ab1a061bbc6418c5b19b6327c0928057014214142f28541021e141c2e98d1f1a4e043428a8c49137e268c07880e698931bbc0d58d03190625dc50189ff189205346a04d27940627fc0a681c9035d347e0d582d10152029c237846702a2347a68dc1af0382346a68fc3f90319346e0d98d0f8152089a686c1ab1a061bbc67ec6b719c32f7c4fd42ff884a) (q (ReplayFast.packedGroup 6 0xa9c5364149810e028428185e30a9612cc1f584e90482052469281bd0382087a0d5c29500fa015c00089710142141c2e985370a0a17942a0851f0a06178c27a820305a206ac29f8271148e0dcc0cc83ef192d14fe233846f080602ec088807d0966225432981131126003405b843b035e26ec29f81c1038a014c342c093133106ae0008971052a080c03e8057096606ac5238a5f06e6066404383ef0cbb13a417cc149037a070462641ab80020a5403e805712e2028428385d30b1606ac4e18a5883570444000846708de0b44201829500fa015c4b880a10a0e174c29b85030bc6152c10184b3033206ac0438c4d0446070469281bd048205240bf41ab85a229b465f83ef050a224a000c295040602ec03e80570356000469b80a10a06178c27a82f9152e291c0cc814f138e15ce5ed8a9519a22a7a17cc07d00ae028428285e50a82147c101811104e2194c089800d035e07040e281c305f2015c05085070ba614dc28185e30a96066466c4001821a00040fe8a5e80030a5410181f50d0e000453582f114cd0a560948aa10d0906ae0d580bb1a6e080c088807d00ae028428285e50a3e150414a8a4704e2194c089800d035e07040e281c305f325f461c8a20852b141c2e985370a06178c2a580570332313c64b824107ce088c6928a9e83570b4410186ef0356297c094865d0001080e05d8111021a12cc101829514fe180c520857305f2268e3dc8a5b084a34c43b347b9841e30fa2b9c603148229fc25e846f08ce12cc16883ef0806245c4498765032a15cc0d38425035229d43dc830703d115ce52d820f18c50a560e382038176044403e805714e204a44d18a7f0406028428285070bca174c28f85410b26145414a82f90ae6340c68b8a5a8ae729c4094857314810a5605d8a71025201f402b89a314fe080c05085070ba6162c5078d030529283e4e18a7e934702ec5388129141e340c10a82951345283e05d8a710252044403e810d00ae0d3405085050bca147c2a08593141e0be40fe8a1b14b5283e05d8a7102520b44377829594b60a541738a7885f312cc52e4079833201e2002c07d00ae028428285e50b26044400282f88d0f04340fe42a594e229fc2698a7a852b01f402b80bb1a6e028428385d30b1614142f2851f034e04446828a0e800301f402b80a10a0e174c29b85050bca147c28185e30a9613d40888a3f14be066403580010006044c0bf827d044508064b8820102f102ee05d82071a06018410c8111021a12cc528829518be268c0bc8a03004602ac343842514250a5652880bb040e340c0308219022204344d184d1052a282415244d186e6008c26880aa854b0a945364a0984e2194c05544d189a22a6214acd03022204341cc84b3156a29a45678bf904e20a54560498386e62a5c5fc8d2e92630a8c17f4685825204ac54e40bb821a317405d43eb9916028217ec1f9189d02ee088810d096602ec17e844b19aa0fac4c142fd81760bf4275caa115390bf605d811100fa043402b84b30256112c4b88373014214142f2859307d62a5c0318bf915321344055820505f91346259808719221a1a1f5c373148e11bc23384b305a20fbc20186830d0a245c44980ab040a297c11281a90f7102ee05d84e50966112c6958acf06320c5468c8cda817713942258aad025201f402b844b12e2028408884b301760b445fc83eb09a209c4504889489a3018c08680bc87d704a403e8057014214142f285930a82147c08884eb1436311205dc9710222043423784670806336c05d83ef0d06224c13880bd89a629cc53440bb8a0a17942a0851f0252044403e84b3159e24c42758271029e225408981af1126134405b80bd0176070421a83eb17a226ec08e8c791331286e50d82f8956317942c94a0f941e044a539c20514e50bf617e8a5e955b294c2698a58954b28fc1f4897c9547261c1f48a5e838f085c0e341ab88de119c25981ef03552a865eb8a0a94a30b4461949c386320b4402b8a51053a0a8c5f68cab13860b5a53ec0890605294618c805705a60b6417383ef14a108060fb8201148124be030892e94ab2f5c5024a4b97ae280c1f48976946f29b41f489988fd311bc23384b30fd1285e5eb8a1c9423085453e49cd97ae28424e3c05707ba34d427441b3825201f40d949c385ce2afa3f4c20b03551bce5eb8a028cbb0b9c53340e780ae270c05c80e701ea29422b9c0571a2a29e44e380f501d50a9e101807d02520a9a088c4e5022113ae28385d30a6e29b404386f314b209ec4b88057193206540a5817f048e2762272c10d07310fb61238706869b07d40ff8a40854f28fc0d989c483fb084461f41b38172091c6444111896606cc1a6811117f22ad415384eb07da2a746438acf09ca07f418c807d00ae053c49683ef139a13a21f6c4eb00fa04a41f644eb815a15ca1f6cacf03fa12cc5fc8ab50632015c05085030bc613f41f68a7b060e188c4c943ed89662fe43f48acf156a0c640fe80570142141c2e9858b07da0434103802287db2b3c55a831900ae294c1f782d6854f06cc1a68acf096604445fc8ab50632022403e8a690de6294c10083ef054e0fb454e812909d50a9e1a68a69022202c4153820514f513ae04486f314a61fa42598bf9156a197427589cd833229ea3f4c4b317f22ad41718305155119760868205004504460d9834d159e) (ReplayFast.packedGroup 6 0x236239846704c2027c138808d096605e413884b3048e02f468941c7835606ce1ba8d23048e294a046c271096618fc320882d106a0bd405e842505ee02e452c814f036603b428b85c709ce151400981af006602340e0868482f329640a4c4251a2504662258a5f14da1bcc537411599c2045205bc0b7021e228a088c3e5158104362c985410a3e0dd40008a1b12a5039e000893e813f027c0fd81f9148d027e0738a5e80472a241ba8a8e800b06bc006814f022629341ba8a528003087c0118111043e008c000810d000a109c4f14005813e00044f289e1033212cc0028bf905e6008c35b846f08ce04640bc840319521cdc382830718cd04660e38022800b087c011810d084e008c08680050291044608682130526094c00089e8813f24b4011c0010046087c4f540238966008c5fc8c328047027c088809f12e2008c10f800113f605244f289f113c2020418a8079033202c4043800100ae12cc05085070ba614dc4de824705f205fa088cd03043e052205ec11113b1027e000810d013e02f4011810d18a204620fac6fb04fe1be208cc34d000227944f080b1033226f44fa812d048e03d4383409f821a31440118001096627944f881f50102027c10a844707ba27e41b68079823201e204fc02300022794272809e82332f5c4ed409f8002278404081f500f227dc64089f88047000435b810d0966112c01189eb06e6021408c802d013e10941818a98813f008c04f820514bd008e225810d03fa340c1038c51004507f6000810d096607f4121808917f20c0c4f7802d0231090e0fe844b021a3144000810d13de05240318a7283fb112c4b88001021a015c25981fd05e60224181802f005a0a741558c3713da27ec4f08ca900760b8c18c82d90b0e16242c785e30bca16ac2c284e10a760afc15e871900021adc21983a3124e015c64189e3029e325c6608013033a06541248243064218120fec10d089625c462881fc843f043462841fd85a213b4000805713f627844f8814907de0a8c67f82d913be163c0a581950b5614ec0c04149800233f2098c07f1911008e00086b7021a27ec0118bde822310944e240e783fe28fa05eca1118a227ba05dcc6109e9027e000810d096627ac52f8085191e046203cc12d0262274a007ca6319fe28c2000c10d0966044400080b1001e01e41ef8a05060e153404f81790c06268c520409f842e315203cc92d001f0004058800f013e04440078079021a02ec103806109a101e603c8271021a044405d8653125d02ee03c8111000202b400784b3043e261c1b98a47060e2a642128d210ecd02de523837308de119c2598403152e0fbc48b4079800202c40078079013f29541524079800202b40078a4b154601e46818d2c80f300040568aa51496003c51b810d022201e466d8063017901e6237846705a20fbc20186830179003e00080b102220434225800f07be29c404182710ca202ac10a8a410e6200040588d308003044408680bb0002027c03c80e702f2180c05b8319196e1ee468d81990291039e0e3807980020444259807901ce34ac17f8271112a10f40fe42ff8002039c69584b319aa0dcc54e8bf906322732073c0790002043417f80611422085401180e7152e0c4454c42ff8002087c4e084ea854f07143ca421f8222080e2398467040309840d54079800201e469581fd06320c541008bd712550806259850a83fb285c56740b7952629fa03cc001021a07f403c8c35062613945344079862e1bcc534400f83fa296a000c0bb0222080c000800f02f2180c10080b700f2052602b806508de119c25987310ece10ec0d48425190a1d9205bc0bb0002003c301820102f2080c088807d0216043402b846f08ce12cc3dc8a3f03321d9c21d876508060b4461a8c7f09c60282007c1c70001001610b828e8003080c05d811100fa015c25982950002340c62b80a10a0a179428f85410b2600140a4800f1306315c14a807d04e2194c089800d016e02e40d781c1038a070c4c58d27043d003e0a48005052a01f402b8203017600046818c57014214142f285930a06178c27e8111001e0dcc4988a99060e188c4c3400f8292001414a807d00ae080c05d80011a06315c05085070ba6162c28285e50a82147c08884b304e222543298113001e003405b81af038207140e1821f08760b6210fc9bb133228f40288092829300046818a5f052a080c05d8c57022205240d5cd251a750526681807d04823162002c29500fa080c05d80011a06315c2598215000a05242238a1107ba2a5c6238a9e8293085403080e7822204345044005842a340c259844714220f745308c4714d5000614a8203022201f402b84b3000225c405085030a0a141c2f185e50ba6152c28f85410b2614dc0d5800501ce2a5c523837317f2066454c8c9705fe0f741508bdb1529039e0888971052a01f42598271112a044c00681af038a262c0738cb914b1039e14a807d0222015c0cc8c97054e316a002c1ab052a01f402b800112e2028428185e309ea080c0028a97148e297c0cc8573010e12cc1ee865c800b0a5403e8057000225c405085070ba6145407381ab052a01f402b800112e2028428185e30a96080c0888199043e05241ee8005054f12cc21d889504fe088a002c203033201f402b80a10a06178c27a8c45157a00145ed806b155e0bb4565421f8002)))) (q (q (ReplayFast.packedGroup 6 0x160c29742fd8b6616c217cc5b30b490bde2d9859a85c716cc29642dd8b9a170a168c5cd0b7909962fb8264857f17dc2df42a78aee172a152c5ab0b910a762f984b6852b17c425b42938bd212da146c5ef096d09be2f684b684cb173c22d412984e204a40fd828684b3016c17e424981720164639424380862fea10ec0611085080e2418cd682bb12640ae4201890a2f9a0eec08703b907f624383d6831701840c541f5896610aa0c8c0610321063e030818e831b01840c641bf810e06fa0dcc087037107a60438bce83bf12241a141c7896610ba0dec06305b901de02f80768127020c04941bb890e0f6a0d9c48707b106be2448348835712241a2417989120d020a4c489068d0466259842c822f12cc2184115896610a2088c4850961039e24284ae817b021408b402385e6008a05bc49718450006000895c814300044ac409f8002252a046c001128501d6000896480e304a402d824719d9011e2d58574804700146668005051611cc233825d000a317c104828f0146029c011800504120a3c053807101420014104822718be011a038c00518be039a011c3e900460064073807500e1011e25e81eb008e2fec03ac0ff18a5004e0098ceb0a75008e2598718801f00044a74005800a119c2388c5102760d42002c0051a06003c4f88115142227bc02e83110046276c4f289eb13d2000449d8d0313c607ec6418061020205e403889df0066010c0e18973137a02bc096808c8047003c0028d0308960452007c0231506008c002800f0002254c030810100e201140218cf3135d008e0078075013e11cc233825b03562f5c011409f88be119c25c8101095a09b203ac00f000a01d4508846708e2331203ac00112d22f5c08c400f800a018407380bd00e9001604f8005001e27ac4f089e913ca000449d84bd02f202dc4ef89e303ca064c0e181f4813f276c002c00f000a2a6404f8aa1148e2a741ba8a8314e200044a98179145a064c05b8a71145a12f452f81e503861bfa04fc0051415008602f804700e9001604f8bd70042044404f8021000206ec00284d312c22a3c05bc05f010e12cc0808179036601c2002c00f0042027c05b81bb096604640a48a6904e210940e380051129052601084d3037504660008118816f29ec0a48375035e02da0ddc47308ce2b3c1ba8200835f021c00084b3129604040bc81af0367006402187f7037906be0008bfb1295052612c8a5a813f284c0d980a90146003c010847308ce12cc13081490376027c0ef8a011252281450e89bf13fe091c0c9871d03560dbc1bb81af19c506ce1018a12835f108c20d81fd104d027e04384bd096631940dd4079810602aa010c07912fe008203cc4b3013e01e2010c4b300f2021c10881bf0042006403a80e6813f021c1088c2e80f301e42338471013e043609b8350813f01e4053809f01ce02860218074813f003c03c84b30152111c1ee834d00fa280c1388a051402016c0a7809f192e06140cd824713ad027e0a785370ba6150c12481ae80f3003c1a6812900fa000403c8959149a298c02d814f04e2284c04f804317c62a2204fca6314ea12f40f4898d038a02bc3ca81af0a82179428280a107262f5c5604079801e080c5eb809f04b2071c08680430486001612c827117ae0d34094807d06ea294c02d80050bca141429a856f00f202840d9821d0502313a0d9cbd7025206cc68e407997ae2b1c25d845f096611c417a830d00e62aa41a389b5066a222a002c07d0a3e150403c8004821b09c45eb800f069a04a403e8001128a0e544b0805b062604342f285050a6a02840d5886d0482087462741c784e2003c1a6812900fa12f425981e904ca071c0e280af0f2a18843cb837505ea294c050814f1a2109960008395054e24d212cc27117ae000425e894b14f6017c1ba80b7020205e40f28a270f2a07242e28980813f2f5c5348375016e000404f894884070e64101424b8a120282101cc75040509260e2897684872f8c05b41c7897a07a44c0899306ea1e544bd80b702f3011c5f140b788e6119c12c81aa80f30704286400f88ce11c403c800f051a34e2007c00f00f211cc2338261049600044a9813f15060404132400f88e6119c22580b7149a09844e7824702f2003c5614179958a11bc23384b304e220d421d83fb106502de22580b700f202a4051846f08ce12cc0bc8137038e06fc017824301cd071e03c8179026e112c0a4c47308ce09842598a0304e2052450e417988e6119c130844b016e0b4403c80a9014611bc25981c7037e00bc0bc824387f62f520e3cc9f04e2071c2598835105a109468f400f801e065c10fc71d0e3d02de03e807919361fa427682431532291c1b98a97195e0a8c1f789cb017202dc2128a5f154633fc516803d043d02de2338a470fd20dcc54b83ef08de100c25980b6848701e43f4846708de100c239826109e204dc12482431402091c4df42438486183465882428493119c237840314b2276455e824715a20f9c121c833021e216a10fc01309c217942c48c9483fb09bc2678bd082f300044b4811989a6258203cc0790966021c1028c2e811b31b40474079811a0a5403c89ea811b320c000844b022a046404689531506027c50540bd808a010c629409f82020502046c47308ce098404f84b304e2023452689cf158a016c0a780b9048e20d421d8d470309) (q (ReplayFast.packedGroup 6 0x2636068823e8b9f034419e85cf047d1b4e36984d686730ce44c5c459047515962b28394930f099c545492786b20d6c403407183fe01c2233c19b08cd190601e8926825704ac3204605891218124c1c2090b1526061c0852887b307ec1ec497f88fa2f224bec38117c915d610a857492f70a0460e43cd815a0f32021c04317b107a610681e892ef032c11f497382a2062a4b8c02b002e05d24b4c151031d25961d481fc80d711e412e405d80d601724b0c13d0731188e0a7862292bb014406f49599002034446d4953894209724a7cc3101d5252e0a581ff02fd25261c28c2a928b0ecc0184501876a0c0408a4345803603620b5c501068a05aa4a1c383063e0cda49fc4d5178a12a249dc389073d24d6235847904c124c605a8cba925b04bc65d492b88ea0522494c06300c212741ff4357893a0d5a493c1cd011d0d561aa8394922f0f24451cc270475224e0a783e490b707e465144e5832a1392421c1a717790a262c38cc281430a245854023804602822f1c3830bc5195613f8654906b0e34274483388aa08ea345c5d70aaa17b2329c6530d15029e053806307320d3a3fbc3a703f91fa623a846906a51ba63748afe8803155411f43fd880211a41fe47b9871a14da3cbcb5902362cda3b3c48709951506193838d0a81194e24e86528ecb122c26a473784fe30a2398c5d70e3f155411c45ef8bde0e5238ecad502362b7238cc4ef19c901ae008800300d51c1e1c084f28e0b13d463082d288e708ac23946ff80c60d4a379c2d10471126624c8c228837106c0c246ef868217fa374c19316091ade2aa823a8d0f0f9c56d468583362bb2341c5cf19c919760cc819516f5194e0318061074e0ffa159c4a10565017602e81808ca30ebc08b464186ea01f21f4c12707d118fe19682b708f5188e0fc81848c4304b4076460d859a01440d94605864e128423d439387460e4a2edc45308aa176a0eec3a9095e077408a4603874e30022fbc38107220de22fac281053112de0448087096d055e24181568be72e0c5c78425172d17c6013818a8ae715cc1cd45ef8bae1554672455981060054043802702ea07aa168c2d10ab117b6115823a8bd711f41428bc882af055c10145e98bae155410145e587460dda2f1c31f0671176e19c85d38476173e181859c8b9b00d403345cb871e0dea146c28d05a20e4a2e4c3a708f5171e00a802702e916fe18185be8b8b08b460845c387220dea2e0c03500d233c41e6424f891e08c413e824e8b7f17841e445bd841a05640c645bb85de068c1e287508b67081c2d241d38906155414981d3047d16c621a81a90bce32cc13945af8b4216b41cd45ab80fe07c467345a582a206322cdc31505460fbc16c459381ea03aa2c7c49109ad162e09a80aa8b0f17d42ea4583965e03d458b458180c60d3a2bbc05101b915d61fa81908ae70bf414a456f810e083c055456d83ea2fe205cc0b501722c622b1c57b0531157602a80308a9b0ec424f847a81c330142be40db81c2005c06d41dd842207722a5c2b1037915261c883810735151621c84d48a830b1c0a4453f89420d5a29dc327035514de19381de8a6b0b1c0d945338942096a298c3a9022914be25083508a5b0eb4018452987220df228fc2f70bbe12a228bc5a30b320ce228ac48b0951143e2d685af0b2e176419c8453095114361d683ab0061142e11280aa86870e0c1a1450999f20a62283c5e7045a32cc13c4505845a09e2281c565095113f62b485d909510d0e18f837e85ab083c669405b80b6163c64e81ad194200240c0417181020c541a140bb802e05c2035c2d5017601aa278c137015513b601d80b1034a0bbc03544eb875e0452215c0bf026630da201c1c308550ee60fc814f04e2091c20142b5877211ea159c2b5056611ea038c24700e230c40bf44e9864e05e2273cc1b0369100e20181b489cb052c694850f02fd138e1d48c0088bf011422f44e1889a132a26fc38d09951346104813d0155133e09e8430896f0ebc0e344b183e60f8c21f44af8752071a256c22d04e512ae1018c1304e5129e1c681de88e708e42aa857b052d119e0f983e317ee060222fc0ff17f505de0aa81768807100c2a1445b824e02e465d4431842e02aa217cbef036110b615482ce885707c40a68c7b022510a614e834105310ab615782ad08f5109e27a8c771975108e0228bfa883714e45f880ec8807324c12c43eb8942098212fcc8d01d9095e12b846d04bd0fa605c80ec87cb016c27443df891e331a1edc1270dd1017602e84de87b301fc66f43d7890a2fd21e7c06301550f3603d853280d7015c035406780ae019a036c05700d901a602b806880df015c03743cb88fe0f320d8c47f079d05fe02d817e811f01ec047411380fe06c203ec07d02250b5602e82d485f7020417d42d380ba0b4a16cc05d05b10b5e02e82d6830b016c0c2418180b606020c1c05b030503b602c80ec81d3016407440eb80b203aa072c05901c908f6241823c8477120c11d423f890608fa19ec48106790cee240833a8673120419c4239890608e20dac07f03690f2623e84a6872b11f4255433789020cda1c9c47f07910dde23f83ca86e712145f5436f8bb617021b6c5db0ac50d362ed85ba852717ac14943498bd615221a3c5eb0a510d162e985308687178c66e43418b061602190c5830ad90c0e2c1855c85ff) (ReplayFast.packedGroup 6 0x191632284130ca51916031806107fa10e44bf827b14c61914140866894c7018c030849f153e11dc130494b87ea1b6a009c14b0026252a320c38b14c502be05786409403120c5004a9588fa33a2549ca9303a307440e98a9495270a4c137857b180a2a4c14d4a6188fe2982621c0d119c931064a48c07980e3392284c50907912b1e56381b8987f0e4460e4c39810602241874c37837a0d4a61acac1179130ce2978c2f88f214ca277c22d04fe13ba064c46b08da0322615c2c71801309e1d582c51801309609e828e98470aa45604a9f893e0ffa42aca9f10a9306e14087c8957b128455e4c159016250c4084a2583d607b411281be813f289404f4c13845a2fba070c16101c1304616283290291302e22081f49807115426c4bf7834e12b24e6c49d13992fd613f80e0954709fc5514be581122f925f7c27f04e92fb602a8c0097d70d841ad835f11d62f9e206874e817700ac05d4be5855600c25e8cbd110fa0d7c4424bd186b62f425f1cbed00092a7e54f8365170513be27782389347120c4d141b984fe0a62070caa301c2080a0a9c3a90a62071c0a981b8974b2e945efcbad09a62ec25c1c84710920d6c4284b03893e2b0423d46f597061bd255fc27f1051087e55f821e8cbb2c0c577865d16e52f461b28878979f05841014bcd918209fc4464bc9894227320dcc1c7088606e25ddc7a706b61e92560c23315812ee63d587c106b21eca581cbc916052ece5dd8bb309a62ee2560c23500612afe14082850e551b6e10a818c86c70d8c36b836911b10d8e1b1835b0db524fe2458ac089b7135426d8491114a09fc4694845891624fa37ac877050a21121aec35d0dea2afc4814bc9833e064c57c4ba196122e840cc8b94978f1284197823508f520b626b882d09a92f162058710970b14bc1a7832d0379218e4b083ea905b27b413f882f072220b2369c27f0da609da283c4830a0d2156431885495432a8445a88c106b2233a550caa106be0d6c4564b03970a19745814bbf846e0ab25cbc86b050a20ea5c1c28104fe20da5bdc8c90722233a5b0c0c1018611ea585cb0b170a067458149eb840609fc4f54b59845a08ac417468d8c2e10343464b378bd2330a565cacb13d92c2e0cd81a515f126d64da876495730c7c1c18ab8960b12741fd4aff82ce2a3a576c26d04b92b76104829095b7127c1fd4ab99572179a56ac6ef09ad2a26544837695a3127423d894587622512567c2c10291296e22c837a836310dc0d84587874610cc52d434d8916161a0d8c47f02ce09bc1a68c05047e08e406584570362052252dc41314b5075610d81d4959b114c5e541b1857206c2565cc1514791bce13180e68bcb1bcc2f24ac781c208ea562c2b909d1284e23f8a1295870e641a84ac1978e12a255fc36711c12af6196847a9573167c1bd4ab584c60442557c22b15392ab61d381b295530c7c5e545c9890e1722552c31f0b850d861b0840b081a1d321aec35d0de91d7e1ad835f06c61b6a1b0c8dd082e1d7a1aec35d06c223ba431c86306b22142550caa111712a8e10d8296924f249c403881f06b2203a493caa3124e0d943fd4aa38ffe0d7c4054aa186ca22a254fc85306be212237ac6f50dc60d64375456588fa159254ec48318212a6653e830e952f058411c4a958af60a6a549c1cd047d2a3e6618bcd0bae115c38f4a8988aa1bca541c0cb0a6d29fe1c4811e8e03059c0b2870094f703344eb43b3893e0ecc23d4a598906296253cc38d02f129d60b381650e1129c61c48385122129be1c48385102126be23e89ae8e7b104439e47b7886a1eda534cc05069a08f453481b0935f140c1378455135d29b61d6816d03f929ae0b0876a94d30ae4065814894cf0154028814894c70e141c488f688e70a042394a61886e0a4a37dc16702ca1bea1c9cbef0725297e1ac82bb066d297602a82ce94b7058c5e645d38ba60cf252cc29505c6048a52ac01904390afe15f85d494a710cc21a878094a3236420b875a8a5b06ec0fe82cb0a5929361c488b8949730942274a47816e206a2e4c4a10b911cc63988bbe9437123450d4a4184562ffa51fc35b0a0528f61158238946f0d6c50b4a2184562882518c1650e9528b610c81e493af0a044eb4a2786b6277a510c15f0471287604581ec943710141e4498b93160cea50bc0d113bd140e241850293bf176c4ef4a13874610cc508cbef06ed1cc61158730941f0e9c505c49d08f52826672823b045620c23b7c41708161dba4e7c9cf095127fe1c689fe940b114c26c4a038736300c2524a0188fa11fc41049ff858e05e24fdc281137927e6087850493ef0cb401849f584320a6a4f8cd01095127be1368a2893db124c14084d693d7304c25645c5890617124f4c27f1986302c25649e599ca309c66149e3821e2d8215bca7d056e0aac60049b5936a17ea4f0c5ed182a135a4efc4a90673175c2aa85970671276e17e839e93b31cc41ca49d789de17b24e9c5d7079120ce149826f0bae301441983c88c7f18fc53e49cf8802175a4e6c32f08f5272e197853e938f0cbc06449c587220a2248dc9210722246a4e1c29b19f20f224e0c01b02e926fe2828c130405161e2c384a88d171a2c5df48a3845603444518bbe937b14245df49bb859605bc0d949b58bb2330a4d7cc050475268e23e8481101d266614985d71985264e1ac835b11e5))) (q (ReplayFast.packedGroup 6 0x320450a4639936e323c5644635809e321230ec26d140d18662208c4c8c2b18545bf8b95032a2c2230ac615033a065c577461596e6068c57c461196162e8228bc31f0a2e0de2300c27f050220ba050c6e90c020284342460f85022afa305c70f0df61d12300c6e90342068c0cb8af681c3126c379401d81c21854300801d0c3a18443fb815f0c161864307401d803a105c326801d082e185407086010cca19f431a822d0fee057c10185531966043c5f74619821e33d230ac01d081a102c3094481864e282a070c01d01c2104424040e18cd6196431c8619002a009c0ba86010106021c13f80e10c52079c10c810f0caa0a5a300c01d0cee105c30a45f181a230d22a2c38d058e30e2240c01d0cf6104c30944698dde25ea014c4910a890076051839908d212643488689070200740148087072206f41938c61181627fc32386970d262804249843309e60a043394469814612041cc85f10c6611a41a845f188ea18ca240c4990d2e1a44051868907321a041c88481011202142f88663021e2d8c2108ab88be3020c0128015010e02145af8b3f0236037c5a7449783160fea214c089010e19420a0c389085104761168ac6803b126400e411189860dca073c4c1181102860ce81a503462dc200ec6630c3e00740d181a50ce618f4034c2030aaa15ec4f58cf504e20a5a00ec069003a028c0128015023a126c08884dd01ce098c0a080d9014218ec30080cd15b1028600a802501b2009c052818d0141047630f80690d2a103c33f40a18106021438e8687014101a603487f702be02dc331863d09de19ca050c7971695007600e80a501460a4200ec4990ce6191c331827d003a028c05285f101421a5413381fe80d301a424c8693197a1a54050c0a5014600742f883fd0872191c2498663194619ca034c0690142044624d8015156a2fea050c693010e187c20486951816125c34b861f0d26020c04386630ce609fc2e380a103ce18b410d816303522dda050c6730c3e08643318697086611fc041863d02ca2ce408e8cb480d3044405280a300d2196c147866d04fe029400a8027031a18740ba8afb032e2bc2034c11100d20f9c56b8409014a028c013828f031a183c0508afa95af029405180270cb20a3c335827f031a2bea342c68515d118ce0448087038d04460888497814a028c1474111816e0442050c015004e05d4043808504fe19ac319861102ca028208ec11d17a5044631e8693002a021c01380850cc6187c0ba816515e2028656f827115d501a665c8069092e044405180a104c6050457340a187ba0294013818b15fa005457980871602065c0508ca710b502860438b01029e0214570808315ae029405181c907b2028265cccb909321a4c65ec4090c3d01a60518399010a2b8404480690d1132e630e80a5002a009c0c68afd032e2bce0ba8af292570e34163892b0a692dd625a841316e932de1c2838b110532c61c28389111d32be1c48385118532ae0438089095d32a61d6816d0a69328e13f8ad595aa06e264fc3890525326e13f86550371326667883cc925304d423089290156118422e8213042e0fea647cc8f1902050a64bc0b501d1325613f8886992309fc39745bf891e16fc51e4a6b8e2a20640b1877e8e031c0453587bc88af115c11c4c8f98ea2862375c6eb01a21ae246cc0d111b124c6096893099170a042844c7f890a122463f88e0872710cc1c94509891e14224c9c0d112051bfe64086ff0155247e4848993123d23a61af8c8a91b723a44c988da99170d9447f4c87809210b2642c487091210b2640c45d08c6043263dc45d08c60d4409b81028dff117423186fe98eb31d463d8c8106be31d4641c0d10e21320663d8c75090a034438d4c7b98f631d42098415090a31fe068880698f731d4243848518f60d7c068882098f7121c244895898f3118c22e835298eb121c242848918f231ec484841718e931ee2428489082610544704c79890e1214244875d0ec610443a64c75890e122446d4c73893e0982636c3af03e9319e0b28b3698bb069c5164c3587162a72255c22d09552e1e62e853696eb05945444af5986a00c2374cb750dd22bd25bacb75033206545be4b7596ea067c5c3422f845e08ea57fc48b086e2bfa632c32709420d4a631c3910ec90aae5f182ab00093186193852e98bb014c0bc4c5b850a08c41394c0b875e302a5d1c44109d507fe5d183e71711060e0ff8182959b08440df44d587222f0c2cf8acd09a91bbe37785f48f1b12041c582928e131dcc38d81670e1105ae0b08163104102be05787d502c21e32057c16502c61dda01ec03d039a05ac05745f18be202aa588c1a500dd2c3e01580d880d32c441ba8b0e806b00d40344c59846209d21dccb27162e2c6458f83b916412efe017802d177d315e0f8822287cb0564106818a81bb011406e4011801600441f24a8f81962792544ca8f08a22a22629c0d10716277a1ffc3b105b60ffa627c47908da0d42626c3af07f531261978352988f0e141494c4580aa2f92304c0870106079c3044a9f825e24c2169c31105460b4a531c12f01d925fe1d481f48cab19542bd46698cd20982347c5df05fa30b2346c2f3022919a613d834c8cab159c322465381a217b2322c22d04e90cf61c5833c8c2f11dc234825c8b03185c2c084990d1d1606322868d0b020e3c14486550cd1) (q (ReplayFast.packedGroup 6 0x148c27b824b008e2c7c099817f17b62f545948ad309da2cca0bfc21505c104a60c8824107d1011e29280470a8e1484649814f048e0f640bf821b025106b659981a385e22cba0c1c3f307ee11ea0acc1ef0267007c01280030155049600182908173082c0554071848e253c0c1406d835a188a001c0eb166602e458f819d163604cc09a8b1716322c9c1238583024a01c428c8bf1000606b427c806d07ba060a0a6c0b101d504ae0fb822280db01b417782e916522f6c595412582662c5c1248b1881d70d7456940b986ba2b4c2c18b1b026a2c9c09b8b31017203ac18c40b9963604d45938133163202e44b5815102b22c7459082710e661cac1c4812305fe0b8c14e857f03961be44fa81e681730d74569858316662b4c054896f12da04940d181a516622c745928b2312e6169412982510482095458b8b27163604cc1138b190172075c1248c0b1642144c1388c69025618fc59640eb965e03ac5988125826e2c6a075c94b16560c5c58b8125015206340c5894b07ba09045958b3301d60b9428d859105ad002e0058b2105b20f742de400d80c60074055856f03de084c1048b21163e2c8c0a7800d030202c429e82a7096210940a68b2c86bb091458d431989a62cd2122c24500ed06160de82a91651003600e83e308622cd2004c43f084a15b45964007825a0164123800719423224649800d0309001e003800908350b8659a8319062a2cac5968c0b17f107c60f881c3044104fe09f82d683f701fc0fd8ca0855b0ab42ae429f87ce2cca122c1011649089652a8bd883c701fc44941db83362cca0dfc4cf003a2cca0cac4f11635053603183e3033615bc590814f10b6119c63781c309ea2c741828b2909da0084569414b962e160c1f6413f85ce2cba08ac3ef053e0c6416c40fd86ba0d8c3af836b06ca1b9a07bcc95117503965b68ae501ea2d4a06fc83f050a21ba06ec0bd027d026e01c8d0e812f0d6c06887f280cb230406887f8807f2b042994039807e00e41e6893d012e00fc4a6803980721214032826d02022684047cc8f1429019654582e1007300e4244845f01ba03ec503401b803606f201fc09b090a023c136803f00ca00e424481bf0205026e047848504da03f41338241007e076c08a81c1013626cc4d3899b029a050c6678125026a26742c989ad0a2632941ec409b811e12141368267048203bc01f81db022a07046478a6513a2053405a809b01ca144c6528143199e04d44f983d91535023e5038147091200e401f81bf00ca041a01fc485091200fc077826d01b603da01fc03f090a122406f826d011e036c24b40df807e045401c84890382052c06f805309ca121c4c485bb1329052e263811502be07ac0328103010e089437f408f811e2a4208ac03f022a078c0ca8245089611844ca84870b8e11741128511079e0fe42d9814a8a23265c09a8137130a134c4c842458072078c12281c109cb02b42e04245890a1224077826d0aee03de24b80f71515078e08a81c112f202b401f81e301de17020f1c48513dd023e243848918fe2564209808e822b078c0ed8083032a1184112844b007e07d451d811503c6076c511808300c60f3c18384f1130604cc5178a35145609144ee4115889628ec230845d07f2045403084f1146a134c62a8a2a832b08940ca80ad13fa14444ba4195807e139424281c112ea06542e044ff80a6037a272c1e313f906fe02580de832b03bc30e414b890e12140df88f50ea6104c4784115947228ec50f83e3033a1d4a01cc02d002e121c24482cf022a12140a5803904da03f424389710329096e3a6835b0e9d065624389fd143216ec506414b807212240a580ef01b5052e08a801f004a08940158039090e25c451480bf13ce052c4c18a068297272422e846504b62a040c58a43032a052c0384039890a00e413684ff151500e607784ff022a01942438971016628cc01c86390482041c4e8809b01ca2fc427c803f00da068c564409b8482026c04a812d09ca2a6c1298a4e8c7312144c344ff822a019400f8025191e125c63d850a892f121413689aa878b1a6c06886a085c3323c4d542df82ca1db208ac01717b204520dfc1bf07c60f9c55d41bf94ae0f845244115844a00fc49e844b12ce258c24389711282005c016801f004a121424484f112be0b3c4aa83c511e61d44269840d12a224a4478409781fa256c6478936811f320c3a6403f98f200fc230845d090a0894225808f04ce2a146428bdb0032125a047c225022a00741e78639007e023c4aa83cd190a014c63d408f844a045400e83cf022a0bc40928241007e025c4e8808f01d5045601f8461098e08945558c850c6a112c182801900aa04540df81ea807f00fc17682b185de2b2201fc03f12c618e455b82df159100fe24282e1007e099c5438639129900fe17582e11566090400e82250c72112c1e782b1007e0f36242826d12990ac64b3848708c212140ed81e3128e07d44a083c5060e255c2128771082e249204bc48501de09b4545408f83820bc4047898f0c6a2a9a047c51309fe0f3201fc0ef024a18e404780eb007e26541778932811f24e417789d4807f00fc15c86390a320a9428984ff098a0704187808f079a112c2a582b1012e02644b383dd087e106453e463997b2011402486390c7626c463a8aa68c7708945ec80450c720bac5ec8015079e) (ReplayFast.packedGroup 6 0x8c42e84127886e059c2dc855508ae0dda092c3690a29045e1a081b8822b17a428a410b870e28fa076c3650a2903ae0b98d0b02e9038e1b98266819330a42fc85670b42296c13a40b98716173a059c3a903fa300402a8d06813b030c4fb409989ba057204acbe308f501fe1c083910b5e0dea03ec1c7061207aa033c16500ce08fa038c48317a501be22180aa80db0b240d5406785a20f2a031c3b105b60fe2030c251030e33dc1558bc905590176016834480b7033c0668808801300245a18b3b03862d0202bc6db03e900ee5898b1509a62c32003c061000d007e19389fe802310e44bf400d94421fda005c2170b1500260048b9903922df2004c1cd038a2de2003c1510559000e00580091656018c00f8007163e07cc1ae8ad30332053402b8003001a2ccc00e80ab04222c8403f80111942078c27b83dd09da0612008c00d00122cac0318003166600740558217164e04b458b400d966a007c0038b1f03e60d745698199029a003402d8b26801b0024595800b06ba2b4c00f8007163e0664001800d1665002e0048b2b00c6007c0038b1f03e60d745698199029a000c02d8583164e15bc590800b00222cd45ed8b290076019c27a8b3318de0f8c42d40118006002459580630016007c0038b1f03e605341ae8ad30332016c593856f05c1002e0058b31003e001c58f81f3029a0d74569819900b62c9c0048b2b00c606fa005c01f000e2c7c0f9814d06ba2b4c0cc805b164e0024595806300060c6c1898b35165a085c635400980160d74569801f029a001c58f81f303320a7c02e8b32800f00441068b21042a2cd400f814d06ba2b4c59981a5000e2c7420181f1084a153c59684f7060a13b45944007803e004410a8b3516660d7456981a5041a2c840f78061029a001c0a88009188a2ca417784ed00de13ec0368551044206a4396406f9816152c3a983e1165501b61ae8ad3034a0c1459482ef0ea900260a8801f06ba2b4c0d28011041a2c8410a8b3503de02940308007165a109400484ed1652015401882a9055e2cac08b82e90ea9004603080111665007e5918b33003a01c400f801d00060f8c1f38b351656082c1e7401f86ba2b4c00f8061163e067430d801f00c6018422583fc803f00741ae8ad30006007c0ce8128803f00741ae8ad3000601bc58f8a7301562c8400f885b18de13d4036835d03462b4a037c01d00dd01c60378b1e80bb0ba402e401b80362f62037c003125d01b62c1806e80b72c5c096814a808f0ea40d9401f95a62c5c2c1814d1646081c58f8209164e06741058b3507c6025403840118006007405540098006018427d855109ea015c00e80ab125e08541098b23166a2c9c0a681a502e20a0c095400780122cac003800b862e01f2003c00b1662004400f8b1f00122cac58b815900b6011c59a83ef000e2c9c104820f16462c840ed885b0a7a16442cd8115165a0c14594405b803e2c7c0058b3100122cac58b80b3012a053459181b5041608140768b35164214641f7806c808f007c58f8b1702b202cc10b8211164e2c8409682470261007e58d824515a6011c1ee8b1700b2007c1038b23029a05641068b2100fe084c593812d19423274004813f1655011e00f82071646053458b8213164e04b41068b2100fe064200fc00b1662004600f80250329002e0088b1f0016084c099400b964e002459580b3162e011c531851b0b2232340088b1f025e01640ac805b191207ec005405b829a2c8c1038132808f004458f824100120e3c0238b19018e00ac1ab818e8023004459180091656016c59a83ef02662c5c059820504122c8459382470172298a02dc0111646082c099401181d6053458b812f00122cac0ac8199053e016c00882d8808f042c0648c4900130d74569804707ba05fc1208b1702b2007c0128009163e091c5938099012a049c0718b1b16320b544c18b211646053c0cc818118de13d40d6409980122c7c58b817f048e2c9c0ac804707ba02641ae8ad3013a0904092409d8412083c5918b21029a06640f1400986ba2b4c04c817f04822c5c02c802b043a0f940c58b3316462c84109814d034a2c9c09680090b5609f42a88c56813303ac04e8583013102760128003166606940ce81291645026604e8099035b06b4037409d813a2c5c0598426836b2c5c00f802500061344593892f048e2c7a0bfc01702fe2f64569417f82fe2c8c0a68b2f0b0606d45f884f916660bc458841b5962e02cc2c180e882ff2c5c059802d0266081c1048205163e2c9c59081bd07ba188405ccc310c450026012800300122c8c05c8129925e2c7a05ccb17048e053c0048b23025a01fc02c81590166007c012800304be150c65081b5087a02e459a407d96362f5c5984047805a06f2004c0091632031c062802d12de25b40238b1f030606f2023cb17025a0564059814f048e097c2a1857119960a1c10d82590a722fc4310400984f6069c0858009163e011c5968bf90832076c1dc404781662c5c096804700fa056403f8009163e091c0a78c8907d20bd4273400980fe056458b812d00b2069c085817f04962fc42d582a5005604a459a81cb07ba0fcc00441cb962e04b40c8c159016600ac6448241031d04a610a83f5025105fe015817f0aea08d44e3417f966a0c6c18a8b31165a15b423b8bfc808f2c5c09681a700fe01640ac802d0a42))))) (q (q (q (ReplayFast.packedGroup 6 0xd1c2aa8123045e00f2062c395017b276c2ef409786ca1934264853706d20d9435f80d5014e0c9c0bc805300fe00dc23e84bd012e0a642bd857d0aaa17642f6823b047e11540a083c9078620a4170887e812f09ec19384c902f214dc26384bd018a183a03fc0370992131c25e8a6f00fe025c3f187db0fc202f43ef83270a6e05e406483650fb903260648299137a15fc3e482fd018f031c63040c98c6218bc13d80c51835031e1c78c2c817b0d6c2878548812f128c01b80971022031c40580bd0b2a249c2f140bd899200dc04b80c7017a2044405810f14de167c1a182f30192175c1a3812101160c3a064c4a3124e145205ec81110160c7c0878a6f09460ae419d85950b3e0dec1c780d3019202f44938b4681a713fc064c32f17b9031e04b8811021e18dc3f9858100fe29bc26484c7097a0c9c29b80d502f2035c06380c90ac215ec2eb80d3054e1f4c1188a950e29034e31b85810a1a251440c8a1b103503262b385a118b209d43e984590b9614ba063c6370b0209ec13e80c50fa5025e2518037012e1fc406380c9071e0c22064cc610fa209f44de83650ff9031e04b87f10442084a04bca6f006e025a062c0d7064e128463282a7055211dc12c81f2812f252417f82e30b6a15fc0dc839107360d943f6407f806e01fc35686b30d6a1abc087809714fd01fe0a7803700fe1fcc4088949012f0b8c2bf81b880ff29bc01b805b024a1fc202dc36912920bfc2da839e806f04e40cb81850192128c493807f006e051c02d8b5a806f04e403f84a3032e061449380c9012e04ec01b89e280ff02f4063802d018900de08780ef16b62d4408080b501d22b8c289803707aa034c18f821300fe1fca19ec33d1006105c38b422190220d6c404413b84261fc209cc197030a032404b87d30f9e1f441ad831f021e01fa062c4a1018a314409d853f027208840de4357958200c41db8604842f11f42088392830b032c2648537030a128c550821684f309e41b18528842f03240c28caf06ae034445c88b7042e0d7408783910b5e0df21aec453021e08b423e82f306e20d7445f84fd04f210842b9435d83ba259210bc18501a2032445b810f117232bc1ae85d7042d0d8e17981a7084212bc45f42178946085a1aec5a10b850d5e0688197030a032445d835583b61cfa143c15f09dd07e6246840d079107c613f8312830b061410980c8830b132406585370192061446c835f11ee043c0f886450ad217643ad8417198507c613f80c8830b1324065853701920d6c1b2831911ad032606584c90a6e03220a7c7e30fc21ab41c8818481930324658814f0fc61f843ef831f03e20ae419b85970b5a15220f8c14f0fc61f840648cb1094607c410586030e1a1f9c246840d0722280a0f8c14f0fbe1f8418f87e301921f740f8841106a9053e068872f0192220c44288791782044e2ef82fd0a91032606584c90a6e2f4204bc097022603241ad80d10fc50326264809713f60322089c4c9012e032c29b888511060e4426480970192090414340c981961f6c068853710d5025e0898241019613240a78537012e22e445b8b970191053e089814f01a21fc408781f881930e4406441f9891e12a460f85d6829f044c264814e832f1324541414f8196123c25485df05fa14dc45c8549116d044e13e89bd04fa08c424780cb094611f426481c10a6e19041ab85550ace0a4c5de8c590a120a64127857d0af203cc22d836d0a26093465281f9029e044c20f826506660d740cb8a3d124d0d76087875886af09f42b143458e92316218ac31519350cf62068bc48633043c64d4315821e0c5218bc28f18650c5647e80d1102d0c4e14c8cf919850c2613f811d053215ec2bc8347178630a44a4881680b7043c02d42f588221cb2170c50d054d0b5e16b82d085b322ac457810f143610cc28288b11166069c60542d78826105c45742d18e7a1d12157c1bd0fd10a9e6328c230c09084608780d104210a96413829f8ca61f6a064c10f070a0322141c0a515820a0a148c7eb01a22232143c4690f9203444154283894231c401f40ad815a173202dc05b0dca034435942718d06178a067c6eb019e0334407425f8fb633243e5424b980a092a12cc15b07d5095613f8c0317dd092e0328ce50ff1092639f81651175091e122827f196d06fe1168165037d09161c58a4c844b23fc2198900844722f421d88be8443131c25e818304c108760d4875c842f145403242158e6a10cc39c421382e21452108cc07023d083613f834c84171f94443889903522282102cc5904e6116c618885a83f70a144f040c5818a02f20f9c0d501ae00c20a5c491029507c61c38a5e83df0e0c28b41e3891212020edc41318cd051609b814480c7127403141d7871a2b3a01ac0ad0069072e24e83fe839303cc54f41c58eca136a0dfc4330bc906d61c18aa4835b08cc1d941a9871628da0d1c4110edd067623e8483102d06560288c2080d711ac03541918ec2104c4834181903a06041c88814824b06e467c81248303207424c882503020d944024181830220720c2c36903031a3c28a417f88fa26620b8ccf903710576163860282b3034419e411f81a20e2c08f414d893a0d4a00dc05f040e2f6400d8225002a12744c184f1185e0d420a5c3a508760fc209fc22d047904ce24d8ab482633064126412d891e04ae23e865e8253) (q (ReplayFast.packedGroup 6 0x29c2854079814e01e2168c0a7099d0a9e05384d08157029c0554031814e00c214ac0a706550a46066871884f30f1c1e089d884b310dc21987a8825304a41de894284a3104c2028752846f0b34306814883cf0b0453c413b830e2b6a086c22b0275037606e810d1246105447a410d881e102447940dd8eae1dcc203877480bf12245b0833f032901161d6815103f9006e00d8027808a2f6200dc0dd07ee0fd461d802103ce006c02f8027002a020c052810c80bf03740f38bd700be08dc125c1890b1630ca11bc0dd008630ec0f383f500360fcc1f2856d089e130418741e781ba041208fc70114d50436556805f00e614ec08680870112007421481e7001218ac31486250c4e0aec08f410d806202ac197810c81bb037405b826681bb08dc5ec801918fa005c00a810100be06241a580dd015508f61b2875a846f08f411b8d0307ca09440c1423787e60fd40fa8bf9047a2f6400c8c7d002e00140c18251046d08f602183f307ea30ec262823d03ea2a6211ec04303d2131c010803903d908be3fb82ce844312841a987e908e211e40ec4217865605220eccabd15e907160f981aa8187030c4ae4197876e06dc0fa416997d22c1209fc3b5076e07ca090c48909bd047e5db8b9b084a2ed204bc35f06b61e9a045c16b0e7500f6236847707f500de4ff84750a69004e01b8499002604fc01e889f0992022c0cb80cb012d022e488810f0242310a01ec0370932004c09f816901a200f408e8896807b05a408f810f027e034401b8499007a156c17b85e306b2220201ec13f0026047c087803709321cec0b480d1066229c401e85ed047608fc41b822902be059410581c50b3a0d0417f82990536048c13d82190116079c2de83ea838b0c7c19d82b90375047e09f8169006e126408f852b0a4e30142cf81b51886225a0c2c491072213620b4c169038a132429b80cb093200dc009813f007a04e40c241c5899200f424c8013006e04fc11681c512321da409c885d092a05f413e8130838b04fc18c801282d3004c01b8499027e23f418c888c826304c414c4111819a3102009c0370986004c1b988ce8027004c261803706e62322009c0370222085c4608013058e00dc0888217118213242744013822200dc10b88c1064e13240bc80370222234401e88d3044222d4203843311aa21dc087813f0572004c261844f03b20c1408c401391a60e8421c801302ca13542db83ca8027234c1d0822d0cde19c4241843909220e440e284d50bf217ec2db85670ba2053c1b783cb19920c9419183f102d2004a110c0370222085c460803d006e234c1d08327027e21dc1168caf090613241378a3114d1085e2618373066200dc43b810f16f62aa412585a283c31fc408787da827f126409f41a188fe0e4a09fc03714de1fe43f58817021e04fc40b881f04fe053c2d6839c827f00dc40b8391103d00f601b8111007a207c40b8391006e044401e87eb102e043c3fc881f027e158c0a7c5670b4209d422c8bca827f1fac13f87f8807b00dc0888a71090600f443b88c9119e043c0a7806511820c7c5bd8aa90b460be46028599027e0cec0af87f7052a0f1c468414f806e044401e88771192043c4678a710342053c46a844118da13ac0d382f30a0a303c4c041a190ee120c28382950bce069c17c84d5130210e42128c6d11a9053e219815d11a100f601b8111029e068401e818593ae20da01ec111006e068444b889f0cc619840c2814f14e212f401e86cd03c2156c17e854906ce22020f0c89707220c9c241823b0452078c2e483af1142229c21985568343053c08e4197988224420c2c14f006e0444538811d113e225c44681850b5a25f444b4185863e120c2aa8597052608fc19d82b9078e180c450414f806e04440cb83150521025e29b890280ff0bcc5d1405b84fa0d1201ec4c9098e12f419381ad01a500de04b805b00fe00f401b814f06ca06142f74139864e04e20c2c22d0816105c3a38741021e130c16887f702be078411e844f0aa610e426a414f812e016c01e807f006e279420b87428277123c48b413982f22f6c6324097806e01fc08e803c80b701fc01b803d023a01fc01e822d006e32bc02d8a9d19ca0c0c2f0855319660b6202dccaf012e01fc01e822d006e132425e8ce50aa632cc09c8327014e1994455810f00b609d4367853701aa035c2868179054e0a1441c4139944e33942a98cb30b3e08b454e88b7021e09e204bc097115904862a98cb31825025e03f8037007a33942a98cb31826043c471403d80fe00dc23e8cb1007a025c13780c9180a08fc0af887d0816104444d87f71131025e01e887d012e105c3994097807a048444c8433113a025c193803d0b02195c03f8037099212f40bc82b905920b0409c8b59054e0ebc1574139922e114403387328243007c04b40c988fa20ca04bc03700fe00f4658888517a2277a01ec097006e01fc65880c917a200f2064c097196201fc01b8a2710d5025e03f8037012e0324090868b104d0486658809701920484439848d017a12a2090c4bd099232c404b86490c960c9c29b817900a60ae415383a7075e21c443a821710d1034e193853718ca07cc154817881930d944344097996201fc01b8097007b00f414d89f10af6115435b403d818a00f4064823e807b26bc1e181a1007a12a422a823b0193276c2ad403d8bae) (ReplayFast.packedGroup 6 0xc2400dc3ab0035062619481d682d3120c549414d88fe09ba04bcbb91776025c1b287ac82770e24480410b8e2a0d6c38940ef8fa60d6c3e74061920e06a448e404583c2097a005c0450016007c04a404580c2002c022406180160cf400583610016000420b840b06be228c3934045867a0d841b38a3717ce0112005c06102ba0004005805f894603ba005c10b094600041338061082e0a2c61387f70c060e9c00e849d0556017c0058147043e2daa085c411082e04ec16b876b05020d944de4061821600043fb815f00c205a40c488a9108e1fec3a6814d0456068c2394169800205a428a84170bae15540a6406182161fdc0af806106be0d6c00084a310aa2a84493874f045611cc51e81a3833606462a9855f17fd018608587f702be180c15c80010322105c1b3848b0a2a01842eb84590aaa08e43f689fb0f990646000838b0916145403085d708b2155411c870f13f61c2a0c4c417047905a638987310e4505364238a3d0ff5042e12d810b05ae27ec09dc0010e4a105c425410b8002104420987110e421d343aa822b086617c2081c33107f503961c583891015030e197805881630f4c0ec409f890e12cc1d48bc680af16f402b40618a3e0cda02cc4a1186d011647588dd146e200a011c30f0c09006e1618c008017008408340018036007c00d8001000e300416182cb003a0c3c00d84a1090e2fac5c2838f037a0d34110827b008a0982003c3ab055d0006251801b0c061fdc02a801d058e0b0c187800b01fa001c67d8000800f0e9c24f8487003a2f1c0038aec8017007424386030fee0e9c02a82c3061e018416383051876008c2e481d9018604ec00581028047027c02c802280c3127c299806104c1006e00d8094815716f42d281e4814f1e043d781a90f7902560d1825103460d5c3a84081891211ec25d81de80f7008c04f4063970e00c201ec38d0076077c0bc82c103e500ee1c68329052a07cc16481ae8037006c01d8439039621141c78c608077006c251833b18c1006e00d838f039600ec21c88448077006c1c781cb05ae128c2458515069a08342eb8555007608a41278247041601ec281403b8396006c1c7834d04f6127c031803b0079018e23a834b07f100ee031814d07e600ec04a403d8036072c24f803c8037072c00d80810872110411482d70916145449f85d704fe0cac2aa824f0472029c085873308262262053c2150786029a040c01b088210e40e5808107ea14fc18e85150baa2f0c2eb859708fa190414980ab066e285c1e0824d18c6204a055c191044a10cc63188f8814f105c43f4081803610e40e5849f050a098203dc3c304710166303800e8077007425f844f013624ba019ca530301006e627816900c60074019834f003600ec12980a7021100ee019806302d20d3c00d81cb05ae128c245803b042627c410581a505e900ce0b481870312072c16b84a3003a09b45d88a8d15162eb418d8515174a2f7c2f0834117d22d5c0ec812f0066292c0408059060e01ec5a2408180662eac040805996ae016400e844d173e01dc05581f7160e04d40d280b101ca312a142c27b127d00f601e82848397128c00e825b064e0cb419d844506c6072c1ae839910c604dc119830f038a07cc024810286bb0c9c1b1826d06b90d8e1fa814c86bb309412b433b803a018c1ae8c65067606240c3801b03e60bdc081433b864e127c19d813d15850d760318327003a09b41ae814d07e60e3424481df170e108c007832486bb00f44a9432d84b60c9c24f835084b7128c19688db0826096a19dc03d07d50cb620b841106be1d72195c0f7082221e2142c38f0cd1093e3ee84110fc909363ff8411103108c6259833a840b0e243ff41fb865a0caa0a7c285187e0e44087814f0bf104c60778851116a23bc234839111cd04a61c8822b091e11f461f8371051217e41e1871e824b0c7c09440ef86c603bc1bb848f06ba0df411881250cca22bc456838906d20c9c12686cf086610dc459879b0f7229e416080cb03e61fb40cb843903f5049602d8231091e0a64189824f070e04c42bd840508260494102437d90d221f4234839110f50d7628a837d0bae17842b3834118b2043c0dc88aa80b70d7402d437786c611f44258643105220e4245884902820494219843719461aec427878508721ee4280819703e503be1b1837707022f4407e8aa111b603bc1c1424d88fa05fc202824d11610e1e118848f05320c4c2348ca3049e016c098857b080a104c18d83db021e159c1cb8c5b0b52324c42d43838462123c14c8313049e04c42bd8405082608162b3820487032e0c1bbc3770a2a175c2b3837d199227ec08788aa86fb27ec43443779052084c41c437187221c1a1b7c3e516090db60688916849b124c14984f30ac217e41c7824d09ae05ec21c816886cf0e2c1c288d686c7183c41c860f050a21a21aec10f11c90d5e20688f0868b0ae406581ae84970e2442440a7814e092a02fc0a700bd085e05382168443029c11041d9814e07620e2c0a7038904fe053813e81a7029c069433b814e0d5a0cac0a7032907ce05381f28507029c141400b814e002a030c0a700c10276053809c8663029c4a2432b814e2b42037c0a700dd0ab605382ac807f029c01f4325814e2c0a191c0a70a190c560538be4861f029c5604309814e14b217bc0a709e10b86053898285b3))) (q (ReplayFast.packedGroup 6 0x2be2196c2ef17290cae4dc89b709950bfe0b08bf481e303c42f042d780020a2214bc15f014103c61a08cac815b03c4056407b88de26ec0fe8c0117b20c14002807b19ee003a123cc430aa6167c6598343048e1412112c34105fe0a6c11281228387229441181c30406155414b41c391a609fc0e184ad0ace0a5e2bd832c8387057c14b81a703861f1419584c9145a0a5e469827f052e15ec2aa8ce506560e3416b432d8372234a195c8d310460474065853705ad0ca600c8b0e858b0b143c1416b8e120ca40b58a750f050ca63b9816b0f850c962cb85550f1a0a361c5828c816702cc4bf432380022bfa00ac01517f505b60b7816d006104163a5827f0e750156082860b0fea05843d0404f80aa013c5124317802613840f642958bae17542d08bc304d107de00b81f683570a540d5407980f207b2189c04714490c26536803102de068a180c549182e178a157c4a1055d0bd606880c9181a178a0eccc0103fa01540ec42c385860b2c18742d781a2242a167c0d10ec50b1606887b283d3127c60581e90c31029605280a307320c5a0d6c327035a034a15ac10f102d0abe11a825c835f0ed41574109870a1a8a082c3bb035d009e0848027020909e661d810684cb04dc561425b871a04e20dac0a9088d04a623c81d8824b07ac04a40ef860200c206fc195005f00bc4e040c9821e06d202fc10f1301011602284110776017a022c04501de122c66185d50bbe2f0c17e80df019220b41c4831309a60e72064ccc30bae122c1c6847f195e0324092810d0b7e08ac06583bf05ae1742092c29f104d037e66185e10682037c14c886f107e230c08783de808b122c1e485e10682175c2b380450372306c18940ef84ca03bc0098641198605fc2f08341024a04a414c81a9042504a666185e10682175c2aa848b08fe2d6412d89170472057c1df82b50ba20ccc44241259986175c2aa82c5024a06a4329883e824b084c45c8129107503be24583c90bae159c02285e1068204942fa80ee824b122c1e485d70ace01142ea8bc3105a177c17e82cf04f211fc408880b0fa604943f142798626134c616425b998617841a085d70b2e15545ac823904f2057c15a825a859b004c09042c5916e194c41e4265858a122c1e485d705ea0f242f0834106120b340bf85df05fa175423f8323021a16fc11580cb077e0992191c78b0f0a1e2418dc3650a910c2618d877685eb2bfc5378a60858b122c1e485e10682177c17e85d70aaa0bd4162831b0ca60c2218dc5f50ef10c262fa879c85eb10dc57f82ce84cb099416bc31d094d0b3e072817e81930e34064426998c609a42fb42cd870a0e243da42c58f161e1c3c4835b0a91093e15d824e857f00040f842b593d231744cf42a5829e231214fca8313c903260a6834501910a36068823f078e262a142c00102fd083e2ef836513b5053623e814d08a20a32037c0a9041e01ba0e9c1d30245030e01680c283cf0ca40f341d1896a074213ec35f04a50836106812a83d70ebc0f5426988721a320e2c3270389008e16682c5004506ce63281bd000e0b140d94059864e14dc02e805884bf1d340d4874e84b7223c4a1888484a703442ed8339094902b664c80ac84a3324439f424f86be250a050c96500150026043801d010600240508608849b055415a4247834e0bcc257424589c6002a11ec3891241089610c8a1c83eb11fc217409d813a0d42037c06f03e90836228820c81bf180406f42218372328c2bd84390ace210c4bf421f921a10ec485421791b623a448f4213972e09fc140882a841b11fc50841fb939a07ec01841f7805a0b3a0f5c44106de302a07acb9101ea2d52096c053059d008e191802281270afc1e4404d92561514163838d18222a6402682171952024a062c54d06620c92006c00d025a21840628365109d03161c4800b0189075e1c4817e82771514495853501aa035c191412d825a00341c4838510ad04b6096800d09462154109412d803e0034005812d0276217c0d082b9106904ee1b2817f0866212a096c00d00160e542eb85550aca10cc3ea87b90196282201dc00b02fd00360068181091e002c1e485d70aaa28f40af822b122e032c0eb803b1256194c09d403b801a00ec0eb8181091e002c1e4822b122e032c2eb8555147a057c0f5812d03ee073c00589c283ef1efc0d4892b0f6107ae46681a9125622fa0a6c3c90bb20532092c597024900ee247800d001607ac1e485e106820604115891703ee075c01d80d1053209f444541eb83ee00340c081d7007608ac247800b03d5075e00681810456123c00583c9122e175c2aa820d01a2075a106c48f0016060411589170417032c3dc41eb86da22fa0f0c04303d9077e043808303d500360f081df0016123c00f8245079204ac2eb85d50aaa159c5e1800d09ae17ac1528b96801b10740068c5b053d00363f7800d0445077e0ef800b048a123c1e4812b0bae10cc2aa820c83bf002c1c6832703be032c10542138946099c0e5403b8a8a32a401d89fe841b1fd432988ba8417123c1e485d70aaa11f410585ed08660a4c1c287f083c3123c00581e0825b002c096420b8bda1fd20fbc4a304d2051c0058b6e83c30f242f083410be9075e483876102ca28f207cc0cd047e067c07c41cb80162eba0d7c6fb0c16058c3bc40dd886a327a003c3a7000d025604a80dc8347) (q (ReplayFast.packedGroup 6 0x75a112c09300162a3c2a041e78916106400589d2820f079c37082470dc61b3c08481070d760a04284840d03d61b7a083c093048e1b8c00081e70dc2089402d83a9045614d432080fd020d08ae12386e30002057c11542478d9e079c370822500b625940af8256844b1b3c11282470dc6095e26e86bf0126079c370827f00d2080c4f582190aa6069c5e18c0b0dbe1f5c2c7424784a6091c112c2250125094e2098108848f024c115cb370d7d01c6241807102ae0a7410c815f06422fdc0f241e78932079a112c16502110886219803a83cf1b8c36784190016330c0b886be8213042424c86ab04421a9c02280010126089426081e7053e1a720f3c49903cd089634e84990d56088435380450002024c1168225029a2a7415c80cb0a760f12112c2210d4e024c022800115fe1a6421986a909661a940d482cd0d41088624c801f03cd08560af80cb125507fe065854083cf1aac35086a50352024a0d7c3af035d029613180a483ab124c11041c989d203f20ccc2250b3906461c481cd039e29620c3c499018f1c443ab8199003e0e343a7861300b6011406383690d3e1284193852f04b6034c1c78233030e098413d82d6818f064466185df05fa016c02280c70e9d066612f8756832300040058721008a07ac02d824501420b1c0af8beb0e6105f60af822482ef05c44544149835221e2098c05b093220e4390885104ce122c006896503d621344b4840d0012270c0cc80211611016e43f8801026222bc13f82910dba04cc425805b115d04c647981310002279406587b912b10516320827d00dd04ae095881b028a02dc40f800102910516095881b03d605dc40f800b028a1fca0bbca4702570524095840d0e2905263f98499103e051666181418bc20d040dc806681f703ec095c499103d03ee0a2881b091a1dfc07d8819080a10dc537812a81f7050427180fa828b051440c8045028a047c38a80010efe206421b848b1986161c2eb81810692302c0d381d50fe505160a0860281f71dfc53780fb0301050615c848b09460b1c493851f182904be2518037124d048600d830881f3000466140678932227c07c8bd110fa019c44d840b0c820484037406781f2126444f8bd1025e01bc0338603057202e43f1412f82be04bc07c864100de019c5e880a10243094c3f140f9803e019e32b889900ce227c02280f90d8a04845e8803d071a08cc09c8c61030e258463941219132019c44f887d08220e542eb8141113204843f141418fc6032c06887b900dd0486090840081f321f444c87e300ce227c1b5841110de0e542eb85e10682177c28e8555053603e43994067816e21f444c87e30e66226c0a0838d158a101c1d08a8300cd050620383a100de0aec0688066825f126444f412182ca1cca05fc91502ca1da2049c499017e1ae42458093095102fe35880bf06ca1ad2049c5e10682024c357411b822e0a72083c6d704a61ac2081cbed03f903ee21a803a81eb043c12340f3890e283a057c0af0e161bdc0b3872480c7079c03140eb8716094a074cc8f1465037e18f8294817f126435c40b582fa002204cc3050c05024e0dc86ac810b11d41e9814880e7123404983f080df01bc26e837300df240c0358853091e29441e485d70ace221447b810f199101ae48188b9000207c4442404182821db201ac1ff174d009e37a8b6a8013010457c802717160cb40798009004e14ec5a68b8b17220cd436b8041020d009e0208af900e62e545ed8b55061a2cf40358009169a02d45ca801d00822be401380f3006a13d463b8cbb01d2116c498812f04822d745c48b9305a20a9c037861109d61d52020cc3b16aa00245a68b9117160cd40138b8f054201045b48b9505d60af42c28c7703922f5c5c9407396aa009c5c78b8d00e60b4c0818b9080df0214168802700dd01ce0048b4d016a009c5c782a3062203cc2c4858d15622fc417d8c97125a116c498824117262d745c4808505a201be16a85f280d70bc45c8402780122d341838b3d023602645b4400980122e441eb80bf171601cc57c82ed004e19d433f835b0cf1009e5c8800907ae032c550802710aa249c11581910bd9009e00483d717222a8403980f501fa032c5218a45004e0abc2508257026a185c0358c5f124e0a3c08e80df01d61974037821481eb00241eb8b91124e02fc5c8800907ae2a840dd8b9100120f5c065815f047e154c2af895d055e290442a40eb8c822a74557822912a6215205fc0bf001213fa05fc0f5171a03cc05f8b5516ba116c5f88b9101d613e407982e7006a0c3459e40f580a600245218a45085a13fc0608bdb074e2732075c07315f102666678b5c80e701cc5b44009948629140048b9103ce02645c6883500a60cfc18282c717b62fcc0908ba3016e004c0bb8bd915f22e5430a80f481332da45c880f3106a0c341828b3d171e01cc0758af8801320d40f38b910132035406b838d061a0c141638b8f001203ec5b4410385ca2e52004cb3d01e6290c5228af900122e34075c2e705460c4438280348013130c5ed8bf309c2112407580090205026604c8b6881eb0bc4005875681330e3407980f5060a2e445c78145172610ac5ae83750dda1b641b280990de103d62118af9098603cc5218a45171613845ca861105de1a7a079c0f516d203cc0398b4c81e72e440798b5481bf171c06f40f581ea) (ReplayFast.packedGroup 6 0x16e01c822680b305ac4d2404780a610b2016c49900be081401680470016016402d805f0c820224034800f049501a6023805900b6017c320802d010e03e42eb8555015202d402680cb00d208fa054c20500bd02262df82150219017e016804700be016402d847d010e03e42eb85550526022421a87a70ef606a400f87a48113016c47681810f5206a40c388df02c225dc0264087805a011c006405f80b2016c0238009003e00b407c85e1068202a401680f90bae155402f8c4302ed0166023802d08fa011407c85d70bb20164137825908660604192800f11bd016605b802c808f011c02d802d008a011c016805900b600b407c85e10682021c01680f90bc20d0404481b90fba003c02f4089805a1fb40448868816f08145ba80c6816b0e243d3408983b6031a02cc0f90bae000402d847d086e049c62387fc808f00b402c8089008e00b407c85d70aaa061c54b8459179e0ea4033829510f5017e0a48066808f070407c85d70b42165c1d4805f008e14d409782b90ff6250c3fe405f8256054c3ee82f300be1ff2044c02d00b203e42f08341011202a63f681b90fb90226016805900020ea405487a703521e9429a815f011102a6016805901f2175c2aa83a91956121c2598a6d03fa057c11c822903b101661d48c2b077604c40548059005a1fb4550873081530eec098802d075202a40c985fb13da10e42988305180102a6016892713f502961d48c2a80d30584063402d9102029403487ab100e22044738211005a012c4704069916a01a440340a591ce21440a788ee80d3061c0b0821b00d22202030c0610301028e037809d9886019a04cc1450255024e1af809280e30394149406386be03aa013c11f01bd005613f801300e1002653680270516099c0c78009001a070c00a80130dea2e9c04e83e317522b3416c81e5173a057c0cd8098804f099c0068005090e180c3fb849d05161bd41558ba7177e00740b6832f06a100165368487004e0e6405180a9027a0adc002849900c6003437a8267031600245d3809d074e040c0fd409d836a070c1f18ba880c7121c0ec83eb074e0632013c02701460e62013c4771802126401382c304cd009e0138477180204840608278804f1264136814700c60034013406384da003c03180fd03950266394871b15961d2a01dc499118202643ce803b117a21ac39f81f90bae15545e787ee813301bc04c8391116d026624c88c1007622f439f840d03f226d414485d70872088c2aa819710d6084c04e815f014a026445d40a5808e14c404f82cb0629027610187ee813305943f7403b816e21ac01d88bf17461fbc4608355013222ea01dc7ef0c82106443580a51182002c01d8b370866057c04e40a58fde190410084dd0cce21ac052879d016a055c21988bb0242180c3fb80bb01c502d63f7815f0fee0922052c43502ae057c0b3809d8fee22ea049c36500dd02263bd8b370f21021e3cd81b90f21020e09584ab00cd020648781a911f501d6167871a80e71b5403986f10632024a031c26d01b6089202ec15f027501660af8964809f0114000843715fe013c0b18a6f029a0ae40008a6f106a042c2b2404f808a000457f843714de0832018c1d7025500be135814716dd00ae15a87ea804f0a2c01340158c3e02d4323400f8096122419384a1004600c4003800f002a00ac017809519f601d2017c02f049900561c6801509121284007832702aa001c5338174802b319425d832705b605e4025804f003a005403a404f97c62584193846f009600c4250809d0101012e007800700623194630804f05b6012c63282db09420c9c24481550b8e25c415681c4809f31942448139037a12ec159400f864e20d425382c90026077c01884a1064e0d4c29782a9037a003c025c96117c5003e1938489001e0312020c0530095001e018807b000e1812015c03109420c9c244804100560384052826304ba12e40ad80d28057010429b8327170e00ac025c00f01b1010625080e6805712840154031906a010411982350096020c16080308097008c119823500260c9c1c680630a8a171c51240418466008c009804e8047010423b804b046608d40118051038e021c018803d00b9014604480ee8097008c259848900a2012c1c6831680470c9c0368041046608d4009802303be06240184023808211dc3198041046608d42598059004605d202cc041046606aa020c4b3035e1812016c8e7020e201c08888808057039c274402580821d2a007c025005a00ac09684a1091231241c68059002e2fec00780b704d9003e1978235055e003c0c1402b804a0b1c06d4025805a009401581f303ee030c05dc017004a00ac058807b0175030e0168017045e030a058c487058602c206fc0df025508960a380cf1691027619480530139079e25a8a8883af339403340df8406019a039c4990d9a037c365807300cd037e36680df020e105c08440df83ce1b1c1d481d70d821b34661806701be1b0a0ebc1e70d8e1b34163838d048a072403383950bbe0bf40eb41e78d9a094c66185df05fa041c033836503af15243614193891e30142ec8a3d052e0f22039c1d7086610640058cc30bc20d0403986c703721b42039c4190016079c2aa8093091604241158225009a057435e86c90196270c1d2843b00e6064c11f422b8832002c251826d01fa2eba0ebc4190016)))) (q (q (ReplayFast.packedGroup 6 0xd042ee82dd001606a401d864f0532048413d8017046a016c1f585c900d5014e006805301f1013600680f9005a013403180538bae1554621805280c7002c0318793086a222a026c00d01f2175c2aa804d02ba032c11f815f036501c6025812a80c300341428033001a03e42eb85550c8201340658389006100ce0488061001605fc1c68093150601c4019800b1986175c2aa811f047d024e003802d0016330c2ef82fd063502461c2800680c3002c030803700e202441c5817e8123002c0488cc280c301c401380a7086a0182048c0270f5e03c401d408598860602038c02700e2002c66185e10682019c0dc88ca80e30034003800b138a012c013800f01ed017601387a1179e1fd2025c35b02261452022c001008d00de02e802700e200dc10e805d006e009c1c480710e6a11f43a280210e4a03e42eb85e10aaa0a4c1a0820319ca0a6c06681cf0d4e012c381403780e2011402380f90bae155401b815f047e032c11c845900ba0e340268085011f0a540034037806e011604780710122017428a85e103520112048c07100ba06a4397408f80ba0d940164071808e03e42f083410e1a06e4387405d80e2011c07c85d70aaa023c095803100ce0334101805d0211023e02380f90bae1554044c0a3025501c6013804701f217843a281170e6901ae0bd888b02962222029c1710075011608b803a804f00b40228071004e03e42eb800102be1554101806703ce014a013c027008a003c01680930946011407c85d70b2e0004003824f00d62e0402280f90bae165c0168007049e01c40b2825100f101c6038804501f2009c00380230256177c17e84a3124e1522038c045030210cc01380f90bae11f4007807080f300044e28006804f011407c80270712177c17e802d06ca0e7a013c3bb008a009c07c404f809e022402a84a100f211e41328c4e80f32f8462a800118e6050c09b834f07ea00b40498bb2809f013c5f0818d17c2315402a8091126a0bdc297404f97c20154119804f02a231541f5404f80aa08cc5f08091009e004c044864101f217841a085df05fa175c2aa807907d602ac10c829b000e00ec04a8391011d025604e812a80f304d417080788123013c0098558809f0224320805501f2175c1a384a3009e001c04880a7072204ac03580d103a502461c8864101f2175c2cb85550002128c04a404f8112190402a80f90bbe0bf42eb85970aaa00042518091009e0256095806b051a05fa027c04f0c82023c3be86fd03b61e4a048c64101f217841a085df05fa175c2aa84a3014e0244047875d195a00ea048c12b00d6047c4c6408f86b60e6a044c0550942318419382648107020c16f812a810f021c4684081810205a452c40879142208408e80d104162422040c4b503a2048c29582e3180a15fc11f8191053501de0af81988033006416580910625000e00181ac80d3000c0ca405f800611ea013c5d70aaa009a02dc00308ea04a2023c00d008e015202cc1eb001901560228049809200844204049805a0084418817101da217a023c4e312ca12cc18583050a620774224876680730aec01640078932067400387f1118623240d4803b008e01244628055009e00e2024c7f1035200ec1d48535005a057c1b2811510d9011e3f881a90076003446380f90bae037401cc00f0f3d001e00389110072011c0064039800e24440958039014a0154023c14101f100e60378c5306be00b2003c059112e016402d800700aa22440d4804f1106003c3ca4007800e122c1d4805b007214d4016815f06ca07fc4e740398c8200b41b280bd01d9001e02d80590072003407c85d7033a22540d480dd1106001c3ca40398712003407c85d700b6067414980490072011a024c00d00be10cc024405f801a06a400788f880b71f8402cc05b102e017c02c81f103aa00043e8405f801607c202dc28709de016c05f87f70386045c13f811d092217fc26b84d901a210ec1c7891b11fa31840ea885c80b7016405081f080b30afc02ac021008a2162029c045041e03e2024c00f0101011e3dd83231225010e655809f07520c9c1c68237046100e625a82210f6d00860108241008a21c415288ca804309040068c8b0946025412081ea8007014c0238039098e00840f08002804300840234003808e010c023805500b203fc02f8049000603a402f8487090a05aa001c039134a26a40e68002809300b4023848708ba121424484630f861ecc16282bb13620124216835280b3017c02a80470072121c2638485091233ec12181ed019e016c02c405f80aa011c02f8101090a09b202fc08f00aa011c26284c7097e00b402f80ff13660d7c19584870912002c208840b0882241202fc077008d016e023848901fe036a02aca91005a015454382e5151501560168055150a0bac5454055808e121c2448c8680a700e425f844e808f117402d8463005a011c1a982f100a5011e016804712aa01544b1404780b6121c22e848908c6323c1a98047126d016e4ad8039090e1224034808714ee2a9c31a82a9131e04b452e89d11366017c02d8a32810f0ac40164069956600b41748ac880bf06940cf8a3880b70734056405585d60bbc4ad4053898a131c25f802d00aa32140298c8f0655015617882ed155500e602d803901361214133848702e628a402a80af15ba0a04540405b88ca016c104820707d5) (q (ReplayFast.packedGroup 5 0x6202ac47100b5002624c8008809b01b4048807100560134500811a809b0244015801f00e2268c08d806c804f32b4013402b800e00ac0368071009a045c2d3404d80da01340248433010e007c09580c900c50136036807104fe01340d38c0b014a124402a843915a9015608c82f3130204aa026c06d04fe09dc19085ff00aa013426c83910255013625a8453099a013202ac27f096a1b4c2c78453014a01fc1bf404d86f6169c17c83210bfa0952001c0030271010e0d08048803b00740218049010e024c0df805480930134024805f001e0172026c04d009201841c6818100b2027c541808080bf018404a84688093012402f8061037215ec2aa8084800300044c940838002020a043c001010d022e000808a80eb000403a4073800201ca012c001004900ae000802a814f000416240a58002070a051c00102d502860008104813f000411e409d8002087a04dc0010de901960008064813300045e640958002246a049c0010c79023e0008690811300043404079800221da038c0010ff101b600087ea80d700043ec40638002203a030c00111a9017e000890c80bb000443340598002248202ac0010c3d014e00087b280a300043e0404f80021e8a026c0010f8d012e000862c80930004453404780021e62022c0011119010e0008662806f00043c7403380021e0a013c0010e35008e000874a80430004394401780021d8a005c27b007d00060058021004e012400580170046128c01680010066009c04c821700f203ac07b4033802e002c0238033004e008c4068071000d00ce0058021802e011c4b284e314da0ea44dd8cab096602c200bc027002e00cc01b80210fa900de0198017004e1e0401b80f90bae17842aa83410fca2a8c02e4033808a005c66185d5178603ec005800718c610e40594017802e00dc013803300860004206802110c9010e01b804302c200cc0b9804f16cd010e0218033004e029a021c033002e096c02a4033806e00cc0b0800b0752011c07c85d70aaa08e406f8459011d00ce022800b0752011c0198535187a010a019ccc30bbe0bf42518641012e314c1cf806e802f016400b80f90bae15542b380330016302c0d38007009608d41198ba300a208a423c85df05fa17545e18027009a08ec3fa87e507221cda026c0270946032c03682170a91012e09589f900cd00ce00583af000e12cc0f1849f00be0c7407c85d51786175c2d0855504d2022200bc00b001b180c1828ba2801700cc005812b003e00343ef804b000d0036019800d01f217841a0800b0256007c2eb85a1037200ec0648006801700cc00f805300ce00cc030804d00f629b400680f90bc2) (ReplayFast.packedGroup 4 0x14c028809705e9004607a806f002e043c00789bf0aa6069c00884d4803f017c17f8074803b011c02780a70239003e101805f047d002e00080308007126400f8087001600b400181250049002e24c800b000600ba005c499001e0244009800b02be007c0438003064e1ee441a82c101aa284c02484b30ab200f4034826702a212745ed809b051600d4052400f803e05cc005c32700160ae453c400b801e1ee40658499003e021c001800b086e008401b400f8932007400f80870122004c0ef87b9106a00f415c800e804310dc01589d7009d007624c800304d6051c5b28499003e000c039805b009a008453d8022801f010c0ef81b7027e01f2005c4990122007c04380a307a1000e00f838d0a6e000c27481330081000e04880870a6e003c193805d09d2318463280d705720e3c15480030506002c61281b1009600fa001c1390a6e003c0b980ff0146023400184b70039017629b8041039202440078087064e017453081b10b5a24ec095405d819600cc0238c41000d002e5008093001600ac2f38bc300663074279806b08aa1244052805d03d2012202fc0d10089005e031805302c2005a02ec087074610cc50081f50b62022a02dc08702ca0132012c087009210cc23f80a10049009e64f857b004d00b620a802c80b30d64016401982de))) (q (q (ReplayFast.packedGroup 3 0x11c0028087096a01e4022806700720164015805f017205640098076800b0044536801b0026006403d8005009232ac1d4800d09c6259402b80a5037a02c404d828b04ce00d2002c011002600ac20c8009000a005c2fc8555001e057c0ef87f7034606ec5ed89ca802f00440158419001229b400d8013003201ec010801700ce017c02c8301000d00860448099061e015407980a5013a163a00bc01100561064002800914da004c00c80d1002e0164297808f00a9005e0158271000d0046003802b00220114033805f008e0e4402c81ef0bc610d4179859500922e8c2988bc300520292008c02b002e10d40088048802f) (ReplayFast.packedGroup 2 0x1e0268091002a0016004802b045a00140438433009212d4006800b014a302c5d181a705e6001c0418273072215ac19082f90bfe28141bc400d801200ac1168005010e12d404c827f00722a8403285d280170024005810f000d002e004802b045a09d42b48321180a17fc0058185000d00260028087086e)) (q (ReplayFast.packedGroup 1 0x268c0028091000e0004004801d003e0202004c027006500060958091000a00042e28066800f268c0268091000a09bc14e8c05000e017c11f801302f9) (ReplayFast.packedGroup 0 0x932000c00080710076268c0028091053a0c0c62180788003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21907 : (runProg 6 (evenMask 217) (s21907,get4 s21907 0) p21907).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h75 h78 h84 h90 h93 h96 h102 h104 h107 h108 h109 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21907 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5357 u90 90) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1148 7),(R Z6300 u16 16),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2664 u116 116),Z4032⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5530 u93 93) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u63 Z1560 63),(R Z6534 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u62 (R u57 Z2971 57) 62),Z4584⟩,⟨⟨Z589,(R Z5770 u112 112),Z589,Z589⟩,⟨(R u102 Z1903 102),Z6822,(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z3375,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨Z940,Z6060,Z940,Z940⟩,⟨(R u62 Z2351 62),(R (R Z7562 u108 108) u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3619,(R Z5202 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5406 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1205 u56 56),Z6352,(R Z1205 u56 56),(R Z1205 u56 56)⟩,Z2729,(R Z4197 u93 93)⟩,⟨⟨(R u7 Z317 7),(R Z5575 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u1 Z1666 1),Z6600,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 (R u107 Z3060 107) 121),(R Z4758 u84 84)⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5848 u112 112),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u57 Z2093 57),Z6889,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3445,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨Z983,(R Z6110 u16 16),Z983,Z983⟩,⟨(R u57 Z2509 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735,(R Z5241 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5437 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1341,Z6408,Z1341,Z1341⟩,(R u120 Z2852 120),(R Z4316 u93 93)⟩,⟨⟨(R u65 Z421 65),(R Z5615 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u102 Z1743 102),Z6664,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u126 Z3202 126),(R Z4816 u93 93)⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u96 96),Z5974,(R (R (R Z805 u72 72) u78 78) u96 96),(R (R (R Z805 u72 72) u78 78) u96 96)⟩,⟨(R Z2183 u108 108),(R Z6980 u116 116),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3519,(R (R (R Z5119 u84 84) u96 96) u109 109)⟩,⟨⟨Z1076,(R Z6180 u75 75),Z1076,Z1076⟩,Z2572,Z3787,(R Z5296 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5490 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1393 u75 75),Z6468,(R Z1393 u75 75),(R Z1393 u75 75)⟩,(R u121 Z2951 121),(R Z4414 u93 93)⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5670 u100 100),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1821,Z6772,Z1821,Z1821⟩,Z3319,(R Z4845 u100 100)⟩,⟨⟨Z875,Z6020,Z875,Z875⟩,⟨Z2257,(R (R Z7358 u28 28) u108 108),Z2257,Z2257⟩,Z3574,(R Z5153 u84 84)⟩,⟨⟨Z1113,Z6244,Z1113,Z1113⟩,Z2619,Z3864,(R (R (R Z5332 u90 90) u93 93) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5374 u90 90) u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1163 71),(R (R Z6312 u16 16) u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2670,(R Z4124 u84 84)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5546 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z6548 u28 28),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4644 u109 109)⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z5777,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R u102 Z1957 102),(R (R Z6846 u28 28) u116 116),(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z3386,(R Z5071 u84 84)⟩,⟨⟨Z961,Z6070,Z961,Z961⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z7588 u28 28),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3644,(R Z5214 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5419 u93 93) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1235,(R Z6362 u28 28),Z1235,Z1235⟩,(R Z2766 u118 118),Z4232⟩,⟨⟨(R u71 Z330 71),(R (R Z5588 u96 96) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1689 65),Z6620,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z3094 u28 28) u64 64),(R Z4764 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5894 u16 16),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u121 Z2117 121),Z6893,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3452,(R Z5100 u84 84)⟩,⟨⟨Z1032,Z6126,Z1032,Z1032⟩,⟨(R u121 Z2538 121),(R Z7740 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3753,(R Z5254 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5447 u100 100) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1359,Z6422,Z1359,Z1359⟩,(R u120 (R u104 Z2912 104) 120),(R (R Z4370 u93 93) u96 96)⟩,⟨⟨(R Z436 u75 75),(R (R Z5630 u96 96) u109 109),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u102 Z1756 102),(R (R Z6694 u108 108) u116 116),(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u126 Z3209 126),(R Z4821 u93 93)⟩,⟨⟨Z811,Z5984,Z811,Z811⟩,⟨(R Z2188 u108 108),(R (R Z7072 u16 16) u28 28),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3528,(R (R Z5123 u84 84) u96 96)⟩,⟨⟨Z1082,(R (R Z6194 u28 28) u75 75),Z1082,Z1082⟩,Z2581,Z3824,(R (R Z5313 u90 90) u93 93)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5509 u93 93) u96 96) u100 100),Z163,Z163⟩,⟨(R (R Z1443 u90 90) u96 96),Z6484,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,(R u121 Z2955 121),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R Z517 u43 43),(R (R Z5687 u100 100) u112 112),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1828,Z6793,Z1828,Z1828⟩,Z3325,Z4864⟩,⟨⟨Z884,Z6028,Z884,Z884⟩,⟨Z2261,(R (R Z7413 u16 16) u28 28),Z2261,Z2261⟩,Z3593,(R (R Z5170 u84 84) u109 109)⟩,⟨⟨(R Z1126 u118 118),(R Z6256 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2626,Z3874,(R (R Z5336 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1171 71),(R Z6324 u16 16),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2680,(R (R Z4140 u84 84) u96 96)⟩,⟨⟨(R u102 Z292 102),(R (R Z5560 u93 93) u109 109),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z6562 u28 28) u116 116),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4668 u112 112)⟩,⟨⟨Z615,(R (R Z5821 u109 109) u112 112),Z615,Z615⟩,⟨(R u7 Z1990 7),Z6866,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3422,(R (R (R Z5076 u84 84) u90 90) u100 100)⟩,⟨⟨Z969,Z6090,Z969,Z969⟩,⟨(R u63 Z2404 63),(R (R Z7593 u28 28) u108 108),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3651,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5425 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1248 57),Z6380,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2771,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R u7 Z340 7),(R (R Z5593 u96 96) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1698 65),Z6632,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3121 u108 108) u116 116),(R (R Z4787 u90 90) u100 100)⟩,⟨⟨(R u7 Z725 7),Z5950,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2136,Z6898,Z2136,Z2136⟩,Z3491,(R (R (R Z5107 u84 84) u93 93) u109 109)⟩,⟨⟨Z1046,Z6138,Z1046,Z1046⟩,⟨(R u121 Z2547 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762,Z5273⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5452 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1369,(R Z6436 u108 108),Z1369,Z1369⟩,(R u57 Z2939 57),(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R u14 Z459 14),(R Z5641 u96 96),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1765,(R Z6712 u116 116),Z1765,Z1765⟩,(R u63 Z3230 63),(R Z4832 u96 96)⟩,⟨⟨(R u65 Z840 65),Z5994,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R Z7184 u75 75) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3550,(R (R Z5132 u84 84) u100 100)⟩,⟨⟨Z1092,(R (R Z6218 u75 75) u108 108),Z1092,Z1092⟩,Z2586,Z3835,(R (R Z5319 u90 90) u109 109)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z5515 u93 93) u96 96),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1461,Z6500,Z1461,Z1461⟩,(R u121 Z2959 121),(R Z4463 u96 96)⟩,⟨⟨Z548,(R Z5693 u100 100),Z548,Z548⟩,⟨Z1838,Z6797,Z1838,Z1838⟩,Z3337,(R Z4881 u109 109)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6036 u75 75),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2306,Z7490,Z2306,Z2306⟩,Z3609,(R Z5179 u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6272,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2635,Z3878,(R (R (R Z5344 u90 90) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5397 u90 90) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,(R (R Z6342 u16 16) u116 116),Z1182,Z1182⟩,Z2719,(R Z4168 u84 84)⟩,⟨⟨(R u7 Z306 7),(R (R Z5566 u93 93) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6580,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,(R u121 (R u107 Z3047 107) 121),(R Z4751 u84 84)⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5830 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u7 Z1996 7),Z6885,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3428,(R (R Z5084 u84 84) u90 90)⟩,⟨⟨Z976,Z6100,Z976,Z976⟩,⟨(R (R (R (R Z2451 u103 103) u109 109) u112 112) u127 127),(R Z7641 u116 116),(R (R (R (R Z2451 u103 103) u109 109) u112 112) u127 127),(R (R (R (R Z2451 u103 103) u109 109) u112 112) u127 127)⟩,Z3710,(R Z5233 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5431 u96 96) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6394 u116 116),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2825,(R Z4292 u90 90)⟩,⟨⟨(R u1 Z398 1),(R (R Z5610 u96 96) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1712,(R Z6648 u116 116),Z1712,Z1712⟩,(R u126 Z3195 126),(R Z4797 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5962 u75 75),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2159,Z6950,Z2159,Z2159⟩,Z3503,(R (R Z5111 u84 84) u93 93)⟩,⟨⟨(R Z1070 u93 93),(R Z6164 u116 116),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2556,(R (R Z7849 u108 108) u116 116),Z2556,Z2556⟩,Z3776,(R Z5287 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5482 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1389,Z6448,Z1389,Z1389⟩,(R u57 Z2947 57),(R Z4400 u93 93)⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5665 u100 100) u112 112),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1791 u43 43),(R Z6733 u16 16),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4841 u100 100) u109 109)⟩,⟨⟨(R u65 Z849 65),Z6008,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2253,(R Z7300 u16 16),Z2253,Z2253⟩,Z3568,(R (R Z5149 u84 84) u109 109)⟩,⟨⟨Z1104,(R Z6232 u75 75),Z1104,Z1104⟩,(R Z2611 u118 118),Z3860,(R Z5325 u90 90)⟩⟩,⟨⟨⟨Z194,(R (R Z5522 u93 93) u100 100),Z194,Z194⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6520 u108 108),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u121 Z2963 121),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5762 u109 109),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R Z1893 u38 38),(R Z6808 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3355,(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6046,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2316 u61 61),(R Z7510 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3614,(R (R Z5195 u90 90) u96 96)⟩,⟨⟨(R u7 Z1141 7),(R Z6288 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2660 u116 116),Z3882,(R (R Z5350 u90 90) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5358 u90 90) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1149 7),(R Z6304 u16 16),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2665,(R Z4121 u84 84)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5543 u93 93) u109 109),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u63 Z1563 63),(R Z6536 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4630 u109 109)⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z5772 u112 112),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R (R Z1923 u103 103) u109 109),(R Z6829 u28 28),(R (R Z1923 u103 103) u109 109),(R (R Z1923 u103 103) u109 109)⟩,Z3382,(R Z5067 u84 84)⟩,⟨⟨Z942,(R Z6064 u28 28),Z942,Z942⟩,⟨(R u62 Z2354 62),(R Z7568 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3620,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5410 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1207 u56 56),Z6354,(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2731,(R Z4200 u93 93)⟩,⟨⟨(R u71 Z324 71),(R Z5577 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1672 1),Z6604,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z3071,(R (R Z4760 u84 84) u109 109)⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z5855,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u57 Z2100 57),Z6890,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3446,(R Z5092 u84 84)⟩,⟨⟨Z986,(R Z6112 u16 16),Z986,Z986⟩,⟨(R u57 Z2512 57),(R Z7734 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737,(R Z5245 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5439 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1352,(R Z6410 u28 28),Z1352,Z1352⟩,(R u120 Z2855 120),(R Z4324 u100 100)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u102 Z1744 102),(R Z6668 u116 116),(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u126 Z3203 126),(R (R Z4818 u93 93) u109 109)⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112),Z5976,(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z808 u72 72) u78 78) u96 96) u112 112)⟩,⟨(R Z2185 u108 108),(R Z6990 u116 116),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3521,(R (R (R Z5120 u84 84) u96 96) u112 112)⟩,⟨⟨Z1077,(R Z6184 u75 75),Z1077,Z1077⟩,Z2573,Z3789,Z5301⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5492 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1430,Z6472,Z1430,Z1430⟩,(R u121 Z2952 121),(R Z4416 u93 93)⟩,⟨⟨Z499,(R (R (R Z5680 u100 100) u109 109) u112 112),Z499,Z499⟩,⟨Z1822,(R Z6775 u108 108),Z1822,Z1822⟩,Z3320,(R Z4847 u100 100)⟩,⟨⟨Z877,(R Z6022 u116 116),Z877,Z877⟩,⟨Z2258,Z7385,Z2258,Z2258⟩,Z3575,(R Z5155 u84 84)⟩,⟨⟨Z1114,Z6248,Z1114,Z1114⟩,Z2620,Z3866,(R (R (R Z5333 u90 90) u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5375 u90 90) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1165 71),(R Z6316 u16 16),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2674,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨Z247,(R Z5547 u93 93),Z247,Z247⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z6554 u28 28) u108 108),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4650 u112 112)⟩,⟨⟨Z599,Z5781,Z599,Z599⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6849,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,Z3388,(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R Z964 u84 84),Z6076,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z7589 u28 28),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3645,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5421 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1239 57),Z6366,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R Z2767 u118 118),Z4240⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R Z5590 u96 96) u100 100) u109 109),(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u65 Z1692 65),(R Z6622 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R Z3097 u28 28) u64 64),(R Z4766 u84 84)⟩,⟨⟨(R u7 Z720 7),Z5918,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u121 Z2119 121),Z6894,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3454,(R (R (R Z5102 u84 84) u93 93) u96 96)⟩,⟨⟨Z1038,(R Z6130 u28 28),Z1038,Z1038⟩,⟨(R u121 Z2541 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756,(R Z5256 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5448 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1361,Z6424,Z1361,Z1361⟩,(R u120 (R u104 Z2914 104) 120),(R (R Z4372 u93 93) u96 96)⟩,⟨⟨Z440,(R (R Z5632 u96 96) u112 112),Z440,Z440⟩,⟨(R u102 Z1757 102),(R Z6700 u108 108),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u126 (R Z3210 u118 118) 126),(R Z4822 u93 93)⟩,⟨⟨(R u1 Z814 1),Z5988,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z2226 107),(R Z7075 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3545,(R (R Z5125 u84 84) u96 96)⟩,⟨⟨Z1083,(R Z6200 u75 75),Z1083,Z1083⟩,Z2582,Z3825,(R (R Z5314 u90 90) u96 96)⟩⟩,⟨⟨⟨Z164,(R (R Z5511 u93 93) u96 96),Z164,Z164⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z6488 u116 116),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,(R u121 Z2956 121),(R Z4448 u96 96)⟩,⟨⟨(R Z518 u43 43),(R (R Z5688 u100 100) u112 112),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1832,Z6794,Z1832,Z1832⟩,Z3326,Z4866⟩,⟨⟨Z887,Z6029,Z887,Z887⟩,⟨Z2262,(R (R Z7444 u16 16) u28 28),Z2262,Z2262⟩,Z3595,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨(R Z1127 u118 118),Z6260,(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2629,Z3875,(R (R Z5338 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5391 u90 90) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1172 71),(R Z6328 u16 16),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2681,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z5561 u93 93) u109 109),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6568 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u63 (R u57 Z3031 57) 63),Z4688⟩,⟨⟨Z625,(R Z5824 u109 109),Z625,Z625⟩,⟨(R u7 Z1992 7),(R Z6878 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3424,(R (R Z5078 u84 84) u90 90)⟩,⟨⟨Z971,Z6092,Z971,Z971⟩,⟨(R u63 Z2415 63),(R Z7594 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3663,(R Z5225 u93 93)⟩⟩,⟨⟨⟨Z35,(R Z5426 u93 93),Z35,Z35⟩,⟨(R u121 Z1276 121),(R Z6386 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2777 62),(R (R Z4264 u90 90) u96 96)⟩,⟨⟨Z387,(R (R Z5594 u96 96) u100 100),Z387,Z387⟩,⟨(R u65 Z1700 65),(R Z6638 u108 108),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z4791 u90 90) u109 109)⟩,⟨⟨(R u71 Z733 71),Z5954,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2140,(R Z6899 u116 116),Z2140,Z2140⟩,Z3498,(R (R (R Z5108 u84 84) u93 93) u112 112)⟩,⟨⟨Z1047,(R Z6154 u108 108),Z1047,Z1047⟩,⟨(R u121 Z2548 121),(R (R Z7792 u108 108) u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763,Z5275⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5466 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1372,Z6440,Z1372,Z1372⟩,(R u57 Z2940 57),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨Z464,(R Z5645 u96 96),Z464,Z464⟩,⟨(R Z1787 u43 43),Z6713,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u63 Z3231 63),(R Z4834 u96 96)⟩,⟨⟨(R u65 Z843 65),Z5996,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R (R Z7192 u16 16) u28 28) u75 75),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3563,(R (R Z5133 u84 84) u100 100)⟩,⟨⟨Z1095,(R Z6224 u75 75),Z1095,Z1095⟩,Z2596,Z3854,(R (R Z5320 u90 90) u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z5516 u93 93) u96 96),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6508,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u121 Z2960 121),(R Z4464 u96 96)⟩,⟨⟨Z550,(R Z5696 u100 100),Z550,Z550⟩,⟨Z1871,Z6799,Z1871,Z1871⟩,Z3341,(R Z4885 u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6040,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2308,(R Z7491 u28 28),Z2308,Z2308⟩,Z3610,(R Z5181 u84 84)⟩,⟨⟨(R u7 Z1135 7),(R Z6278 u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2655,Z3879,(R (R (R Z5345 u90 90) u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5398 u90 90) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1193,(R (R Z6344 u16 16) u116 116),Z1193,Z1193⟩,Z2722,(R Z4170 u84 84)⟩,⟨⟨(R u7 Z314 7),(R (R Z5567 u93 93) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6586 u108 108),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,(R u121 Z3048 121),(R (R Z4752 u84 84) u90 90)⟩,⟨⟨(R u14 Z657 14),(R Z5833 u109 109),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u7 Z1997 7),(R Z6886 u16 16),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3430,(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z977,(R Z6102 u75 75),Z977,Z977⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z7665 u116 116),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3713,(R (R Z5235 u96 96) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5433 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z6398,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u63 Z2836 63),(R Z4296 u90 90)⟩,⟨⟨(R u1 Z404 1),(R Z5611 u96 96),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1726,Z6650,Z1726,Z1726⟩,(R u126 Z3198 126),(R Z4801 u100 100)⟩,⟨⟨(R u71 Z746 71),Z5968,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2161,(R Z6957 u116 116),Z2161,Z2161⟩,Z3505,(R (R Z5113 u84 84) u93 93)⟩,⟨⟨(R Z1073 u93 93),Z6168,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2560,(R (R Z7851 u108 108) u116 116),Z2560,Z2560⟩,Z3778,(R Z5288 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5483 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1390 u75 75),Z6452,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R (R u57 Z2948 57) u61 61),(R Z4404 u93 93)⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5666 u100 100),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u107 Z1805 107),Z6735,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4842 u100 100) u112 112)⟩,⟨⟨(R u65 Z851 65),(R Z6014 u108 108),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2254,(R (R Z7303 u16 16) u108 108),Z2254,Z2254⟩,Z3569,(R (R Z5150 u84 84) u112 112)⟩,⟨⟨Z1105,(R Z6236 u16 16),Z1105,Z1105⟩,(R (R Z2612 u116 116) u118 118),Z3861,(R (R (R Z5327 u90 90) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5524 u93 93) u100 100) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1553,Z6524,Z1553,Z1553⟩,(R u121 Z2964 121),(R Z4492 u100 100)⟩,⟨⟨Z583,(R Z5764 u109 109),Z583,Z583⟩,⟨(R Z1894 u38 38),Z6809,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z3357,(R (R Z5060 u84 84) u96 96)⟩,⟨⟨Z917,Z6048,Z917,Z917⟩,⟨(R Z2318 u61 61),(R Z7512 u28 28),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3615,(R (R Z5196 u90 90) u100 100)⟩,⟨⟨(R u7 Z1143 7),Z6292,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2661 u116 116),Z3883,(R (R Z5353 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5359 u90 90) u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1158 71),(R Z6308 u16 16),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2668,(R Z4122 u84 84)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5544 u93 93) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u63 Z1566 63),(R Z6538 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4632 u109 109)⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z5774,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6837 u116 116),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,Z3384,(R Z5068 u84 84)⟩,⟨⟨Z943,Z6066,Z943,Z943⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z7578 u28 28),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3632,(R Z5210 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5413 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u120 Z1212 120),Z6356,(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2735,(R Z4208 u100 100)⟩,⟨⟨(R u71 Z325 71),(R Z5579 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1677 1),Z6608,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R Z3092 u64 64),(R (R Z4761 u84 84) u112 112)⟩,⟨⟨Z705,Z5858,Z705,Z705⟩,⟨(R u57 Z2102 57),(R Z6891 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3447,(R Z5096 u84 84)⟩,⟨⟨Z989,Z6114,Z989,Z989⟩,⟨(R u57 Z2518 57),(R (R Z7737 u28 28) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3739,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5441 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1355,(R Z6412 u28 28),Z1355,Z1355⟩,(R u120 Z2858 120),(R Z4342 u112 112)⟩,⟨⟨(R u65 Z430 65),(R (R Z5626 u96 96) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1746,Z6672,Z1746,Z1746⟩,(R u126 Z3205 126),(R (R Z4819 u93 93) u112 112)⟩,⟨⟨(R (R (R Z809 u72 72) u96 96) u112 112),Z5980,(R (R (R Z809 u72 72) u96 96) u112 112),(R (R (R Z809 u72 72) u96 96) u112 112)⟩,⟨(R Z2186 u108 108),(R (R Z6997 u28 28) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3522,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z1079,(R Z6188 u75 75),Z1079,Z1079⟩,Z2576,Z3803,Z5305⟩⟩,⟨⟨⟨Z141,Z5494,Z141,Z141⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R Z6478 u108 108),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,(R u121 Z2953 121),(R (R Z4424 u96 96) u100 100)⟩,⟨⟨Z514,(R (R Z5681 u100 100) u109 109),Z514,Z514⟩,⟨Z1826,(R (R Z6783 u16 16) u28 28),Z1826,Z1826⟩,Z3322,(R Z4860 u109 109)⟩,⟨⟨Z879,(R Z6024 u116 116),Z879,Z879⟩,⟨Z2259,(R (R Z7401 u16 16) u28 28),Z2259,Z2259⟩,Z3589,(R (R Z5167 u84 84) u109 109)⟩,⟨⟨(R Z1124 u118 118),Z6252,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2622,Z3868,(R (R Z5334 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5376 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1167 71),(R Z6318 u16 16),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2675,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨Z259,(R Z5549 u93 93),Z259,Z259⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z6556 u28 28) u108 108),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,(R u57 Z3020 57),(R Z4654 u112 112)⟩,⟨⟨(R u14 Z606 14),Z5784,(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6852 u108 108),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,Z3390,(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R Z966 u84 84),Z6080,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z7590 u28 28),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3647,Z5216⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5423 u93 93) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1242 57),Z6368,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2769 u118 118),Z4248⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5591 u96 96) u100 100) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1694 65),(R Z6624 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z3118 u108 108) u116 116),(R (R Z4785 u90 90) u93 93)⟩,⟨⟨(R u7 Z722 7),Z5930,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6895,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3456,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩,⟨⟨Z1041,Z6134,Z1041,Z1041⟩,⟨(R u121 Z2542 121),(R (R Z7763 u28 28) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3759,(R Z5270 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5449 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1363 u28 28),Z6428,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u120 (R u104 Z2924 104) 120),(R (R Z4376 u93 93) u100 100)⟩,⟨⟨(R u14 Z452 14),(R (R Z5634 u96 96) u112 112),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1758,(R Z6704 u116 116),Z1758,Z1758⟩,(R u63 Z3228 63),(R Z4824 u93 93)⟩,⟨⟨(R u1 Z817 1),(R Z5990 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7097 u28 28),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3546,(R (R Z5128 u84 84) u100 100)⟩,⟨⟨Z1088,(R Z6208 u75 75),Z1088,Z1088⟩,Z2584,Z3830,(R (R Z5315 u90 90) u100 100)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5513 u93 93) u96 96) u109 109),Z165,Z165⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6492,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,(R u121 Z2957 121),(R Z4452 u96 96)⟩,⟨⟨(R Z519 u43 43),(R (R Z5689 u100 100) u112 112),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1833,Z6795,Z1833,Z1833⟩,Z3328,(R (R Z4876 u109 109) u112 112)⟩,⟨⟨Z897,Z6030,Z897,Z897⟩,⟨Z2299,(R (R (R Z7449 u16 16) u28 28) u108 108),Z2299,Z2299⟩,Z3596,(R (R Z5176 u84 84) u112 112)⟩,⟨⟨(R Z1128 u118 118),Z6264,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2631,Z3876,(R (R (R Z5340 u90 90) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5393 u90 90) u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z1174 71),(R (R Z6334 u16 16) u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2682,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨(R u7 Z304 7),(R (R Z5562 u93 93) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z6572,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,(R u57 Z3033 57),Z4704⟩,⟨⟨(R (R (R Z649 u78 78) u93 93) u109 109),(R Z5826 u109 109),(R (R (R Z649 u78 78) u93 93) u109 109),(R (R (R Z649 u78 78) u93 93) u109 109)⟩,⟨(R u7 Z1993 7),(R Z6880 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3425,(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨Z973,(R Z6094 u116 116),Z973,Z973⟩,⟨(R u63 Z2417 63),(R (R Z7595 u28 28) u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3707,(R (R Z5227 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5427 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1277 121),Z6390,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2781 62),(R (R Z4268 u90 90) u100 100)⟩,⟨⟨(R u1 Z389 1),(R (R Z5596 u96 96) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1701 65),Z6644,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z3191 62),(R (R Z4792 u90 90) u112 112)⟩,⟨⟨(R u71 Z739 71),Z5956,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2151,Z6900,Z2151,Z2151⟩,Z3500,(R (R Z5109 u84 84) u93 93)⟩,⟨⟨Z1049,Z6160,Z1049,Z1049⟩,⟨(R u121 Z2550 121),(R Z7806 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3764,(R (R Z5285 u109 109) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5471,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1376,(R Z6444 u116 116),Z1376,Z1376⟩,(R u57 Z2941 57),(R (R Z4394 u93 93) u112 112)⟩,⟨⟨Z470,(R Z5648 u96 96),Z470,Z470⟩,⟨Z1788,(R Z6716 u16 16),Z1788,Z1788⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4836 u96 96)⟩,⟨⟨(R u65 Z845 65),Z5998,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R Z7217 u28 28) u75 75),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3564,(R (R Z5134 u84 84) u100 100)⟩,⟨⟨(R Z1098 u30 30),(R (R Z6226 u75 75) u116 116),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R (R Z2607 u116 116) u118 118),Z3858,(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5517 u93 93) u96 96),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6512,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u121 Z2961 121),(R Z4476 u100 100)⟩,⟨⟨Z555,(R Z5700 u100 100),Z555,Z555⟩,⟨Z1885,(R Z6804 u116 116),Z1885,Z1885⟩,Z3351,(R Z4887 u112 112)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6042 u16 16),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2310,(R Z7499 u116 116),Z2310,Z2310⟩,Z3611,(R Z5185 u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6280 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2658,Z3880,(R (R Z5346 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5399 u90 90) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1199,(R Z6348 u16 16),Z1199,Z1199⟩,Z2723,(R Z4172 u84 84)⟩,⟨⟨(R u7 Z315 7),(R (R Z5568 u93 93) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1659,Z6592,Z1659,Z1659⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4754 u84 84) u93 93)⟩,⟨⟨(R u14 Z661 14),(R Z5839 u112 112),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z2083,Z6887,Z2083,Z2083⟩,Z3437,(R (R Z5088 u84 84) u93 93)⟩,⟨⟨Z980,Z6106,Z980,Z980⟩,⟨(R (R (R Z2478 u16 16) u40 40) u64 64),(R Z7688 u28 28),(R (R (R Z2478 u16 16) u40 40) u64 64),(R (R (R Z2478 u16 16) u40 40) u64 64)⟩,Z3715,(R Z5237 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5435 u96 96) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1312 u28 28),Z6400,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u63 Z2839 63),(R Z4308 u90 90)⟩,⟨⟨(R u1 Z405 1),(R Z5612 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1734 u38 38),Z6652,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u126 Z3199 126),(R (R Z4813 u93 93) u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z5970 u16 16),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2162,(R Z6961 u28 28),Z2162,Z2162⟩,Z3506,(R (R (R Z5115 u84 84) u96 96) u100 100)⟩,⟨⟨(R Z1074 u93 93),(R Z6172 u75 75),(R Z1074 u93 93),(R Z1074 u93 93)⟩,Z2566,Z3780,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5486 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1391 u75 75),(R Z6456 u28 28),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u121 Z2949 121),(R Z4406 u93 93)⟩,⟨⟨(R Z490 u90 90),(R Z5667 u100 100),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z6764 u16 16),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R u126 (R u120 Z3301 120) 126),(R Z4843 u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z6016 u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2255,(R Z7322 u28 28),Z2255,Z2255⟩,Z3570,(R Z5151 u84 84)⟩,⟨⟨Z1107,Z6238,Z1107,Z1107⟩,Z2613,Z3862,(R (R (R Z5328 u90 90) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5525 u93 93) u100 100) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1554,(R Z6528 u116 116),Z1554,Z1554⟩,(R u62 (R u57 Z2966 57) 62),(R Z4496 u100 100)⟩,⟨⟨Z584,(R Z5766 u109 109),Z584,Z584⟩,⟨(R Z1895 u38 38),Z6811,(R Z1895 u38 38),(R Z1895 u38 38)⟩,Z3372,(R Z5063 u84 84)⟩,⟨⟨Z926,Z6052,Z926,Z926⟩,⟨(R Z2319 u61 61),(R Z7520 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3616,(R Z5198 u90 90)⟩,⟨⟨(R u7 Z1145 7),(R Z6294 u16 16),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2662 u116 116),Z3885,(R (R (R Z5355 u90 90) u100 100) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5361 u90 90) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1161 71),(R (R Z6310 u16 16) u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2669,(R Z4123 u84 84)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5545 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1574,(R Z6542 u28 28),Z1574,Z1574⟩,(R u126 (R u121 Z2996 121) 126),(R Z4636 u109 109)⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5775,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R (R Z6844 u28 28) u108 108),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,Z3385,(R Z5069 u84 84)⟩,⟨⟨Z958,Z6068,Z958,Z958⟩,⟨(R u62 Z2360 62),(R Z7586 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3642,Z5212⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5418 u93 93) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u96 96),Z6360,(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,(R Z2740 u61 61),Z4216⟩,⟨⟨(R u71 Z327 71),(R Z5582 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1678 1),(R Z6614 u108 108),(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R Z3093 u28 28) u64 64),(R Z4762 u84 84)⟩,⟨⟨(R u7 Z716 7),Z5890,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6892,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3451,(R Z5097 u84 84)⟩,⟨⟨Z1023,Z6122,Z1023,Z1023⟩,⟨(R u121 Z2535 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3741,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5444 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1358,Z6416,Z1358,Z1358⟩,(R (R Z2877 u103 103) u127 127),Z4364⟩,⟨⟨(R u65 Z431 65),(R (R Z5628 u96 96) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u102 Z1755 102),(R Z6692 u108 108),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R u126 Z3206 126),(R Z4820 u93 93)⟩,⟨⟨(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),Z5982,(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112),(R (R (R (R Z810 u72 72) u78 78) u96 96) u112 112)⟩,⟨Z2187,(R Z7064 u108 108),Z2187,Z2187⟩,Z3524,(R (R Z5122 u84 84) u96 96)⟩,⟨⟨Z1080,(R Z6192 u75 75),Z1080,Z1080⟩,Z2579,Z3823,Z5308⟩⟩,⟨⟨⟨Z162,Z5504,Z162,Z162⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z6480 u108 108),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,(R u121 Z2954 121),(R Z4432 u96 96)⟩,⟨⟨(R Z515 u43 43),(R (R Z5685 u100 100) u109 109),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1827,(R Z6786 u16 16),Z1827,Z1827⟩,Z3323,(R Z4861 u112 112)⟩,⟨⟨Z882,Z6026,Z882,Z882⟩,⟨Z2260,(R (R Z7409 u16 16) u116 116),Z2260,Z2260⟩,Z3591,(R (R Z5168 u84 84) u109 109)⟩,⟨⟨(R Z1125 u118 118),(R Z6254 u28 28),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2623,Z3873,(R (R Z5335 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5380 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1169 71),(R Z6320 u16 16),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2676,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R Z270 u38 38),(R (R (R Z5559 u93 93) u109 109) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z6560 u28 28),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,(R u57 Z3022 57),(R Z4666 u112 112)⟩,⟨⟨(R u14 Z609 14),(R (R Z5819 u109 109) u112 112),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6863,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,Z3413,(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨(R Z967 u84 84),(R Z6086 u108 108),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2401,(R Z7591 u28 28),Z2401,Z2401⟩,Z3649,Z5220⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5424 u93 93) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1244 57),Z6378,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R Z2770 u118 118),(R (R Z4258 u90 90) u93 93)⟩,⟨⟨(R u7 Z337 7),(R (R Z5592 u96 96) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1695 65),Z6628,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z3120 u108 108),(R (R Z4786 u90 90) u96 96)⟩,⟨⟨(R u7 Z723 7),Z5942,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6897 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3458,(R (R Z5105 u84 84) u93 93)⟩,⟨⟨Z1044,Z6136,Z1044,Z1044⟩,⟨(R u121 Z2544 121),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3760,Z5271⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5450 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1364 u28 28),(R Z6434 u108 108),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z4384 u93 93)⟩,⟨⟨(R u14 Z453 14),(R (R Z5636 u96 96) u112 112),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R Z1762 u100 100),Z6708,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u63 Z3229 63),(R (R Z4826 u96 96) u100 100)⟩,⟨⟨(R u1 Z823 1),(R Z5992 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z7115,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3547,(R (R (R Z5131 u84 84) u100 100) u112 112)⟩,⟨⟨Z1089,(R Z6212 u75 75),Z1089,Z1089⟩,Z2585,Z3833,(R Z5317 u90 90)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5514 u93 93) u96 96) u112 112),Z166,Z166⟩,⟨Z1459,(R Z6496 u28 28),Z1459,Z1459⟩,(R u121 Z2958 121),(R Z4461 u96 96)⟩,⟨⟨Z546,(R (R Z5691 u100 100) u112 112),Z546,Z546⟩,⟨Z1834,(R Z6796 u28 28),Z1834,Z1834⟩,Z3333,(R Z4879 u109 109)⟩,⟨⟨Z909,Z6032,Z909,Z909⟩,⟨Z2304,(R (R (R Z7451 u16 16) u28 28) u116 116),Z2304,Z2304⟩,Z3608,(R Z5178 u84 84)⟩,⟨⟨Z1129,Z6268,Z1129,Z1129⟩,Z2632,Z3877,(R (R Z5342 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5395 u90 90) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1175 71),(R Z6340 u16 16),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2686,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u7 Z305 7),(R (R Z5564 u93 93) u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6576,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z3046 121),Z4716⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R Z5828 u109 109),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u7 Z1995 7),(R Z6884 u75 75),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3427,(R (R Z5083 u84 84) u90 90)⟩,⟨⟨Z974,Z6098,Z974,Z974⟩,⟨(R Z2423 u43 43),(R Z7596 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3708,(R Z5231 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5429 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1282 u90 90) u93 93),Z6392,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R u62 Z2790 62),(R (R Z4288 u90 90) u112 112)⟩,⟨⟨(R u1 Z392 1),(R (R Z5609 u96 96) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1704 65),(R Z6646 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z4795 u90 90)⟩,⟨⟨(R u71 Z740 71),Z5958,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2157,(R Z6939 u16 16),Z2157,Z2157⟩,Z3501,(R (R Z5110 u84 84) u93 93)⟩,⟨⟨Z1056,(R Z6162 u116 116),Z1056,Z1056⟩,⟨(R u121 Z2551 121),(R Z7817 u116 116),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3775,(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5481 u109 109) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1388 u75 75),Z6446,(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u57 Z2946 57),(R (R Z4396 u93 93) u112 112)⟩,⟨⟨Z481,(R (R Z5664 u100 100) u109 109),Z481,Z481⟩,⟨(R Z1790 u43 43),Z6724,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4839 u100 100)⟩,⟨⟨(R u65 Z847 65),Z6006,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3566,(R (R Z5136 u84 84) u100 100)⟩,⟨⟨Z1103,(R (R Z6228 u75 75) u116 116),Z1103,Z1103⟩,(R (R Z2608 u116 116) u118 118),Z3859,(R Z5323 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R Z5519 u93 93) u96 96),(R (R (R Z192 u72 72) u84 84) u100 100),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6518 u108 108),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R u121 Z2962 121),(R (R Z4484 u100 100) u109 109)⟩,⟨⟨Z561,(R (R Z5761 u109 109) u112 112),Z561,Z561⟩,⟨Z1888,Z6807,Z1888,Z1888⟩,Z3353,(R Z5058 u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z6044 u16 16),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2313,Z7501,Z2313,Z2313⟩,Z3613,(R Z5193 u90 90)⟩,⟨⟨(R u7 Z1139 7),Z6284,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2659,Z3881,(R (R Z5348 u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5401 u90 90) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1203,Z6350,Z1203,Z1203⟩,Z2726,(R Z4184 u84 84)⟩,⟨⟨(R u7 Z316 7),(R (R Z5570 u93 93) u112 112),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u1 Z1663 1),(R Z6596 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z3059 121),(R (R Z4756 u84 84) u100 100)⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5841 u112 112),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u57 Z2089 57),Z6888,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3443,(R (R Z5089 u84 84) u96 96)⟩,⟨⟨Z982,Z6108,Z982,Z982⟩,⟨(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R Z7693 u28 28) u108 108),(R (R (R Z2480 u16 16) u40 40) u64 64),(R (R (R Z2480 u16 16) u40 40) u64 64)⟩,Z3733,(R (R Z5239 u96 96) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5436 u96 96) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6404,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R Z2848 u56 56),(R Z4313 u93 93)⟩,⟨⟨(R u65 Z418 65),(R Z5613 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1735 u38 38),(R Z6660 u108 108),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u126 Z3200 126),(R (R Z4814 u93 93) u100 100)⟩,⟨⟨(R Z754 u75 75),(R Z5972 u16 16),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z2171,Z6979,Z2171,Z2171⟩,Z3517,(R (R Z5117 u84 84) u96 96)⟩,⟨⟨(R Z1075 u93 93),(R (R Z6176 u16 16) u75 75),(R Z1075 u93 93),(R Z1075 u93 93)⟩,Z2567,Z3784,(R Z5294 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5488 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1392 u75 75),Z6460,(R Z1392 u75 75),(R Z1392 u75 75)⟩,(R u121 Z2950 121),(R Z4408 u93 93)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5668 u100 100),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1820,Z6765,Z1820,Z1820⟩,Z3318,(R Z4844 u100 100)⟩,⟨⟨Z864,Z6018,Z864,Z864⟩,⟨Z2256,Z7340,Z2256,Z2256⟩,Z3572,(R Z5152 u84 84)⟩,⟨⟨Z1108,Z6240,Z1108,Z1108⟩,Z2617,Z3863,(R (R Z5330 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5526 u93 93) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u63 Z1557 63),Z6532,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4508 u100 100)⟩,⟨⟨Z586,(R Z5768 u112 112),Z586,Z586⟩,⟨Z1897,(R Z6816 u116 116),Z1897,Z1897⟩,Z3373,(R (R Z5065 u84 84) u109 109)⟩,⟨⟨Z938,Z6056,Z938,Z938⟩,⟨(R Z2320 u61 61),(R (R Z7529 u28 28) u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3618,(R (R Z5201 u90 90) u112 112)⟩,⟨⟨(R u7 Z1146 7),(R Z6296 u16 16),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2663 u116 116),Z3886,(R (R (R Z5356 u90 90) u100 100) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21907 ok21907)
