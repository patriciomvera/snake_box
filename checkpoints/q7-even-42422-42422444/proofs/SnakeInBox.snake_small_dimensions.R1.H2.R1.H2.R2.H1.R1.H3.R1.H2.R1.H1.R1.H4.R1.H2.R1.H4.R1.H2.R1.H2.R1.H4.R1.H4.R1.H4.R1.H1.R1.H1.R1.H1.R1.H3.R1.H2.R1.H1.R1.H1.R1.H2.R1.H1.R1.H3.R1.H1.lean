import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32407 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100059450884120) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 8486511185782886891584) (lf 125355399856260) (lf 125355399856260)) (node (lf 990904631520952460) (lf 16846143568) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 3195139) (lf 111063023091786) (lf 3195139) (lf 3195139))) (node (node (lf 221195) (lf 1116978477548388380) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 134699301863432) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865689) (lf 6051198665889813790732) (lf 66526426865689) (lf 66526426865689)) (lf 3424567)) (node (node (lf 12013707411) (lf 105565330604086) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 1130512368188047382) (lf 12886417590) (lf 12886417590)) (node (lf 61029808136231) (lf 122055723646996) (lf 61029808136231) (lf 61029808136231)) (lf 3408241)) (node (node (lf 85772310036618) (lf 136354475212896) (lf 85772310036618) (lf 85772310036618)) (node (lf 11953868503918561476612) (lf 1130514568285077542) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16175186156) (lf 90166933454884) (lf 16175186156) (lf 16175186156)) (lf 737291))) (node (node (node (lf 1204359) (lf 1035940071326973976) (lf 1204359) (lf 1204359)) (node (lf 3288653861) (lf 1026937269984608340) (lf 3288653861) (lf 3288653861)) (node (lf 16040714439) (lf 630578721601978376) (lf 16040714439) (lf 16040714439)) (node (lf 3178765) (lf 999917878088761418) (lf 3178765) (lf 3178765))) (node (node (lf 95118293049477) (lf 8855446047466539712540) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 1130496974353940492) (lf 16040452263) (lf 16040452263)) (node (lf 14832738461) (lf 675616915288408076) (lf 14832738461) (lf 14832738461)) (lf 3260743)) (node (node (lf 117108525670533) (lf 15301640250) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 1130512368456482842) (lf 1564735) (lf 1564735)) (node (lf 62129454243941) (lf 122058139942934) (lf 62129454243941) (lf 62129454243941)) (lf 3219847)) (node (node (lf 120956816359564) (lf 100062672142390) (lf 120956816359564) (lf 120956816359564)) (node (lf 125907840311429) (lf 138001058758704) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023651) (lf 122058140074022) (lf 2023651) (lf 2023651)) (lf 1116992772206690358))) (node (node (node (lf 2483134469) (lf 1080987063388209176) (lf 2483134469) (lf 2483134469)) (node (lf 90067113590792198824411146) (lf 1117015860944044118) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 101164196823048) (lf 14295916691) (lf 14295916691)) (lf 3211543)) (node (node (lf 1302667) (lf 136350985551916) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 1103464382010146836) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101313244) (lf 909828289194442764) (lf 15101313244) (lf 15101313244)) (lf 3359063)) (node (node (lf 100615985488019) (lf 13690912844) (lf 100615985488019) (lf 100615985488019)) (node (lf 864796144030826654) (lf 138002265882656) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16175177933) (lf 972878684917268506) (lf 16175177933) (lf 16175177933)) (lf 9060401176)) (node (node (lf 53328528793625) (lf 105559156588602) (lf 53328528793625) (lf 53328528793625)) (node (lf 14564237449) (lf 16443179088) (lf 14564237449) (lf 14564237449)) (node (lf 8121147479) (lf 792726999885283370) (lf 8121147479) (lf 8121147479)) (lf 126453166162010))) (node (node (node (lf 1105927) (lf 10469720092) (lf 1105927) (lf 1105927)) (node (lf 11068262641749675245580) (lf 1130485978969063432) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 9003002017000365523092) (lf 792708308187611144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3227943)) (node (node (lf 5435957257) (lf 9150503889449974857772) (lf 5435957257) (lf 5435957257)) (node (lf 105015777091751) (lf 134700107169812) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 738671705165398036) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 10330573015638421454868) (lf 15033172054) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5033746499) (lf 134701180911652) (lf 5033746499) (lf 5033746499)) (node (lf 132507192058031) (lf 118754235842592) (lf 132507192058031) (lf 132507192058031)) (lf 1035922481624170540)) (node (node (lf 11476967587) (lf 126450951569466) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 1103512763341062206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905775325369) (lf 972874283515314224) (lf 136905775325369) (lf 136905775325369)) (lf 94561892663320)))) (node (node (node (node (lf 155655) (lf 6040272920) (lf 155655) (lf 155655)) (node (lf 6912532515) (lf 8855473088855513284672) (lf 6912532515) (lf 6912532515)) (node (lf 1062970472097415308) (lf 138003609223256) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 3318163) (lf 12348883024) (lf 3318163) (lf 3318163))) (node (node (lf 1269899) (lf 8855301932278463594524) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 134699302060040) (lf 7449468971) (lf 7449468971)) (node (lf 16711950553) (lf 828743704692031500) (lf 16711950553) (lf 16711950553)) (lf 3309887)) (node (node (lf 14161207443) (lf 12214550582) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 134700241584150) (lf 16644571321) (lf 16644571321)) (node (lf 131407143526567) (lf 972859988789952534) (lf 131407143526567) (lf 131407143526567)) (lf 3359091)) (node (node (lf 18143888236557) (lf 136354743648356) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 137999850209318) (lf 15369543875) (lf 15369543875)) (node (lf 16175169712) (lf 828755801064947750) (lf 16175169712) (lf 16175169712)) (lf 15436144742))) (node (node (node (lf 1335435) (lf 1008922871206674456) (lf 1335435) (lf 1335435)) (node (lf 7046832167) (lf 8486511196778003169364) (lf 7046832167) (lf 7046832167)) (node (lf 53331750395921) (lf 666607517010395144) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293453) (lf 118754235842640) (lf 3293453) (lf 3293453))) (node (node (lf 6346382602072256233604) (lf 100067101294636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4362477615) (lf 1103489670241091596) (lf 4362477615) (lf 4362477615)) (node (lf 15034212510) (lf 738667307118886924) (lf 15034212510) (lf 15034212510)) (lf 3457357)) (node (node (lf 116558232961156) (lf 16643981370) (lf 116558232961156) (lf 116558232961156)) (node (lf 35738356211759) (lf 137999044902938) (lf 35738356211759) (lf 35738356211759)) (node (lf 7584161895) (lf 882787997316579350) (lf 7584161895) (lf 7584161895)) (lf 3408255)) (node (node (lf 4228128799) (lf 8412580088802280210486) (lf 4228128799) (lf 4228128799)) (node (lf 56630687883331) (lf 138000521101360) (lf 56630687883331) (lf 56630687883331)) (node (lf 2056403) (lf 855775195645329446) (lf 2056403) (lf 2056403)) (lf 123154362794042))) (node (node (node (lf 4630814725) (lf 1117024657037197336) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 131948912394330) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1531272257522516036) (lf 6125057697579801018376) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3326231)) (node (node (lf 1433735) (lf 8486322023603420708908) (lf 1433735) (lf 1433735)) (node (lf 1080969475564880016) (lf 137998641659924) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 6913040483) (lf 999907978323214348) (lf 6913040483) (lf 6913040483)) (lf 3539287)) (node (node (lf 100066162565254) (lf 13691076684) (lf 100066162565254) (lf 100066162565254)) (node (lf 4362592289) (lf 16845176864) (lf 4362592289) (lf 4362592289)) (node (lf 15906480301) (lf 90166933094432) (lf 15906480301) (lf 15906480301)) (lf 136348502523928)) (node (node (lf 53328528744465) (lf 1080969471201902650) (lf 53328528744465) (lf 53328528744465)) (node (lf 14497136776) (lf 16846143672) (lf 14497136776) (lf 14497136776)) (node (lf 974903) (lf 972870984980430890) (lf 974903) (lf 974903)) (lf 123154362876000))) (node (node (node (lf 581639) (lf 10469851164) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 1130493675550572552) (lf 95119232770189) (lf 95119232770189)) (node (lf 12618104419557713788998) (lf 101164197412872) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3162411)) (node (node (lf 9731940489) (lf 1008900880974135340) (lf 9731940489) (lf 9731940489)) (node (lf 135802102669479) (lf 137998642249748) (lf 135802102669479) (lf 135802102669479)) (node (lf 1603336999258325028) (lf 81370840039444) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506533)) (node (node (lf 50029725442067) (lf 16107044950) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235326147) (lf 138003608797220) (lf 15235326147) (lf 15235326147)) (node (lf 131957436039342) (lf 7969741127546529169444) (lf 131957436039342) (lf 131957436039342)) (lf 12214919222)) (node (node (lf 12013854883) (lf 918839884214009920) (lf 12013854883) (lf 12013854883)) (node (lf 113263322349706) (lf 134703328591940) (lf 113263322349706) (lf 113263322349706)) (node (lf 136905573990584) (lf 909831590682116158) (lf 136905573990584) (lf 136905573990584)) (lf 475160)))) (node (node (node (node (lf 548883) (lf 954868679756480536) (lf 548883) (lf 548883)) (node (lf 100617059360931) (lf 1035940071327055948) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449747535) (lf 16846143592) (lf 7449747535) (lf 7449747535)) (node (lf 3514795) (lf 1071975470918910040) (lf 3514795) (lf 3514795))) (node (node (lf 42334217805837) (lf 918820093004709916) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 1130484879725854732) (lf 11879702699) (lf 11879702699)) (node (lf 190221619118106) (lf 7453151215494289850380) (lf 190221619118106) (lf 190221619118106)) (lf 3178821)) (node (node (lf 1220629) (lf 12214681654) (lf 1220629) (lf 1220629)) (node (lf 3959775259) (lf 1130493676758532122) (lf 3959775259) (lf 3959775259)) (node (lf 131407143297191) (lf 999889287296352278) (lf 131407143297191) (lf 131407143297191)) (lf 3375481)) (node (node (lf 2214830101) (lf 16643981418) (lf 2214830101) (lf 2214830101)) (node (lf 14295867589) (lf 1130507971483648042) (lf 14295867589) (lf 14295867589)) (node (lf 811059) (lf 792724800862027814) (lf 811059) (lf 811059)) (lf 16107044875))) (node (node (node (lf 1597603) (lf 1117009263874179096) (lf 1597603) (lf 1597603)) (node (lf 7046733833) (lf 1035944469642133588) (lf 7046733833) (lf 7046733833)) (node (lf 12396716473473078771728) (lf 675614713043927048) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3244303) (lf 1071975465952804952) (lf 3244303) (lf 3244303))) (node (node (lf 7527046286980775231620) (lf 116559775957036) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7583834161) (lf 1130514566540247052) (lf 7583834161) (lf 7583834161)) (node (lf 1843297) (lf 6494001588452941152268) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 47830433718291) (lf 12885639232) (lf 47830433718291) (lf 47830433718291)) (node (lf 4228309039) (lf 137999849668640) (lf 4228309039) (lf 4228309039)) (node (lf 8121032805) (lf 999917874599100438) (lf 8121032805) (lf 8121032805)) (lf 3539327)) (node (node (lf 10671579287) (lf 8486421108292781178934) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854511622) (lf 138000521297968) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1728691) (lf 972868784883367974) (lf 1728691) (lf 1728691)) (lf 7114014727))) (node (node (node (lf 13221568645) (lf 774704903586414620) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 1080990361923174502) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 999889286356828168) (lf 119311307530437) (lf 119311307530437)) (lf 3277083)) (node (node (lf 1695919) (lf 918828887084318764) (lf 1695919) (lf 1695919)) (node (lf 11289668611578869858322) (lf 1130496974890811412) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 6913024067) (lf 675621310113693716) (lf 6913024067) (lf 6913024067)) (lf 3473755)) (node (node (lf 48929945346069) (lf 14227816532) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115691389105) (lf 1130500274499485732) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929871) (lf 91266444738592) (lf 62129856929871) (lf 62129856929871)) (lf 85771235573788)) (node (node (lf 87046201075363972919820304) (lf 112157300195386) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979623499) (lf 1130511271360757822) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712130743) (lf 101166881767472) (lf 16712130743) (lf 16712130743)) (lf 774704900767711256))) (node (node (node (lf 1630343) (lf 7084369465202851627036) (lf 1630343) (lf 1630343)) (node (lf 130303739076749) (lf 1103478674856214536) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287348821) (lf 972852292208951304) (lf 53332287348821) (lf 53332287348821)) (lf 3309867)) (node (node (lf 1204243) (lf 1080958476085837868) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 1103472078725873686) (lf 105015642742935) (lf 105015642742935)) (node (lf 1099008066820260004) (lf 101165002522644) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3457383)) (node (node (lf 85231410240267290920763402) (lf 15435874394) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1130496976098770982) (lf 14161633475) (lf 14161633475)) (node (lf 62129856913489) (lf 828759099465662500) (lf 62129856913489) (lf 62129856913489)) (lf 12885426187)) (node (node (lf 8338730055520019054755) (lf 9150539929242110165056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 42336231399437) (lf 138003609075782) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007261) (lf 104465953521726) (lf 2007261) (lf 2007261)) (lf 704536)))) (node (node (node (node (lf 1138821) (lf 105560230330392) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 8855473095452583051340) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893198023) (lf 5460866824533992112136) (lf 13893198023) (lf 13893198023)) (node (lf 3211529) (lf 107759119499332) (lf 3211529) (lf 3211529))) (node (node (lf 81000834017453136398098442) (lf 1026906483659030556) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 137998104789004) (lf 11745452199) (lf 11745452199)) (node (lf 15101305037) (lf 666609717644263436) (lf 15101305037) (lf 15101305037)) (lf 3342661)) (node (node (lf 46731190509573) (lf 14227767354) (lf 46731190509573) (lf 46731190509573)) (node (lf 483357) (lf 134702523695130) (lf 483357) (lf 483357)) (node (lf 1071983720075411622) (lf 999890386807996438) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473785)) (node (node (lf 86321998758028) (lf 100061598400566) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295801989) (lf 138003608846378) (lf 14295801989) (lf 14295801989)) (node (lf 2007267) (lf 891813892429758502) (lf 2007267) (lf 2007267)) (lf 918834388870463542))) (node (node (node (lf 1409359877) (lf 136347495612440) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 131948912263254) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 7969669054559328321544) (lf 6107603027) (lf 6107603027)) (lf 3195157)) (node (node (lf 1187975) (lf 125355869110316) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 138003608600588) (lf 132504104607919) (lf 132504104607919)) (node (lf 1585320401054597152) (lf 765688909446594572) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3391829)) (node (node (lf 47832446984211) (lf 12885770304) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115691372703) (lf 16845832224) (lf 106115691372703) (lf 106115691372703)) (node (lf 1630363545429098538) (lf 738675003700281370) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1105944)) (node (node (lf 14966579351) (lf 1080963973643976758) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 134703329247300) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007253) (lf 972868785957175334) (lf 2007253) (lf 2007253)) (lf 1008922873824018516))) (node (node (node (lf 11074183301) (lf 105563585773596) (lf 11074183301) (lf 11074183301)) (node (lf 24741897609229) (lf 1103458883646619656) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330671253) (lf 999890385868472328) (lf 121510330671253) (lf 121510330671253)) (lf 3244321)) (node (node (lf 2214731789) (lf 8486367059599694495788) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 1103489670777962516) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789603) (lf 999881590580625428) (lf 15369789603) (lf 15369789603)) (lf 3408225)) (node (node (lf 18143619751945) (lf 14227947604) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953518256) (lf 1103489671851704356) (lf 12953518256) (lf 12953518256)) (node (lf 61030076833871) (lf 12348882976) (lf 61030076833871) (lf 61030076833871)) (lf 11543085067)) (node (node (lf 3422855203) (lf 126450683035706) (lf 3422855203) (lf 3422855203)) (node (lf 99740291179273090748661770) (lf 1130522266477199422) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1693419988264484952) (lf 7969903263730184568880) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1026906483658555416))) (node (node (node (lf 9739988966106397196292) (lf 918820090991296540) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1062946280693858444) (lf 1130507969201946632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53332287348761) (lf 122054918340616) (lf 53332287348761) (lf 53332287348761)) (lf 3309873)) (node (node (lf 3422740499) (lf 8855473077860397006892) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 1130500273559961622) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1892455) (lf 7453367392674450538516) (lf 1892455) (lf 1892455)) (lf 3506539)) (node (node (lf 87421711769747) (lf 125359358771296) (lf 87421711769747) (lf 87421711769747)) (node (lf 55530505150531) (lf 138001058676774) (lf 55530505150531) (lf 55530505150531)) (node (lf 1657386792662138960) (lf 891813892295540772) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 14227767307)) (node (node (lf 125905692565637) (lf 1116998268757917760) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793849485) (lf 138002265931850) (lf 121509793849485) (lf 121509793849485)) (node (lf 210014640652350) (lf 107764488405060) (lf 210014640652350) (lf 210014640652350)) (lf 15435874328))))) (node (node (node (node (node (lf 155653) (lf 864791188308672536) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 8855446067257749012544) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062962225558880396) (lf 16442523728) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3219847) (lf 111063023288394) (lf 3219847) (lf 3219847))) (node (node (lf 352267) (lf 8412580074508629049372) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 137997836746760) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769369) (lf 6124985642184786214924) (lf 66526963769369) (lf 66526963769369)) (lf 3522871)) (node (node (lf 14161191059) (lf 112162400469046) (lf 14161191059) (lf 14161191059)) (node (lf 136352328261814) (lf 1130514567211335702) (lf 136352328261814) (lf 136352328261814)) (node (lf 108203214782563847118798886) (lf 693636812966674454) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3441009)) (node (node (lf 86871821664394) (lf 126459138850916) (lf 86871821664394) (lf 86871821664394)) (node (lf 11953940561512599404548) (lf 137999850012710) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132507124990128) (lf 999917875538624548) (lf 132507124990128) (lf 132507124990128)) (lf 15033171979))) (node (node (node (lf 1335431) (lf 1080976068271767576) (lf 1335431) (lf 1335431)) (node (lf 2617548809) (lf 1080980466318360660) (lf 2617548809) (lf 2617548809)) (node (lf 16040845519) (lf 5534689829625983565832) (lf 16040845519) (lf 16040845519)) (node (lf 3195149) (lf 972888577166475338) (lf 3195149) (lf 3195149))) (node (node (lf 112710479093893) (lf 1035913683316555804) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040583343) (lf 134702523580428) (lf 16040583343) (lf 16040583343)) (node (lf 1008927826794610844) (lf 675616916899020812) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3342663)) (node (node (lf 85771907383428) (lf 15435874362) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356244535) (lf 1130514567479771162) (lf 35738356244535) (lf 35738356244535)) (node (lf 66527500755045) (lf 101165136936982) (lf 66527500755045) (lf 66527500755045)) (lf 3416479)) (node (node (lf 1302559) (lf 1080963973643714614) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 1130507971886301232) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023635) (lf 101166210678822) (lf 2023635) (lf 2023635)) (lf 112159514787898))) (node (node (node (lf 4630618117) (lf 1117015860944044056) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 1026943867054456922) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 116562394103954) (lf 972852292208558088) (lf 116562394103954) (lf 116562394103954)) (lf 3227927)) (node (node (lf 1433739) (lf 819749694074175532) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 1130485979774369812) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101313240) (lf 101164465651724) (lf 15101313240) (lf 15101313240)) (lf 3408215)) (node (node (lf 819742003734659206) (lf 123158993305676) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015575691422) (lf 16844980256) (lf 105015575691422) (lf 105015575691422)) (node (lf 16175177901) (lf 999917874867535898) (lf 16175177901) (lf 16175177901)) (lf 9060433944)) (node (node (lf 35736342732825) (lf 1026926274868150330) (lf 35736342732825) (lf 35736342732825)) (node (lf 14497136836) (lf 16845832272) (lf 14497136836) (lf 14497136836)) (node (lf 8121147447) (lf 101166479114282) (lf 8121147447) (lf 8121147447)) (lf 131950724382810))) (node (node (node (lf 73735) (lf 123155772080156) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1130488177992351752) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834291348) (lf 855785093397463048) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260711)) (node (node (lf 3288604689) (lf 954857684774584364) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 137998642053140) (lf 105015777091735) (lf 105015777091735)) (node (lf 57731139018789) (lf 101165002129428) (lf 57731139018789) (lf 57731139018789)) (lf 3391845)) (node (node (lf 10330573015638421454856) (lf 15301640278) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 13356277955) (lf 137999715794980) (lf 13356277955) (lf 13356277955)) (node (lf 131957436235982) (lf 14899019808) (lf 131957436235982) (lf 131957436235982)) (lf 1080958477897957420)) (node (node (lf 12013838499) (lf 1080990361923141690) (lf 12013838499) (lf 12013838499)) (node (lf 927853687049044106) (lf 1130534361105285182) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905708437720) (lf 8781623053369664536624) (lf 136905708437720) (lf 136905708437720)) (lf 94564040146968)))) (node (node (node (node (lf 155659) (lf 123151745237016) (lf 155659) (lf 155659)) (node (lf 6912598055) (lf 1080969471202246720) (lf 6912598055) (lf 6912598055)) (node (lf 1695823) (lf 134704670769240) (lf 1695823) (lf 1695823)) (node (lf 3350935) (lf 130854232637520) (lf 3350935) (lf 3350935))) (node (node (lf 1400971) (lf 9150449837458353291292) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 137997836943368) (lf 4228243495) (lf 4228243495)) (node (lf 136354476007636) (lf 7010429357724455305228) (lf 136354476007636) (lf 136354476007636)) (lf 3350935)) (node (node (lf 12013756563) (lf 123157516910646) (lf 12013756563) (lf 12013756563)) (node (lf 4228341811) (lf 137998776467478) (lf 4228341811) (lf 4228341811)) (node (lf 127008828350631) (lf 122055857274902) (lf 127008828350631) (lf 127008828350631)) (lf 3391859)) (node (node (lf 2214830107) (lf 15435907174) (lf 2214830107) (lf 2214830107)) (node (lf 117111747289283) (lf 1130534359494672422) (lf 117111747289283) (lf 117111747289283)) (node (lf 974947) (lf 765703203097755686) (lf 974947) (lf 974947)) (lf 15435874315))) (node (node (node (lf 1597579) (lf 1026937269984591896) (lf 1597579) (lf 1597579)) (node (lf 7046750217) (lf 8855446078252865290324) (lf 7046750217) (lf 7046750217)) (node (lf 12396644407632502292496) (lf 7969660047360073564168) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3326221) (lf 1071975465952673872) (lf 3326221) (lf 3326221))) (node (node (lf 7526974222789667537028) (lf 11543199788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7583703087) (lf 1130511268005314572) (lf 7583703087) (lf 7583703087)) (node (lf 123160269275294) (lf 972854491231813644) (lf 123160269275294) (lf 123160269275294)) (lf 3490125)) (node (node (lf 954848892909928580) (lf 112163071557696) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4362592311) (lf 1130534358689366042) (lf 4362592311) (lf 4362592311)) (node (lf 8121032807) (lf 999907978994302998) (lf 8121032807) (lf 8121032807)) (lf 3441023)) (node (node (lf 2080595991) (lf 8486367065097252634678) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 1103500667773452336) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056371) (lf 999907980068044838) (lf 2056371) (lf 2056371)) (lf 125351036928007))) (node (node (node (lf 9463472261) (lf 94568469331996) (lf 9463472261) (lf 9463472261)) (node (lf 95669055742090) (lf 8855473108646722584676) (lf 95669055742090) (lf 95669055742090)) (node (lf 1531272257522515988) (lf 6493992579054663139336) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3522841)) (node (node (lf 1695879) (lf 819749697295401004) (lf 1695879) (lf 1695879)) (node (lf 1080969475564863632) (lf 1103472078591655956) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 7181475939) (lf 999910177346502668) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 819742003734659206) (lf 131955086458956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738356162593) (lf 138004682096672) (lf 35738356162593) (lf 35738356162593)) (node (lf 1957999) (lf 101166210138144) (lf 1957999) (lf 1957999)) (lf 774704907143184412)) (node (node (lf 53330676293657) (lf 1116998268757737530) (lf 53330676293657) (lf 53330676293657)) (node (lf 14497120392) (lf 16443179112) (lf 14497120392) (lf 14497120392)) (node (lf 7986798647) (lf 122057200042026) (lf 7986798647) (lf 7986798647)) (lf 1080987064931844192))) (node (node (node (lf 1122439) (lf 131951865233436) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1103473177297993736) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104419557713788950) (lf 882780300735184904) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3195179)) (node (node (lf 11879456909) (lf 1035922479141011500) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669463) (lf 1130534358286712852) (lf 135802102669463) (lf 135802102669463)) (node (lf 125909316706469) (lf 999889287162134548) (lf 125909316706469) (lf 125909316706469)) (lf 3359079)) (node (node (lf 50031738724379) (lf 16643981398) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 134701181108260) (lf 13624729795) (lf 13624729795)) (node (lf 1080995317645164718) (lf 999890387747520548) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1105978)) (node (node (lf 15235080355) (lf 8855355995265201438784) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 1130534361507938372) (lf 1679437) (lf 1679437)) (node (lf 2056429) (lf 104465953325118) (lf 2056429) (lf 2056429)) (lf 12885426200)))) (node (node (node (node (lf 548899) (lf 105558888153112) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 8486529206778466173004) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 138004683014254) (lf 5302214727) (lf 5302214727)) (node (lf 3547567) (lf 14899675240) (lf 3547567) (lf 3547567))) (node (node (lf 80999653353768227677749252) (lf 954848888681562140) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 1130485979237498892) (lf 11879702695) (lf 11879702695)) (node (lf 1558295504352788506) (lf 666609716033650700) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195205)) (node (node (lf 46730922074131) (lf 131953610063926) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576050203) (lf 1130494776270176282) (lf 34638576050203) (lf 34638576050203)) (node (lf 135805189808295) (lf 738672809240461334) (lf 135805189808295) (lf 135805189808295)) (lf 3408249)) (node (node (lf 2214830093) (lf 136355548954736) (lf 2214830093) (lf 2214830093)) (node (lf 15369609413) (lf 1130512369530224682) (lf 15369609413) (lf 15369609413)) (node (lf 1666396739890462770) (lf 8781442903887011250214) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 16644104312))) (node (node (node (lf 7158066364012550996100) (lf 123151745466392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832137) (lf 8855473099850629562452) (lf 7046832137) (lf 7046832137)) (node (lf 12396716473473078755344) (lf 6051207670890045292552) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3260687) (lf 130856782774376) (lf 3260687) (lf 3260687))) (node (node (lf 647215) (lf 11543429164) (lf 647215) (lf 647215)) (node (lf 91882494649641645491191824) (lf 134699570298892) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53332287299617) (lf 828753600296828940) (lf 53332287299617) (lf 53332287299617)) (lf 3260753)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 138000118136864) (lf 4228309023) (lf 4228309023)) (node (lf 8121098345) (lf 972859989864153110) (lf 8121098345) (lf 8121098345)) (lf 9328607239)) (node (node (lf 12819095707) (lf 1080963973643943990) (lf 12819095707) (lf 12819095707)) (node (lf 13893165251) (lf 1130534360165761072) (lf 13893165251) (lf 13893165251)) (node (lf 9224480056518695862450) (lf 122056931409958) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 9329000506))) (node (node (node (lf 10000375941) (lf 774704903854850076) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 1117019159479009382) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307530389) (lf 738665112659066888) (lf 119311307530389) (lf 119311307530389)) (lf 3293467)) (node (node (lf 7600842271574581133446) (lf 1035922479140782124) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 1130500273425743892) (lf 12282388643) (lf 12282388643)) (node (lf 6913024035) (lf 828744804740546580) (lf 6913024035) (lf 6913024035)) (lf 3490139)) (node (node (lf 18143619768329) (lf 123159530176596) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115624272048) (lf 134702523777060) (lf 106115624272048) (lf 106115624272048)) (node (lf 7584211047) (lf 104465953177632) (lf 7584211047) (lf 7584211047)) (lf 85769020735495)) (node (node (lf 87046201075363972919787536) (lf 116554004594746) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979639883) (lf 1130512370872401982) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 1071957878195994672) (lf 16577781943) (lf 16577781943)) (lf 10469212184))) (node (node (node (lf 1122313) (lf 7527091322972686172188) (lf 1122313) (lf 1122313)) (node (lf 1062946280693907620) (lf 1130500272620437512) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882133) (lf 74773770665992) (lf 66526426882133) (lf 66526426882133)) (lf 3326251)) (node (node (lf 1543675923) (lf 1116987273641672748) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 1130493676490096662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1099004218327990436) (lf 972878684514615316) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391851)) (node (node (lf 85232590831888008332066826) (lf 868442) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 1103478676869480486) (lf 15235375299) (lf 15235375299)) (node (lf 62129856913457) (lf 792723701350400036) (lf 62129856913457) (lf 62129856913457)) (lf 13690830855)) (node (node (lf 1351717) (lf 1008911876090413120) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 134703462809670) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941725) (lf 909834889216999492) (lf 1941725) (lf 1941725)) (lf 737304)))) (node (node (node (node (lf 1204357) (lf 1080969471201902616) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 9150621000632472748108) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972619) (lf 6124949611188743929864) (lf 14966972619) (lf 14966972619)) (node (lf 3227913) (lf 999917877820325958) (lf 3227913) (lf 3227913))) (node (node (lf 95118293082253) (lf 1035913683048022044) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 1103472078054785036) (lf 12819226795) (lf 12819226795)) (node (lf 15101304989) (lf 8781316788803793485836) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 10182728842672787832836) (lf 704570) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 532525) (lf 138001058578458) (lf 532525) (lf 532525)) (node (lf 1108012517094375590) (lf 747680008495218710) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3506553)) (node (node (lf 120956816408724) (lf 1008906378532044854) (lf 120956816408724) (lf 120956816408724)) (node (lf 15369543813) (lf 138000118644778) (lf 15369543813) (lf 15369543813)) (node (lf 2007251) (lf 909828290939273254) (lf 2007251) (lf 2007251)) (lf 100064886997046))) (node (node (node (lf 2483101701) (lf 1026943867054456856) (lf 2483101701) (lf 2483101701)) (node (lf 58827026571307) (lf 1026943867054456918) (lf 58827026571307) (lf 58827026571307)) (node (lf 6107619411) (lf 999881589775319048) (lf 6107619411) (lf 6107619411)) (lf 3227925)) (node (node (lf 1302673) (lf 126455380754476) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 134699570495500) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025212121) (lf 792710507210866700) (lf 123710025212121) (lf 123710025212121)) (lf 3424597)) (node (node (lf 84022336846697872777953286) (lf 131954281152576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935550638) (lf 138001460477984) (lf 105565935550638) (lf 105565935550638)) (node (lf 1630363545428901930) (lf 972862187813208090) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 196619)) (node (node (lf 14966841503) (lf 1035927976967716918) (lf 14966841503) (lf 14966841503)) (node (lf 14564253893) (lf 134703463465030) (lf 14564253893) (lf 14564253893)) (node (lf 2023543) (lf 122056931606566) (lf 2023543) (lf 2023543)) (lf 123154362794070))) (node (node (node (lf 13221666949) (lf 112160655638556) (lf 13221666949) (lf 13221666949)) (node (lf 3020251149) (lf 1130480481410842632) (lf 3020251149) (lf 3020251149)) (node (lf 9003002018649834406084) (lf 747672311913824264) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277089)) (node (node (lf 5435957261) (lf 864785693569187884) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 1130511268542185492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007363) (lf 675621314945531924) (lf 15504007363) (lf 15504007363)) (lf 3440993)) (node (node (lf 48930482233365) (lf 131955623329876) (lf 48930482233365) (lf 48930482233365)) (node (lf 1597507) (lf 1130511269615927332) (lf 1597507) (lf 1597507)) (node (lf 7449960527) (lf 107759119400992) (lf 7449960527) (lf 7449960527)) (lf 11543863340)) (node (node (lf 2886000675) (lf 7114276922) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385855918090) (lf 138003609010238) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 206716307161192) (lf 972874282441506864) (lf 206716307161192) (lf 206716307161192)) (lf 1035913683047514136))) (node (node (node (lf 79174032212100) (lf 85767947239452) (lf 79174032212100) (lf 79174032212100)) (node (lf 1433647) (lf 1103489669972656136) (lf 1433647) (lf 1433647)) (node (lf 66526426882073) (lf 5534689831825006821388) (lf 66526426882073) (lf 66526426882073)) (lf 3326257)) (node (node (lf 5570224147) (lf 1080958476085968940) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 134702523662358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 61029942616135) (lf 882786896194338836) (lf 61029942616135) (lf 61029942616135)) (lf 3539307)) (node (node (lf 711654513434574986) (lf 126458870415456) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042021443) (lf 1130507971215212582) (lf 55531042021443) (lf 55531042021443)) (node (lf 1657386792662138928) (lf 122058140057636) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 14228217940)) (node (node (lf 94569074278532) (lf 105560230543424) (lf 94569074278532) (lf 94569074278532)) (node (lf 130305886871693) (lf 138003609108554) (lf 130305886871693) (lf 130305886871693)) (node (lf 25636552766) (lf 122059079745606) (lf 25636552766) (lf 25636552766)) (lf 868376))))) (node (node (node (node (node (lf 286725) (lf 105557411708952) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 8486529200181396406336) (lf 125355869642884) (lf 125355869642884)) (node (lf 1062970472097464460) (lf 16845176912) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 3227907) (lf 118759604551760) (lf 3227907) (lf 3227907))) (node (node (lf 614411) (lf 8486367050803601473564) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1130522262853320712) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 6272559594774731063308) (lf 15101272277) (lf 15101272277)) (lf 3244351)) (node (node (lf 10403111059) (lf 116560447045686) (lf 10403111059) (lf 10403111059)) (node (lf 16644513974) (lf 137998776270870) (lf 16644513974) (lf 16644513974)) (node (lf 108203214782563847118569510) (lf 738672804677025814) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457393)) (node (node (lf 1286173) (lf 15301689444) (lf 1286173) (lf 1286173)) (node (lf 13758931139) (lf 138003608813606) (lf 13758931139) (lf 13758931139)) (node (lf 132507124990128) (lf 972867686445547556) (lf 132507124990128) (lf 132507124990128)) (lf 15301927012))) (node (node (node (lf 1597575) (lf 1117004865827602456) (lf 1597575) (lf 1597575)) (node (lf 7046750245) (lf 1117009263874195540) (lf 7046750245) (lf 7046750245)) (node (lf 1071978770998051014) (lf 666607513789169672) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3244301) (lf 122059347525706) (lf 3244301) (lf 3244301))) (node (node (lf 112711552835717) (lf 8855473069064303984668) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 138001058463756) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15034212558) (lf 6051225687487578062860) (lf 15034212558) (lf 15034212558)) (lf 3162443)) (node (node (lf 954848892909928580) (lf 868410) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244527) (lf 137999044706330) (lf 35738356244527) (lf 35738356244527)) (node (lf 7047274597) (lf 7453367393773962166294) (lf 7047274597) (lf 7047274597)) (lf 3359103)) (node (node (lf 2214846491) (lf 1116992771199549494) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 1130512369932877872) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023603) (lf 1071957877524906022) (lf 2023603) (lf 2023603)) (lf 9060433978))) (node (node (node (lf 2483200005) (lf 126450951569432) (lf 2483200005) (lf 2483200005)) (node (lf 90068884532267570048622602) (lf 126450951569498) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1744981) (lf 122054917750792) (lf 1744981) (lf 1744981)) (lf 3277079)) (node (node (lf 1695883) (lf 7527091331768779194412) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880044) (lf 1130488178797658132) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101296856) (lf 101164465848332) (lf 15101296856) (lf 15101296856)) (lf 3424599)) (node (node (lf 86871553228934) (lf 125358016593996) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 16846143520) (lf 1581121) (lf 1581121)) (node (lf 15906676941) (lf 972867685371379744) (lf 15906676941) (lf 15906676941)) (lf 125351036649483)) (node (node (lf 53328528777241) (lf 1035933474257109050) (lf 53328528777241) (lf 53328528777241)) (node (lf 118760544960648) (lf 134704671424600) (lf 118760544960648) (lf 118760544960648)) (node (lf 974951) (lf 882798990822244394) (lf 974951) (lf 974951)) (lf 1026943869403299936))) (node (node (node (lf 188423) (lf 125354795368476) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 137997836353544) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 972878683709308936) (lf 48934106488855) (lf 48934106488855)) (lf 3309863)) (node (node (lf 5436088337) (lf 8265096202707324796972) (lf 5436088337) (lf 5436088337)) (node (lf 135802505339063) (lf 138003608666132) (lf 135802505339063) (lf 135802505339063)) (node (lf 1603338648727339076) (lf 972858889278324756) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3424613)) (node (node (lf 1269787) (lf 15435874390) (lf 1269787) (lf 1269787)) (node (lf 13624713411) (lf 1103500666968145956) (lf 13624713411) (lf 13624713411)) (node (lf 131957436235950) (lf 6494001601647080685604) (lf 131957436235950) (lf 131957436235950)) (lf 1116987274916986924)) (node (node (lf 15235063971) (lf 131948912394298) (lf 15235063971) (lf 15235063971)) (node (lf 113263389532298) (lf 1130512371275055172) (lf 113263389532298) (lf 113263389532298)) (node (lf 136905708437688) (lf 122057602695216) (lf 136905708437688) (lf 136905708437688)) (lf 94565113888792)))) (node (node (node (node (lf 548875) (lf 7114014744) (lf 548875) (lf 548875)) (node (lf 6912663591) (lf 954875278302806092) (lf 6912663591) (lf 6912663591)) (node (lf 5436465227) (lf 1130534362850115672) (lf 5436465227) (lf 5436465227)) (node (lf 3449251) (lf 122060287705176) (lf 3449251) (lf 3449251))) (node (node (lf 1663115) (lf 8412634117704157593628) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 1130534357481406472) (lf 7449468967) (lf 7449468967)) (node (lf 190221619183690) (lf 7231790286609372577804) (lf 190221619183690) (lf 190221619183690)) (lf 3506497)) (node (node (lf 14161240211) (lf 125356540198966) (lf 14161240211) (lf 14161240211)) (node (lf 4228341803) (lf 1130534358420930582) (lf 4228341803) (lf 4228341803)) (node (lf 135805726941383) (lf 82470351667222) (lf 135805726941383) (lf 135805726941383)) (lf 3424627)) (node (node (lf 15944730714125) (lf 131956831289446) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 1130500274902138922) (lf 125907840311491) (lf 125907840311491)) (node (lf 974931) (lf 828759099599880230) (lf 974931) (lf 974931)) (lf 1106026))) (node (node (node (lf 1335443) (lf 1035944469373550616) (lf 1335443) (lf 1335443)) (node (lf 3288637449) (lf 9150593983432754987092) (lf 3288637449) (lf 3288637449)) (node (lf 12396716465226540220432) (lf 999880490263674888) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3162383) (lf 14899019856) (lf 3162383) (lf 3162383))) (node (node (lf 7527046280383705464964) (lf 105564659515436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4362477613) (lf 1130512367516958732) (lf 4362477613) (lf 4362477613)) (node (lf 123160269275294) (lf 828752500785184780) (lf 123160269275294) (lf 123160269275294)) (lf 3178833)) (node (node (lf 116558702747780) (lf 116561118134336) (lf 116558702747780) (lf 116558702747780)) (node (lf 4228341815) (lf 134701180551200) (lf 4228341815) (lf 4228341815)) (node (lf 66528037642341) (lf 909809593470238742) (lf 66528037642341) (lf 66528037642341)) (lf 3473791)) (node (node (lf 4228112411) (lf 864791191127326774) (lf 4228112411) (lf 4228112411)) (node (lf 12027664488512300269574) (lf 138003608895536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1859795) (lf 7969903258232626429990) (lf 1859795) (lf 1859795)) (lf 126452897726522))) (node (node (node (lf 10000343173) (lf 6715389547731715719196) (lf 10000343173) (lf 10000343173)) (node (lf 94569476931722) (lf 9150621013826612281444) (lf 94569476931722) (lf 94569476931722)) (node (lf 1531272257522401300) (lf 828752500516749320) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3195163)) (node (node (lf 1433759) (lf 8855256905078282829868) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 1130493676355878932) (lf 3959873587) (lf 3959873587)) (node (lf 6778806307) (lf 999917873928011788) (lf 6778806307) (lf 6778806307)) (lf 3391835)) (node (node (lf 18143619768341) (lf 136353133035596) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362477601) (lf 1130494776941264932) (lf 4362477601) (lf 4362477601)) (node (lf 62129856929895) (lf 972868784883023904) (lf 62129856929895) (lf 62129856929895)) (lf 10470088732)) (node (node (lf 87045020344130017658339344) (lf 1026932871938015290) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 16845832296) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 855785096081817648) (lf 7986667575) (lf 7986667575)) (lf 1117015861950873696))) (node (node (node (lf 1237127) (lf 136349911810076) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 1130494775062216712) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104419557713690646) (lf 999907978054778888) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3244331)) (node (node (lf 11879456905) (lf 94565114232876) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 1130488178931875862) (lf 105015642841255) (lf 105015642841255)) (node (lf 130307497435301) (lf 828753600833699860) (lf 130307497435301) (lf 130307497435301)) (lf 3408231)) (node (node (lf 50031738740763) (lf 15033172058) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 137999715991588) (lf 14161600707) (lf 14161600707)) (node (lf 131407076245678) (lf 747687705076613156) (lf 131407076245678) (lf 131407076245678)) (lf 475147)) (node (node (lf 12013887651) (lf 954868679890862144) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 1130514570432561222) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056413) (lf 972881985465417790) (lf 2056413) (lf 2056413)) (lf 13690830872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026926274868150296) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 8855464088253328293964) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731147) (lf 134706147213416) (lf 7449731147) (lf 7449731147)) (node (lf 3383707) (lf 130856783380590) (lf 3383707) (lf 3383707))) (node (node (lf 81000833945388945089052676) (lf 954848888949997596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 1130488178260787212) (lf 12819243183) (lf 12819243183)) (node (lf 1558295504352788506) (lf 7969660049559096819724) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227973)) (node (node (lf 46731190509587) (lf 12885426234) (lf 46731190509587) (lf 46731190509587)) (node (lf 532539) (lf 1130496975293464602) (lf 532539) (lf 532539)) (node (lf 1108016365720846534) (lf 828753600967917590) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424633)) (node (node (lf 86322065875085) (lf 864791188308705334) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758931077) (lf 1130514568553513002) (lf 13758931077) (lf 13758931077)) (node (lf 2023669) (lf 855785095410728998) (lf 2023669) (lf 2023669)) (lf 16643981323))) (node (node (node (lf 1089541) (lf 7114244120) (lf 1089541) (lf 1089541)) (node (lf 1333122667527847972) (lf 1080980466318524500) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1728595) (lf 828744803935240200) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 81605370723245044590002182) (lf 11543461932) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 137998105182220) (lf 106114751783085) (lf 106114751783085)) (node (lf 193520556769360) (lf 999890386136907788) (lf 193520556769360) (lf 193520556769360)) (lf 3342673)) (node (node (lf 47830836387863) (lf 125357211287616) (lf 47830836387863) (lf 47830836387863)) (node (lf 96111964126363120197550110) (lf 138000520839200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61030076604459) (lf 122055857864726) (lf 61030076604459) (lf 61030076604459)) (lf 136348502523915)) (node (node (lf 14966579355) (lf 1035927976699183158) (lf 14966579355) (lf 14966579355)) (node (lf 15503777987) (lf 134702926594110) (lf 15503777987) (lf 15503777987)) (node (lf 2040053) (lf 91266445082662) (lf 2040053) (lf 2040053)) (lf 112159514902604))) (node (node (node (lf 11074117765) (lf 100066027552796) (lf 11074117765) (lf 11074117765)) (node (lf 3288703019) (lf 9150666050922397696102) (lf 3288703019) (lf 3288703019)) (node (lf 117112149942421) (lf 6494001586253917896712) (lf 117112149942421) (lf 117112149942421)) (lf 3178785)) (node (node (lf 1187857) (lf 94565114003500) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 134702523645972) (lf 12282388627) (lf 12282388627)) (node (lf 15504023779) (lf 675621313334919188) (lf 15504023779) (lf 15504023779)) (lf 3318163)) (node (node (lf 48930482233367) (lf 125358553464916) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953567416) (lf 138001058660388) (lf 12953567416) (lf 12953567416)) (node (lf 7584211023) (lf 118759604551712) (lf 7584211023) (lf 7584211023)) (lf 85771235967004)) (node (node (lf 1335331) (lf 1008922871206674490) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 1130514569895690302) (lf 58829979607107) (lf 58829979607107)) (node (lf 136356019617974) (lf 7969876242132420296752) (lf 136356019617974) (lf 136356019617974)) (lf 918820090991050776))) (node (node (node (lf 1677795333) (lf 8486322014807327686684) (lf 1677795333) (lf 1677795333)) (node (lf 1062946280693907596) (lf 134702523547656) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106603545) (lf 999917873659576328) (lf 48934106603545) (lf 48934106603545)) (lf 3522861)) (node (node (lf 1812111379) (lf 8486511174787770613804) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 1130494776001740822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003074083391570215076) (lf 122058139926548) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3441003)) (node (node (lf 85232590957989897477251082) (lf 16107044954) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 1130500274633703462) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856716849) (lf 855785095276511268) (lf 62129856716849) (lf 62129856716849)) (lf 13690830859)) (node (node (lf 6778363941) (lf 1026926274868330560) (lf 6778363941) (lf 6778363941)) (node (lf 1495239061920104460) (lf 138001997692998) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 137455329968348) (lf 107764488208452) (lf 137455329968348) (lf 137455329968348)) (lf 15033171992)))) (node (node (node (node (lf 1335429) (lf 1116998268757737496) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 9150666036628746534988) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714443) (lf 6493884492663606050824) (lf 16040714443) (lf 16040714443)) (node (lf 3260681) (lf 122059079090246) (lf 3260681) (lf 3260681))) (node (node (lf 112710479126669) (lf 8412724189696705167388) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 1130493675819008012) (lf 16040452267) (lf 16040452267)) (node (lf 14832804045) (lf 7231799293808627335180) (lf 14832804045) (lf 14832804045)) (lf 3211591)) (node (node (lf 83418980732527781374738436) (lf 737338) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 532509) (lf 1130507970409906202) (lf 532509) (lf 532509)) (node (lf 1108016365720617126) (lf 999895884366217238) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539321)) (node (node (lf 120956816408716) (lf 1026920777309962294) (lf 120956816408716) (lf 120956816408716)) (node (lf 125908377247941) (lf 1130534359763107882) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007219) (lf 101166210482214) (lf 2007219) (lf 2007219)) (lf 1008906381149601846))) (node (node (node (lf 4630585349) (lf 1035951066443415576) (lf 4630585349) (lf 4630585349)) (node (lf 58827831877675) (lf 123152416637014) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151123) (lf 675614717875765256) (lf 5839151123) (lf 5839151123)) (lf 3277077)) (node (node (lf 1433745) (lf 11543593004) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 1103512759985618956) (lf 132504104607917) (lf 132504104607917)) (node (lf 123709958095064) (lf 855785093665898508) (lf 123709958095064) (lf 123709958095064)) (lf 3490133)) (node (node (lf 84023517438318590189256710) (lf 136352327729216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565935550622) (lf 134703328296992) (lf 105565935550622) (lf 105565935550622)) (node (lf 1630361895557480490) (lf 828753601236353050) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1138712)) (node (node (lf 999903581552459926) (lf 8855473083357955145782) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13356277897) (lf 138001998348358) (lf 13356277897) (lf 13356277897)) (node (lf 991351) (lf 1071978768245833766) (lf 991351) (lf 991351)) (lf 136348502523990))) (node (node (node (lf 13221798021) (lf 116558702215196) (lf 13221798021) (lf 13221798021)) (node (lf 3288703013) (lf 1103463281693196296) (lf 3288703013) (lf 3288703013)) (node (lf 9003002018649834406036) (lf 828759097586614280) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3326241)) (node (node (lf 2214731785) (lf 8486421102795223040044) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578646) (lf 1130512368053829652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15504007331) (lf 6051225691885624573972) (lf 15504007331) (lf 15504007331)) (lf 3490145)) (node (node (lf 48929945329673) (lf 136353669906516) (lf 48929945329673) (lf 48929945329673)) (node (lf 4765294659) (lf 1130512369127571492) (lf 4765294659) (lf 4765294659)) (node (lf 7449927759) (lf 122059078811680) (lf 7449927759) (lf 7449927759)) (lf 94561892663303)) (node (node (lf 3422904355) (lf 131948912263226) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385788735498) (lf 134702925938750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 206716307161176) (lf 96764003221552) (lf 206716307161176) (lf 206716307161176)) (lf 1080949679992307736))) (node (node (node (lf 1138699) (lf 1026906483658801180) (lf 1138699) (lf 1138699)) (node (lf 3288719403) (lf 1130512367248523272) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 5682263784414951669772) (lf 66526963769429) (lf 66526963769429)) (lf 3277107)) (node (node (lf 10134659219) (lf 1116987273641803820) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 138001058545686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029942616103) (lf 909808493958610964) (lf 61029942616103) (lf 61029942616103)) (lf 3285391)) (node (node (lf 711654513434574986) (lf 15033253984) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042086981) (lf 1130511269750145062) (lf 55531042086981) (lf 55531042086981)) (node (lf 1657386792259289136) (lf 101166076461092) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 1106006)) (node (node (lf 125355869642914) (lf 1080969471202115648) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886822541) (lf 138002266128458) (lf 130305886822541) (lf 130305886822541)) (node (lf 3162371) (lf 108864000032838) (lf 3162371) (lf 3162371)) (lf 16107044888))))) (node (node (node (node (node (lf 548869) (lf 112155286781976) (lf 548869) (lf 548869)) (node (lf 1368103) (lf 1035933474525855808) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 138004682096720) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3252619) (lf 14899675216) (lf 3252619) (lf 3252619))) (node (node (lf 1155211) (lf 864776897476165660) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 138003608567816) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 6493920523659648335884) (lf 16711885013) (lf 16711885013)) (lf 3277119)) (node (node (lf 12013723795) (lf 12214517814) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 138003608682518) (lf 136352328261814) (lf 136352328261814)) (node (lf 131407143526599) (lf 101165136347158) (lf 131407143526599) (lf 131407143526599)) (lf 3482023)) (node (node (lf 18143888236565) (lf 131956697071716) (lf 18143888236565) (lf 18143888236565)) (node (lf 14295802051) (lf 134701315325990) (lf 14295802051) (lf 14295802051)) (node (lf 16175186096) (lf 122056797388836) (lf 16175186096) (lf 16175186096)) (lf 15301640203))) (node (node (node (lf 1204363) (lf 116554004594712) (lf 1204363) (lf 1204363)) (node (lf 3288653833) (lf 8412724220483030745172) (lf 3288653833) (lf 3288653833)) (node (lf 62128917192781) (lf 828743704423596040) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260685) (lf 122060286918736) (lf 3260685) (lf 3260685))) (node (node (lf 112711552966797) (lf 1080949679992946716) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 1130507969470382092) (lf 1450033) (lf 1450033)) (node (lf 123160269275294) (lf 7969687071156861091852) (lf 123160269275294) (lf 123160269275294)) (lf 3195211)) (node (node (lf 116558702747794) (lf 16107044922) (lf 116558702747794) (lf 116558702747794)) (node (lf 4362592315) (lf 138003608715290) (lf 4362592315) (lf 4362592315)) (node (lf 66528037642343) (lf 882787995705966614) (lf 66528037642343) (lf 66528037642343)) (lf 3383707)) (node (node (lf 2214846487) (lf 864791190053584950) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 1130514568956166192) (lf 1630279) (lf 1630279)) (node (lf 2056419) (lf 7969849215037097885734) (lf 2056419) (lf 2056419)) (lf 9328869434))) (node (node (node (lf 4630683653) (lf 131948912394264) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267569981440010) (lf 1080990361923141722) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48933972254741) (lf 74773770272776) (lf 48933972254741) (lf 48933972254741)) (lf 3293463)) (node (node (lf 1302663) (lf 8264961094718503436332) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 134700106776596) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1859683) (lf 7969876222341210996748) (lf 1859683) (lf 1859683)) (lf 3490135)) (node (node (lf 100065692762246) (lf 126457528238156) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362592305) (lf 16442523680) (lf 4362592305) (lf 4362592305)) (node (lf 15906676909) (lf 122056796831776) (lf 15906676909) (lf 15906676909)) (lf 131950455947288)) (node (node (lf 53330676293661) (lf 105560230330426) (lf 53330676293661) (lf 53330676293661)) (node (lf 13289160840) (lf 16443490488) (lf 13289160840) (lf 13289160840)) (node (lf 974935) (lf 999917875941277738) (lf 974935) (lf 974935)) (lf 1035951068658057312))) (node (node (node (lf 319495) (lf 126454307012636) (lf 319495) (lf 319495)) (node (lf 130304007577771) (lf 1103472077786349576) (lf 130304007577771) (lf 130304007577771)) (node (lf 47834326425623) (lf 122058139828232) (lf 47834326425623) (lf 47834326425623)) (lf 3457321)) (node (node (lf 5436219409) (lf 8486457131592242069548) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 134700107366420) (lf 101717107859607) (lf 101717107859607)) (node (lf 1603338648727339044) (lf 122055723057172) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3457381)) (node (node (lf 32437539397651) (lf 868438) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161584323) (lf 1130522264732368932) (lf 14161584323) (lf 14161584323)) (node (lf 1080995317645164718) (lf 828753601907441700) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 12214255623)) (node (node (lf 11476983971) (lf 8486421113790339317824) (lf 11476983971) (lf 11476983971)) (node (lf 112163810721930) (lf 138003609059396) (lf 112163810721930) (lf 112163810721930)) (node (lf 1121531563521802424) (lf 891817192172601406) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 12214255640)))) (node (node (node (node (lf 286739) (lf 131948912001048) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 8855392030659290234956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 16443490408) (lf 5436465223) (lf 5436465223)) (node (lf 3482023) (lf 118759604682840) (lf 3482023) (lf 3482023))) (node (node (lf 1155085) (lf 8486421093999130017820) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 1103463281961631756) (lf 7449600047) (lf 7449600047)) (node (lf 190221619183642) (lf 7305577262904345001996) (lf 190221619183642) (lf 190221619183642)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 126456051843126) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228341787) (lf 137999044313114) (lf 4228341787) (lf 4228341787)) (node (lf 135805726941351) (lf 7969732112650693017622) (lf 135805726941351) (lf 135805726941351)) (lf 3252619)) (node (node (lf 18143888187405) (lf 16107044970) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182403) (lf 138001058709546) (lf 125908377182403) (lf 125908377182403)) (node (lf 811091) (lf 999895885439959078) (lf 811091) (lf 811091)) (lf 868363))) (node (node (node (lf 1597587) (lf 1080980466318344216) (lf 1597587) (lf 1597587)) (node (lf 7046832165) (lf 9150611997831264501844) (lf 7046832165) (lf 7046832165)) (node (lf 101553901350691461298487312) (lf 666607518621007880) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3211535) (lf 122060287049816) (lf 3211535) (lf 3211535))) (node (node (lf 7527046286980976582794) (lf 112161729380396) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7583703085) (lf 1103492968776024076) (lf 7583703085) (lf 7583703085)) (node (lf 14966964382) (lf 738667311682322444) (lf 14966964382) (lf 14966964382)) (lf 3211601)) (node (node (lf 1237015) (lf 12885606464) (lf 1237015) (lf 1237015)) (node (lf 4228341791) (lf 137999715434528) (lf 4228341791) (lf 4228341791)) (node (lf 7584161893) (lf 82470352060438) (lf 7584161893) (lf 7584161893)) (lf 3506559)) (node (node (lf 4228112407) (lf 9150449851752004452406) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 134701986414640) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1859763) (lf 999910179091333158) (lf 1859763) (lf 1859763)) (lf 126453166161978))) (node (node (node (lf 11074084997) (lf 7084324429206577840156) (lf 11074084997) (lf 11074084997)) (node (lf 95668988559498) (lf 9150666049822886068324) (lf 95668988559498) (lf 95668988559498)) (node (lf 121510599237843) (lf 7969732104954111623176) (lf 121510599237843) (lf 121510599237843)) (lf 3244315)) (node (node (lf 1695903) (lf 864785690750566444) (lf 1695903) (lf 1695903)) (node (lf 3691405347) (lf 1130494775867523092) (lf 3691405347) (lf 3691405347)) (node (lf 7181492323) (lf 122055186776076) (lf 7181492323) (lf 7181492323)) (lf 3440987)) (node (node (lf 13745439023113) (lf 14227783764) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047604256) (lf 1130496975964553252) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7584211051) (lf 122056931065888) (lf 7584211051) (lf 7584211051)) (lf 10470121500)) (node (node (lf 87046200935750735069642768) (lf 1035940071326974010) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 50032947060803) (lf 138004682702958) (lf 50032947060803) (lf 50032947060803)) (node (lf 16712130791) (lf 101166881570864) (lf 16712130791) (lf 16712130791)) (lf 1117019160485757030))) (node (node (node (lf 1368199) (lf 819740897981153308) (lf 1368199) (lf 1368199)) (node (lf 130304007577741) (lf 1130496974085505032) (lf 130304007577741) (lf 130304007577741)) (node (lf 1777753) (lf 7969903241739952013320) (lf 1777753) (lf 1777753)) (lf 3260715)) (node (node (lf 96766755176584) (lf 1035922479141044268) (lf 96766755176584) (lf 96766755176584)) (node (lf 100617327796375) (lf 137998775877654) (lf 100617327796375) (lf 100617327796375)) (node (lf 1099008066820260036) (lf 747678908983590932) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3424615)) (node (node (lf 50031738707987) (lf 15301640282) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 1130534359360454692) (lf 15235342531) (lf 15235342531)) (node (lf 1974385) (lf 765702103586127908) (lf 1974385) (lf 1974385)) (lf 1138746)) (node (node (lf 15235113123) (lf 8265096213702441074752) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 138001997496390) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007277) (lf 122058542874686) (lf 2007277) (lf 2007277)) (lf 14227767320)))) (node (node (node (node (lf 1106053) (lf 1035933474257109016) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 9150611993433217990732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 138004682096744) (lf 7449731143) (lf 7449731143)) (node (lf 3178761) (lf 130854232637544) (lf 3178761) (lf 3178761))) (node (node (lf 81000834017446539126980612) (lf 85767947468828) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 134699569905676) (lf 16040468655) (lf 16040468655)) (node (lf 15101305045) (lf 999880490532110348) (lf 15101305045) (lf 15101305045)) (lf 3260741)) (node (node (lf 46731190542357) (lf 13690830906) (lf 46731190542357) (lf 46731190542357)) (node (lf 483373) (lf 1130500273828397082) (lf 483373) (lf 483373)) (node (lf 1108016365720846502) (lf 7969741119849947774998) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3449251)) (node (node (lf 121506572230797) (lf 918834384642457654) (lf 121506572230797) (lf 121506572230797)) (node (lf 15369674949) (lf 138000118448170) (lf 15369674949) (lf 15369674949)) (node (lf 2056437) (lf 882806693175001126) (lf 2056437) (lf 2056437)) (lf 100064886734902))) (node (node (node (lf 872488965) (lf 131948912230424) (lf 872488965) (lf 872488965)) (node (lf 1333122667527847944) (lf 9150666041026793046100) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 5839167571) (lf 675614716265152520) (lf 5839167571) (lf 5839167571)) (lf 3326223)) (node (node (lf 1187979) (lf 123156845821996) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 134705073717260) (lf 132503030849709) (lf 132503030849709)) (node (lf 193520556769312) (lf 747674510937079820) (lf 193520556769312) (lf 193520556769312)) (lf 3375445)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115691372719) (lf 16443179040) (lf 106115691372719) (lf 106115691372719)) (node (lf 1630363545429098570) (lf 1071939182069088278) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 196615)) (node (node (lf 12819095703) (lf 100062672404534) (lf 12819095703) (lf 12819095703)) (node (lf 15503843527) (lf 138001461477438) (lf 15503843527) (lf 15503843527)) (node (lf 2007269) (lf 999917875672842278) (lf 2007269) (lf 2007269)) (lf 116557292945492))) (node (node (node (lf 13221601413) (lf 10469457948) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131661) (lf 1117024657037197418) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 828753600028393480) (lf 119311307415701) (lf 119311307415701)) (lf 3211553)) (node (node (lf 1140957193) (lf 1080958476085575724) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 1130507970007253012) (lf 1499191) (lf 1499191)) (node (lf 15369789635) (lf 7969669061156398088212) (lf 15369789635) (lf 15369789635)) (lf 3375457)) (node (node (lf 48929945346057) (lf 126458065109076) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953567408) (lf 1130507971080994852) (lf 12953567408) (lf 12953567408)) (node (lf 7449960551) (lf 14899675168) (lf 7449960551) (lf 7449960551)) (lf 11543830572)) (node (node (lf 2885984291) (lf 1035944469373550650) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 138001460625470) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2039929) (lf 999907980739133488) (lf 2039929) (lf 2039929)) (lf 85767678558232))) (node (node (node (lf 1677860873) (lf 864776894657544220) (lf 1677860873) (lf 1677860873)) (node (lf 1062944631225090188) (lf 138001058430984) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769431) (lf 972852293282758664) (lf 66526963769431) (lf 66526963769431)) (lf 3244337)) (node (node (lf 1812127763) (lf 1035922479409578028) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 1130496975025029142) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1099008066820014244) (lf 101165002719252) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3457387)) (node (node (lf 85232590957989897410068490) (lf 16643981402) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 134702523793446) (lf 1613893) (lf 1613893)) (node (lf 62129454063665) (lf 882806693040783396) (lf 62129454063665) (lf 62129454063665)) (lf 14228185172)) (node (node (lf 125905692565667) (lf 105560230510656) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 1130534361642156102) (lf 112713566560397) (lf 112713566560397)) (node (lf 25636552814) (lf 122058945527876) (lf 25636552814) (lf 25636552814)) (lf 15301640216)))) (node (node (node (node (lf 1597573) (lf 1026932871938015256) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1008922871206690900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 999876092217098248) (lf 14966972615) (lf 14966972615)) (node (lf 3326217) (lf 1071978770393317446) (lf 3326217) (lf 3326217))) (node (node (lf 112711552868493) (lf 8486511165991677591580) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226791) (lf 1130494775330652172) (lf 12819226791) (lf 12819226791)) (node (lf 14832803997) (lf 7453160222693544607756) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 117108525670547) (lf 15033172026) (lf 117108525670547) (lf 117108525670547)) (node (lf 368669) (lf 1130511268944838682) (lf 368669) (lf 368669)) (node (lf 9076870067985174806694) (lf 972878684648833046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3187075)) (node (node (lf 990878240020267148) (lf 1035927976698921014) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 134702523875376) (lf 117111747289221) (lf 117111747289221)) (node (lf 2056439) (lf 972878685722574886) (lf 2056439) (lf 2056439)) (lf 100064887128118))) (node (node (node (lf 1409392645) (lf 123152416636952) (lf 1409392645) (lf 1409392645)) (node (lf 58827831894059) (lf 1080987063388209238) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 738665108095631368) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 1695889) (lf 131952938975276) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 1130534357749841932) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709958095064) (lf 882806691430170636) (lf 123709958095064) (lf 123709958095064)) (lf 3539285)) (node (node (lf 84023517546408279848181766) (lf 116561923440716) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105565935485086) (lf 138001997414432) (lf 105565935485086) (lf 105565935485086)) (node (lf 16175177957) (lf 855785094605422618) (lf 16175177957) (lf 16175177957)) (lf 116557292929048)) (node (node (lf 18144022470681) (lf 1080963973644107830) (lf 18144022470681) (lf 18144022470681)) (node (lf 14564253833) (lf 138002266783818) (lf 14564253833) (lf 14564253833)) (node (lf 8121147495) (lf 1071947978162110502) (lf 8121147495) (lf 8121147495)) (lf 126452897726554))) (node (node (node (lf 7231862348606289805445) (lf 10469687324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055082509) (lf 1130484879457419272) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 999895883426693128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3211559)) (node (node (lf 3288473609) (lf 8855355984270085161004) (lf 3288473609) (lf 3288473609)) (node (lf 101717107957927) (lf 1130514567077117972) (lf 101717107957927) (lf 101717107957927)) (node (lf 1035953273856082082) (lf 7969687075554907602964) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3514795)) (node (node (lf 48930482233353) (lf 737366) (lf 48930482233353) (lf 48930482233353)) (node (lf 5033730115) (lf 1130514568150859812) (lf 5033730115) (lf 5033730115)) (node (lf 132507192058063) (lf 122060286918688) (lf 132507192058063) (lf 132507192058063)) (lf 94567328596012)) (node (node (lf 11208532131) (lf 1035953265466703930) (lf 11208532131) (lf 11208532131)) (node (lf 113813212455107) (lf 138001460822078) (lf 113813212455107) (lf 113813212455107)) (node (lf 206716307046488) (lf 999917876343930928) (lf 206716307046488) (lf 206716307046488)) (lf 11543085080))) (node (node (node (lf 106507) (lf 85769020981276) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 1130514566271811592) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332377) (lf 666609712812425228) (lf 53332287332377) (lf 53332287332377)) (lf 3359031)) (node (node (lf 10403094675) (lf 12214288438) (lf 10403094675) (lf 10403094675)) (node (lf 136902151184567) (lf 1130507970141470742) (lf 136902151184567) (lf 136902151184567)) (node (lf 57731273252903) (lf 999917874464882708) (lf 57731273252903) (lf 57731273252903)) (lf 3375473)) (node (node (lf 86871888846986) (lf 131956428636256) (lf 86871888846986) (lf 86871888846986)) (node (lf 55531042021381) (lf 1130512369261789222) (lf 55531042021381) (lf 55531042021381)) (node (lf 132507192107185) (lf 122056797192228) (lf 132507192107185) (lf 132507192107185)) (lf 704523)) (node (node (lf 1026915284114751620) (lf 8412724209487914467392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464516) (lf 1130534361910591562) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 3187075) (lf 1071965575314260038) (lf 3187075) (lf 3187075)) (lf 16643981336))))))
set_option maxRecDepth 524288 in
private def p32407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a8e07b8efe8cf3039c20886788c13182405a4ba1809a01ea301cee1040a0a7c03782e111e20d0c10b80c1019e068c0dd801d006207540ef83e91d462eb40328b991742180c129825715392e860328eef16bd23ae14f806f1742077c77188eb1e0b06ec5e44eff9dfe02d2781c70f0c852826505855714113c06321870f0c613bfe3198ee79cce04ea475c29f11d62e840ef808700de034c10c85a70b3e3b9a33cc0b50aea182631a82b30c1219e277ec1ab160d3bee29a8b029df302040418b149def039c06f8a8297430a7c5d0833f06860b841ac4ef58aae22ea75bc71f0c7d2e8675b829f00de02ec0dd8b69042e0b8475a8ba09de7012c037807a9de302d4756cead0c2d3bb614f806f1dc70b8410b4eb7853e021c776833d003a00c477180bb019e068c0dd83e91732075400e806f1d6e01945b48eef1759194637e86509ddf08b4129860300f629fa301c2890106105429a82430cd6180c31780b501c62d12771c29f00de0d0c17088eb00f62d545d0cba1045a29da75bc29f1d460d0c17082f115f93a8e0dd81b7160d23ae05d88ea867b17ac19e8ee3010e3a8c765829f1d6e09cc776c1e7049d3bae1a882e106753b2e7518b6f1dc63b2c5c58223151a012c72b4ebb868a0b5c19d4ea39dc60cf41358bb300aa3b2c7518b8b044e3aea751c06f053e077c75182169dd306ac09d4ee7876e1452772c22717653aee72b8a8c9d6f0a5475b8ebb067d3b8e19e8ee1052a3b8c75b833e9dc70cf475d8ee18bd609d413c808b05363b72765c33d0bd602dc05d80bd067e0aec76582751dbf09e476ec1e1049d3b2e19e80bb017a0cfc15d8bb311e203a41ac8ecb15193b6e20d84ae9db31c7c34d4ed78c9a3b56390862e867b0cf45e747558caa073a3a8c5ed010e02240ce8755047a1d42769c33f01a60d1420581cd1da302d475686549d9f02240bf4eab9d5606240438abe9d9b0cec1a1829506b13b062d5859f00da01bc17c88fc867b0cf403580c701922a3419f83511d9a2eca19ecec1067a2ecc1a8833f1d8f02ec161433d840a2e7419e825316de095c55f8ec11d8e2a34766ceb706863b2e1708ec9844e2e2a763c0551d8b03a403d4ec383663032760c0bd040a2e7419e82951766094c5b78257157e0a7c5c58055044e01ec5464ebf8c7e1c7c30b4ebd8cae18e63908638867b3afc5e7835117663adc19e81fd16de08845c58ebd05c20d0a75fceb7067e3af619e829f052a2e2c5d9822103fa2dba75dc351179d081604582049cc302347304eb98c12199275bc1bb18253ad6025807a9d671ca4758c7230de53abe1718142840b0a6c12541fd83fa007410248e181123aba19ec33d11fa2382757c10503053ab638f862c9d5706140c3818915d62afc754c05301513a9e5fb8a1517fd23f606380c90685238619e88f111fa0a7c14a8b8b1766089c4708a8c91fb0cf4478833b11c22a345e783511766089c1168b8b0e0a2dba470c8e100f523c605d80bd06851d86037829f0e0b077c10b433d8bd6169c2cb833d0e0a2a341e084ee8e0b1d842cf8597182e1794170822b1715183e307870491d70d6419f48e18bd6169c2cb804f00a213d23b2c5bd0bf21d8e72085d88ec30cf42f585a70b2e13bc3b287610b021d8a3b0cc170b2e17ac2d384ef0b3e149c3b083bb0a291d8e3b188fb11e20e4c1c488eb11bd1d863b088f711de0e4c1c488eb11b91d962d385970bd61d94277433d867a2382479c01f006207ea470c5eb0b4e167c2cb84ef0bc61d961c9838911fa23cc3b288e111d70f9c1e88bfe867b0cf44754c0d8112060a475cea3181a169c2cf8b0d182e145c475846518262fdc0dd8ea5883e12ba475c52b11d539162de8e449d470b845e7433d85c62f3a19dc33d019a0cea750c5b90722127422d46138c261a0a0f5c1e903d616ca74fc5b5090e178a74ec44b0c231af42ee86110e35185630a87249d37071425b4e99813a102274bc5bd0bf5185630a87110bb93a5606884ac8bcf17442da82ff0bcd3a4e2de85dc9d2307940194e8f896e10dc36d86bb08953a362e485fa9d171c9c33f4e898d721c8c36c4e878876123a742c43908951c3638685928d771c5c35d46cb8d6e1c9c365460d8b6a178a16ec60d0d020b72741c4691d031adc360c7270d8139fe1ab8e7d85820ae406944df805a00bc26f4e7b8b9a11e473cc13708d539de2d385991ca139d614c82489ce712742a2839d07fd1bfe2fb85790e4a1c9c37f4e718bb239be25a8e6d8e2a1c5c36d4e6b8b6e13bc2f9845a9bab10dc2244cc7998e097c6ea4a1b80d62866076807a87c30dac1f04a15811a10641b583e89427284c50a85210a5a286a50aca1d0a462862509ca17142a149c5094e69824600b41004e678dfa1912732c0c5019600ca0f2c1e303ca16ca731c08d150e398620d83e89cbf01c42f185cf077139762c08589052e396e21180d29cb31264202442f881a10ba72bc06b00f5395624c84088bd312242f44e538b6a17a2254c69b0e3e1ab21f0c08d08320f82252c4a9019e1292728c4a10be9393e14e824a9c9b0f4429d4e4b8bb6139c724c7130dc71c8c3714e4787a2124a722c5db1c8717e4720c7111c7f1c9c3924e3d8b8211ec2ee417d821a05f2515ce3d145611cc51f4e3d88ee11f45114e3b8b86177271cc43f088200ca71bc1e70532087a71ac43b0919) (ReplayFast.packedGroup 6 0x2c5c1138a63198e17fa7bec67f036606ec593467f8cfe2c747bd8ba31efa1cc604481830e6205fa7bec1b517b51cc62f6802d003603fc39881fa9ef70a9c1ab473184d6068203ec07d16e919fe18a867f12711b3639486838e461b3233fc5c9059a1a0c16d867f045208945aa8b5706a22d4233fc67f13221e342cb859f16522f7c2f28f3f02661fea341c5c90d061a3c39885fa8cff172416685a70b3e3ddc72285db0a961c44393867f05b6081c106851713153dde2cb85a70bd614c42788984826723841a881b31d8623c41a1801b054601ec7bb81331e9e17fc5394f7795de3ddc0ac8a6096cf2b14587814d02b22bb4531804f16cd39b625b8e6d0bb91c5638b87149ef318d405a4f779eee06dc47082e3028603f45624f7795da3cfc5614f7591c22c6a363c6c70dbe1cba35cc7230d713dce1f48bd49edb093c5c849ad868a26b47b64f71935a271a7b7c351163526b6196832713593db619589a09ed7171c2fd4f699e762f527b3cbd5082a2f8a7b1c0891ec53d960d983429ec70934125802d019a3032470c1b111c13d8604480ff032a06027a7c153029e2b22392c7270e4a3a5a426cb150a6a2c8a3e8c2a7109a180c3e88b7904522f3279cc42707a22fe2426c2a3109a0cfc3e882a706b13c162f584231ddd21363e88f048fc709f413f8b708fa30a9c3f1807d05463d3c3e8884d05c221445368f1d84662e22428c04d1e3921363f182a700fa0a8c47e834303762e141538217003a077c78e8f39151608b45b647d185463d4c2f6819b1ec201bc17088f10686085c06081bb003a02a447c87d1109a214409b8b069ec317b40cd8af516622c4c567814d030e1f427a9c1b705c60d0a7a7c2a700fa0a8c0d98ec3068600b400d82e11e3a29b40fd8f43845a2d3279fc0ff1d853ce6117823314da29a479bc1df03f53abe05d80c11d5123e647c8eaf1522061c54a4eaf831e062456248f995922c3c0c68a988fc73d8c47c82a3054e3c7400d804d009e3d3c7618eaf0fc60884566814d15e51f8e11087e29e3b01ac2f5807b017e3bbe2c485688fc71f843f1804f1e3e2c440b587d09d5f01b40db8eae91f30a9c3a98f63198e068c47088bd067a081c10285a70b3e17ac45285350a9e155c7738a150a3e161447c4ee79682069c5814cc780d6068c663801b1d5e2942663c06b198d2d9e0358b66998f29445b3c2e311e201ea528cf3915da069457748a583462ccc0d281a7162a238457b4753854e17fa2aecee700ce18cc33180b50aba083a334c71f0cd117fe19e807d00ce0a0c3a980e31eca3d8478e8085016a18b42ff8621114a00d4025804f00a23b841028a5104422a745ad83f1012d29467a98f3715412296301859f0b4e1d4c7b2833d00fa3d8478e806701c60a0c04280b50c5a17fc35688a50a3e01ac2f5807b01d23b842c2820504523d047a18a5117352296035807d067a180c2f585a70b3e165c452807b01d20ef477085850a2e13bc7a182051dde07f47a982211539229603e8603067a17b400d804b009a3b0c0d08b670bd6169c2cf85830a2e3d0c5928c0509fa22925b3c04b1dc2014402780e30c060cf42f585a70b3e15d42c283bf086210b428b84b307da3bbc6638b669e3b3d9403e8f1d142a3cfa78ec06b00fa180c19e85ed0bd6169c2cf851f0b0a3c7479f808d07d20f9400f83651d8a102279fc22917f93c7603585ed0bd602fc062807b003e012c02780511dc210241f38f411e7e3c727b2c07d1ec7089c1148a8a9ea32e5450a8b928ea701f419e8f510ea53d862088f5f882a105c79d8bf89ebb076c280820e9eb71c3c3304f5995ee2b445378f57829e04ea79fcf3f16bd3d56110822714d13d4e12f8257169d3d46035806705063d3c03d80bb017a03a419f8ee115322d0c1a2820500fe19e412b8b329e9f013c7a6c221165d3cf675a8a989e5f1964787c70f0c351d4e1138a648c0f29fc50a8a7c80fb0cf414186031e5e01f4303806d036e0b8c19d8343068a030c068829b16e2050c4708b13166206947a485ed005e03f41f48acf03362e040c385350ea602d43168b850bfe12ac32a84b103a1181e301807d1e5e2bd430381a7166101f603e808101062c4c5b881b31e1d181e3018af500ca0cf47a48283016a18b431885ff0c0e19543218b311e7a054c0a68a6d159e013472b80bb017e3d1a79ecf3d00ca04ec16b833b068a074c25884a517093d2e29a8b809e9310445c14f3d81e203dc79e4f47895e2e127a2c0e701693d0e2ba857318093d0627e850117e929465288f1c9e7f0944129820517293cf67618b129e7728545f74a07940e154c5044f39834e06ac5874f3784a62a724dfc9bf0aa626ea79acb810a022fb2799c7210c453cc65898b230a0228545904f2f81ce2e0a796cbef1d4a3002795c05501513c46390866a94a33c445284f1d9e3a23da794c1a5031202d404a8f278c5a1c7c3104f2580ae02b2791c087009602a2790c54f13c1229652389e302d6229278fc5ed009601340cf4f1d8a9e23e278dc415082e2fb2305c6a3016a182c31b4f198c6202d278bc0b5075e18c478ac70f0d3d3c4e033806916fd3c4611e89e29e1f303414d8f0d805a093a785c29b049d3c2620a84171e0f2e9c50a8ba49ddf23e42ab88fa9dc728545f8482387de208a475c6430275180e19e88eb0c060a7c1ac8f05067d)) (q (ReplayFast.packedGroup 6 0x10bc5ea432585b23db40978fd4855304bc1a282a905ae0cec19282d91e923db47eacf8b006e00ec5538b571e563f7a7c5ce9d163a03dc040812f037a054c06e80cf0182018c2f680790c2e1c7c2fe801506b60fa42528bd5098a0d7c1b08bd107762f4a7b6c0cd018207540ed8f6c9e93054c06e81a3030a3e2c0e786590e1e186c7a44f8b9d3a0b5c19d812f135a06f27a4c5ed1d3a06740c282d706760b6458e812f02a6037403180790076089c7ea8fd88caf1934390865716db073c4d6c4b109490c961a282a905ae0cec1958b7a85530d140a980dd025e3a740d18063064a156458980811f4a18fc322871f0dfa188431989ad016a0aa45a6823117110aa674e8b1301020d1406e80bb019a0aa45ba8f2b05862a7c12880371fad26b606780cd0b56169c2cf8f4917162e142b681bb05fa2dec7f189ad07a62e0450a851a8ab33a747c581a3044e054c06e806301023e9432286fd0c66198c2ac82231fe915662ac8b6c9ffb13e42b64b6d844608ac5b64fd78312024a337cb9d1f6a2dba2acc06302a6068c7d286450dfa19bc33186330102037406780bb019a076c14280b5041e13e4161856d04a2090c1208fd70ab20c4c0dd8be29feb068c06780cd16a2076c14280b5041e3c2427c8fe58ada2eca192c3451d3a17b40ce83251fca02042f68e9d033a018c0a981a31fca3e9411182270c861c3c32780f7030a03340b88fd516a22eb411c81bb1f713f560668fc51eee2da45a781bb1faa2d5a7f2ce9d019a089c1118f859f0a2c5a5bec06300f10c962f68e9d033a06140a980dd025e068c06780c100c62c4c04080f71f4a18fc32286430e3e1bf438786170c66193c0b88173064a2e041f283f71fea2df2192c081034616ac2cf8b8503760bf45bd89ad064a0f4c05a4e9d836a3f9474e8b849fb70a1c13e8ba29d3b3edc7fe8e9d036a06cc0d180bb019a03040318bdb168a2e6406e815301060a1c80180b50c5a18c438f870f0c4219543218fdb02760d141a580f1000603cc5d6818115ca0b0c0c28f6104a2024c55c5003836a40045fd8a1517e2103c6005001819e0334209841517e2304c7ffc5110ad93ff60da82d71fca2e143828b69046230427fdc53517f53fe601b8039153e3d845674ff780c63fd601e80789fe715b42888bee9fe30a3c5ce4fef81ba03845a14fed9f6e1c145a74feb969e08c45cd4705819a031c3824bf58a222d741188bf49fd313e410c4fe7844e2eb27f2c22b036a30427f1c32713313f865a08a15167d2db65b68fb517353f6e0d180c100c6054c09d81cd01e23f6a7efc2271fb13a764708e9c9fbb0d1412882c29fb706140c04fd997460b6457c4fd7850a076c04186330cc602d410784f90ab215b46094f65852a3d927eac0f70356020c18982d902e23e94781864e9dbb26b44e34ed5802a02d476a860096a32d445c6808b1db93f4e17188449fa30a5c2b64fcb9f962caa7dac1e11f693f3e1f48b5e9f9b01b40dc81449f970c4c5ce4fc987d22e9a7e1c1ad01023f0a34ac70f0d293f1e0f082748d471a2c3514fc5810e09941254fc3866a05c434486d50ca53f0679380b49f7f1c847dec62f01693b5e18980b51dae05c27ddc2970b013ee65c6831317453ede0458f889f6b022c131824c9f670b841ab4eed83be3bb27d8c5d706093ebe18981709f53018c06b8fa89f5b175c1844fab806e00e45668a911e562b4a7d4c09300f23e9e78786249f4b03dc09d4fa38626090247ec06f11f93e860d98f9f852a0cfa7cec43908913e6e18a89249f3319fc11a86670e313e5e2af8f958bd616020bfc0890bda0a4c16180bb01d605fc7c7cc0d01fe06827c3c0890bda006c02c80551da12d9e18b8924958b17ac13c827715870a4412748a7837e229c3fd81b5168a23840da8153160d229e0df88190ff5214603180dd034e073409d88479e06196240ccc0d01fe23847a78ac302b22bba406c80d062a20622ffc2331692054c58541bf82663e3c58b8b0f037e298c1138b1b16260b841738b1d06ae2bb40a98f86837f2c3c7c78b1716ce2b142f685eb00d6013403d8ec5017a06744288b25165616142ba8847114e070c0df8a0b06b217fc1ab4f8f96ce2b147c78f9380d6013450c4f8f9f1e298a7c8c69f075d3e3e7c78aed161e054c3fd4f8f9f1a04cc1738b1a8ce31ad4345862a8c5319c436a86289f0b2c447bbc0eb04d60b0a795c08701d609ac7954b6796363ddc5888b6702223e3c531806b1f0a013c762807b11f202f405d888710fe0cfc1938b1c9f1f2d9c099892512721fec193814f163a0b8c5764f8d96263e2e1158b289f0f203419388189f0b01ac2f6819f1e3e3b127bbcb670266249449c8b1b064e2c741708b13044a2ca25b3c13316360bfc3fd899116ce3ddc5944b679f0e298c58d811116ce3e127c4c1e70532093a7c2cf8514360d5a7c3c7fb02b22c3a7c2c1110bda165c2d4805d00aa11840cf8f838ff6256408b88689f030a4c10b46678e0e199a7bfc0b51d5b3ab403c4f7d8036012c768c1a10301074676881d082672444492832d02653b3605d80c717413a760da8b06998f10e42408e9c91fb0a4c382413382662492422c351067504ce09989108cff16f42ed4133862a24e40998bb71d9a06cc58d41338b4e167c33f88fd06a23df41a1829f054601f41068cc71e7e04cc28b8844998f) (ReplayFast.packedGroup 6 0x229c7f1c84d16550f7629a83dc86473a741548fb7162a068c0318322885f0aa47db8b331d3a2c540d18063154206245cc832383722bdc0a98fa5085e0c8c0e64fcf850e3fc27e4c6310e1e1a7c1ad803100c63fa41d74f8b85ae085a7b9c9fd082e103c6034bcf82a610ba4fec3a7019e030403989fd0826103c5fc8b9b87d20d941e349fd819e03342b4856f0ada13e41548e9d1f6e3be40d180c100c62f3c4fe8b9b180a0a1c05a8f730c6210b438783eb0d3e0f941d7836117f927f65e780cf019a15b427c8e9d05523edc060806313fa3e2c1d7835b06c20fa45a04f8b9df2068c34f870f0c6202d41438b3293fb018c06080cf03460aa47db8e9d1df203342b684f9179e3dcc2b4856f1f1610c425889fd0d3e1c3c31880b5050e12945cc49fd80c60ebc1b084a513f93e2e5e783471d3a0aa47db81a318022e5c59281b906262c140a98231085e2d8c0c281891e562ad27b9c6b10d6a1c3c345869f0c6e0ebc05a835b06c20a1c1f48b94979f2f3c59d834705523bac59c4f09934e2d125e7c0cf019a15a42b7856d09f2018c5e781bb200e2f5c78483af0d363da638f86ad135a10c2784c00700263e2a5e7c34705522f6c5d8ceeb1791155678786b0868f0d1c2aa8ba303762eb22aac347019e03342f585551e123bbc5d9455585523edc1a38b8d050e3a7458b83131df2068c06780cd00c602d431787210c9a19ac2aa8ba5142a2e9c7ff8bb3141714d41238245001e0c7c0b849fb850e0c4c008801302ee0f5412345559d3a0aa47db8ef9068e2e3414381a300c602d4318870f0d3e033c0608bb10aaa0ebc1ad83611f91155606780cd09f213ec7f24347819e03342f58eef0aaa0aa43018b3b068e0aa47db86031fc2155474e8ef90346018c5a58b49016a18c45878b3306ae1c3c18989c70d3e14d44fd4347855215543018347167527ee5a480cf0182018c2ab8b41142a0fa44fd8b3e93fb033c060806317f628541f48bf113f70d6c1d748eb942a2fea382c2a91f6e2e4474e8ef9019e0304031803b03ae0054121835b0a6a3dca2aac2a9019e03347fa85690c0627f42aa834b17c615cc5ef45559fea0aa406780cd0ad2180c1ab89fd055e3edc7f08e9d0bd61c142aa8b2b173a400c13981df05523edc74e8fcb1656068c06680c700c6085c5e782d705ce0cd4586868502a603dc2ffc70f11d5155615480cf019a031c060822d0aaa085c7f68f710062077c29a8fce8aab3a741548fb71df2068c0318555016a18cc37e86870c5a1c7c32a82d7066a153c0df89fb062605ac5c781cd05ce17fa382ce9d05523edc77c81a300c62c745f185550e0927f615480cf019a3fd42b4860306ae3edc74e8f69055a27f44e48a0b047a2c545c8816f02d60cb45cc81b915ee21460a988509ed30aa47db80cf019a3fd42b486031fc20d5c74e81a300c63da477c86091392282c2ad8fcb17c53da61a58be31fc6104420a84171ed13f8e1a58e9d163a0aa47db8ef90346018c382c0b5045a18c45ab8fe30e1e1c1457f864305ae40260a98fa49e373c6c5fb841317fd401e5ed81b915fd401631680b4a0070d2c18988ce9feb17ac2c44fe396ae2edc17387049fc33f6c1408b9085533f841548b849fc30aa45674fdf9fbe0a341478b7a9fbf2e2c1458be29dc73b8c5fd4b6983c2088c5b44b5184462d427eacb13044e2c5a7a4cfb504462c42798c53513b53c7629a831113b50aa615481b915ea08ac5854b55961a169c2cf824713c219ac28f8721142a18bc581841501692d2620a84171fc126e6128824a934f06ec59d42a9934e0aa44dc470b8e461c2c2c94acf84563042552c1db062627061288240937308ac5a449a785522cc22a8c32b1fc50c964d3832d13810aa615483250aa206ec5c249b79e3a2dd22a8c5510cc7089c1158bb08c7f094475745518aa20b5c2acc1bb108a2f222a8ce9d044e154458b8b1b06a215622a8c1a3044e054c06e8063010203dc7d288510c8a06140c486fd0ab218cc33182231fea0d445528f2b16a90c96154815301ba3a740d18063064a2b3c1138551163a2e8c07b8fa510a218fc0c281890e3e2a9c30b80791e5600ec5ab455183460c9456782a902a6033406080630516088c1158551049626dc07b8fa510a2190c0c281890e1e15643428357066a0c4c5508f2b169d26de74e8b288aa32b3c1928223044e04bc2d5859f05fa0aa474e80cf019a169c2a888a7162e2c447da8b150ab20af42b48b2b109a14d450a8f310a3e153c4de45518346054c06e828b0446033c0668063010203dc7d288510c8a190c37e870f0ab218cc3428357057a02d419a8569062605ac33789b70aa226e2567c325025e3a740de82a902a6068c066806316262dec07b8fa51e9221443218a9f030a061c3878acf0d0a3abc7ea8b71050e3f5e1898334864b04bc74e81bd05520c945898b7b03163f5a7eacfc504d23f527ebcf49153e3a74589815301ba068c06680c1085e0c4c5b8824f1f8a07847eacf4316e93d2674e8b1301020aa40a980dd034603340608189039a10bc32d83130dfa2dc4313824b04a200dc049442f81ee020432b8170864b04bc74e81bd02a603740d180630bda0b641928185033606747a481cd00a60d5c32c865b0e1e1bf430d86b3094a12c403c80bb019a030401d803d16ae2f4413580ad058e0fac1fb856f17ae))) (q (q (ReplayFast.packedGroup 6 0x68c1ed817502e600445cc831317a62f8c50a83dd17a90f6e0d180bb018206145cc89a713fa2f4c59d8a15030e06245ea8ad7154e14d402983db07d602aa4fec31313822b6c4ed49a796962f8c755831304a205dc00782408c6f18dc05a461b862614d418f82448167059c15481a3019e03344fe81bb037202cc5a489a716da195c50a8fff1ece0c4c3368bcf0c3519b658684151605195e0dc81bb02ce3a741548fb71df2068c59f8b010cda054c32b4b6d9f6e2e4c7ff8eba96932d24143828917a63ffc5f14b499f6e2e445c98fff1f9d269e05989fd037206ec0b38e9d05523edc77c81a3019e033403180b50c5e1c84326866b0cda28547ff8323134e05c400780f7048e3bec58649a793fa02cc191862d0e3e19540dd81a306262db2191c6310e1e190c316871f0caa06ec1548fb717220c8c599466d96022e4c5e980f71f5d02ce4fe81b9134e2b24059861b96922d2a059c2a91f6e059c75d80b302d606141a38e9d1df2018c0c381891fba104420a8f3b16062b7c55881531e563abc5af82510076075c120866d0e1e186c03c4fdd9d4e3f262068c069ee71c3c3024ebb9ea210545ce49a793fa06ec1548fb71592269c5facfcf2025269e4fe81bb159205ac0c28167068e3a741548fb71df2068c05d80c100c602d431787210c9a19ac353842f138228540c58b4b134e2d044fd853507b209141f5809104a202bc54c49c1830a2cfc0c3818915ba2ab47958eaf13822d72217ce9d05523edc77c81a300c602d4318870f0c8618b438f8655068e2e442178f2b1fd52b260c28167068e0aa406780cd0ada3ffc59f8189155a3cac5fa49fd82ce3a741548fb71df2068c0318b9911d62b240de8f73067a0a2405a862d0c621c7c38786550c8627f45838ebb168927f674e82a91f6e3be40b388eb0346018c5cc8ac9037a3dcc19e8289016a18bc390866b030a05ac4fe8bf09ee70d1c1548e9d037a3bac0b380cf019a3ffc5de4ac98552059c4758fb717323a7477c81a300c606dc5ed8313050e02d4564862f0e421934335870502e2003c1238bf118262b6e50a8ffa91d72fc480088ea959306141548fb702ce2e640db8bdb050e0c4c74e8ef90346018c05a862f0e4219ac3828bf1182627f65a28a15030e06245fd8ae5157214d4757825104891c160b382a9019e033431fcfff17e1059e74e82a91f6e3be40d1806313fa3dcc0b38b2b162a2b6c14480b482cf18fc4fe82a91f6e059c38289db1f9206ec5c88be3159214d45ea4fc982ce1c144ed8fc913fa0e9c74e85a70b3e06f419e85570a2a2762382c1671f9218fc0d187051fba06ec4d38bcf15fd3f767e48f7313fa3a741548fb71df2068c031900f1fba02d2807d00f0e0b05a4382416782ce3f2431f8f7313fa3a741548fb71df2068c0319011016a3f740dd901397220a245f14fdd85523edc74e81bd1fba0cf2808c63f034618b438f8655201e06ec5b6c9a7200e054c5b6500f8c621c3c321862d0e3e19547e4834705523a740d18063037a3bac59c900f1d77054c0e68ebb1f49403e5838fc98c7e04bc0db900695933a741548fb71df23dcc0d180630c7e27f45f18b91051202d406780cd018e0304564416782ce1c1638281bb1f913f761448b989f931c141a38bb105511c160c2863f1ee627f41a38e9d05523edc77c81a300c62e445f18b3b0512061c0c480b515ae2a9c3178f2b1d5e1c845ab82510c0219ac382463f9ee627f474e82a91f6e3be40d180631f9e02d431f8ada9f5703dc5834adb9ee627f415480cf019a031c0608fed15933f241f4463f9d3a0aa47db8ef91ee6068c03189fd1f9e02d4318870f0c8618b438f86550c7e2b24599832317312b2631f8e9d05523edc77c8f730346018c4fe8fcf016a18bc390866b0c9a0c4c564817095570fac1f2463f9d3a0aa47db8ef91ee6068c03189fd1f9e02d431787210cd619341a380bb019a031c06081850c7e2aac47c8fab06263f740bb800f01ea090456d825100ae02a27d5cb33030e2b42555c63f1d3a0aa47db8ef91ee6068c03189fd1f9e02d431787210cd61934555831302ee2b26008800f048209448074aab830a3a741548fb71df23dcc0d1806313fa3f3c05a862d0e3e1ab430b8347017603045cb8b3303122a84795805301562d3c1f5803b0856071403c463f830a3a741548fb71df23dcc0d1806313fa3f3c05a862f0e4219ac1a382a702d6404480a8aab000a00ec7d58b4f153a18fc1204aab9d3a0aa47db8ef91ee6068c03189fd1f9e02d4316871f0c2e17b480984c103722aac0c58aef1592405e0a780789557404c25882a91f6e3a7477c89fd1f9e3dcc0d18063016a18bc390866b02d6404480a81850c5a1c7c35680bb01822aac0c58b43153202ac1f5842aa027129480949c183ae270280ac18916662cbc0eb82590481404e74e816b030a0c840de8b45030e062457280fd02462aae1548fb713fa3f3c7b983471d3a3be40d180bb019a031c02d805315423f74555501185520e9c06680c70b4e167c0ef85150431403e74e82a91f6e3be47b981a300c627f47e780b50c661bf434386310e1e1a7c1a380bb019a031c1d7900d89f2402e10e82c305ae0d1419a4fdd80c602d431986fd0d0e18c4387869f0c5e1c84335835d075e13e410c821d03aa0b5c1208fdd06693fc600e82189fdb0aa47db8e9d1fcb) (ReplayFast.packedGroup 6 0x40e65e78287010206b403180b50c5e1c84335862d0e3e1ab4189816f206e02cc4d683d1048e12bc0ed8423171540de05984af205b108c60349ad935a10aa5e7c16f179e3b960598eda979f3b945e78411082a2fe25e7cee5051e06b40b780810166018c05a862d0c621c7c38786ad0d3e2f3c7db8b95205a40ce7db8b971fd61294258855308612f3e772828f035a05bc8178169206605bc5e7903581663a945bf4bcf81663a945e75033851e06b474ecb6d010202cc1e78b751d3a40c606884ae9d3b022c12781e11e850f3e03180b50c621c3c34f85011fd63a720b4c08b0102018c05a816f01660a447da8fc50496093c12881d502d23a945f6862f0e421804316871f0c4202040318b5d155a00ec1e741698102018c05a862f0e421804316871f0c4240c401d822317022a7c1b08168a06318bc39086010c5a1c7c310808100c62d7c54e8361006e05a60b48092a05f0a3c04081ad00c602d4318870f0d3e02cc5ca8b711f1240b67528b929f1314047f58b969dcb05bc30d8b9d01163e245c58ee50cdf2e740458f891716088c337502b96e2089c5c65025a04a2fb4813c40d17dd4096209840f17f13ebe140828b16e9186e059842f884612ba0b7c16f0c3610bc7d79023a04602040d68313204a409c5d650298bd615d42c2855713c9409e1198c10a04b28546098bf1082e0a2403180b50c5a1c7c318870f0d3e1984812806f0c5e1c8433586ad052630048138be709f208640ea8557048d409e144808d06b6004c1f3824707d6153c216502598260a245f880b300c6169c2cf8b850a3e076c280820f0f5a0b5c16c8149160d10be30d8b99011a3e245c28fe7011a0a44217461b8c36408e0708c00a04313ec4f0501f970a304c2d3859f17e2407628f901b8a0227827e2c2911f89186e0b78bfb0c363ebe5ed8bb19f5e2e145d886029f5f3f9c05982951f5e0cfa30dc16f182610540408063035a0a3c05a862f0e421934335901b1f6e2e6429a83130c36091c0078170a03705bc6098415010206b4031828f016a18bc390866b170a406c5cc85350626076c123501b970a05bc6098415010206b4031828f016a3f9c045862f0e421804316871f0c42020403182911f8a092c1278ab904a2075401b83cf8952024c1e7816982d2005280cceeb1785405605f82c8a0272dfc27d8b8880fb01f45bc501197a60cfc1a88bbca01f02cc800cb7b20020cfa804c2d70685400e1b280eb081140061a88b7897c70cf45f14fed81be03845d44fdd9dca2e2a254c037012d05be0b7808d142a10741f283e917e20fac1ad8c011fba103c07085690ada15bc27c842d09522f9a0b7c16f1fbb0a5c1508f67975a19b61138b8482df30040b7866d17323d9c0d28b449ecf15b427c8bfb01663fa45ed83431ece3f747f5c40d00c60d841d74fe98ada13e420680e10102018c14380b50c5e18c4390870f0c9a19ac34f89fb17ce3f765f88fff1e4b2b3c5c24be780c60eba336c08b085d05be5fd8c01018a02fc2108bf11e4a2f6c2178b9902de19b477e416f81660cfc1a18bfb06c21034070816f0102018c7b383af09f215942b78be704fa2eb47d7c35117912f9e20680b50c5a18bc38f87210d5a19ac5f34f6785ae2fec20680e10102018c34f86a10e1e1bf43188645016a0a145c282f1168a3d4e8048b069e4b10845f88361017e031420680e102de020403181ad085e2e6414380b50c5a18bc318871f0e421c3c356866b0d3e0ebc27c85650ade2f9e21683eb07a20fb41f7824517ce2ae41288f24885f3e242174f3b84aa090277dc0b50c5a1c7c75dc6ad08593aa65c18e9d844e2ea25e7c22717492db65d38b69844e2e0256dce7d06a23b0256bc25720051c1603181d50026076c1d78fe91701195e0c280bf018a061c0c48adf1d522ac20b7c16b02de1c1456b82a30cae2f6a56bcb070166195c5ed8343067e0b5c1a28ac990a22d124e0c2530fa11c1632b8bdb054619b67a98bc88caf0c4c5cc808b1f120a74217c24f16d22e121edc08b053a093c018841d07d10d1e28d856c86472e540458f89053a093c5c081e10553088c5af41679f6e2e5a059cfef05523a7406780cd02ce02cc5908a151ffe3fb2059c0b302ce3a741548fb71df2068c06780cd00c60f6c0dd81b916921c141a38657142a0c8c217864d0e4218bc05a866d1ece0c4c4ed8bcf0ab62d2a217c17302ea03dc1898afe8647033406782a902ce06ec5a48e9d1f6e3be40d180631d760c8c05a43478e0a0f6c0dd80b302ce06142178347138228547b3831313b6156c7ee49c197ee3c6c2088f3a868f06142178705019a033c154816707b606ec5a481b901660d1c74e8fb71df2068c05d8063016a18b4317871f0e42185c326866b0d4e269c4e08a15159203dc0bb831316762f540a98b6d07b92b2657f8b0313f60f724e0cbd306262702217c705019a033c154816707b606ec5a48fb71d7610ba382c0cd019e0aa41ed8fff1592195a1edc2a91f6e0f6c38280cd019e059c5a4833d05120d1c475ceeb171d0f6e38282a9068e059c47580b31d3a3edc77c81a300c602d41ed8eeb036e0cf456d8ad71672285474e82a91f6e3be40d18063016a18bc39086a70c5a1c7c30b80b315fa054c77d83dd177d3bee0318b6d800e01e256dc16717792b5e15489fd9f6e2e3a1edc62f0e421a9c335864d1df2)) (q (ReplayFast.packedGroup 6 0x18bc390864d0cd605d40bb800f0e09413e0d68bda91df23bc81ec423179123be20e8423168a0aa47db808100c623bc05a8bdb1ea70a1c5cc48ef85520a4c03780630c621c3c321832309f2087416b82e71ea50c8e318870f0d3e18bc390864d1fd62f9c1918bd48f8302cc14a833f06a22ce2154c2a9052a02cc19f835116f202cc1548295067e0d441158bcc8f7f2f8c5bd85a70b3e0e9c280851f0f7e1f0452289d901a6153c1488a4717220adc11e88eea05f2f8c1b085011e2d3c9615e824a85530aa47924ff18a2e0ee2792cff117050aa679282a9081640fa154c2a916f63c9405984af02d2020420f842308362f4c5f18bd50a020d847f58be50d3a2a9639086a685533c94059903d1e4a02cc15484ae935b022c14880d287af02341f242a9835a3c940b4808100c6107c211841b1fbe02d4316862f0e3e1c8435686a705522dfc5c08b8b06c2413c4d642a9810206b403180b50c5e1c84353866b0c9a167c21185a7083e147c20d80cb02d20aa45f68aa520a20f5a154c081035a018c05a862f0e4219340b480b305520c4c0bb89d901e203dc280814516190aa604081ad00c602d4318870f0d3e19bc81785011f6a3fac1545055881a3b8a829c08b04962fae15f80d297cb0f741eb8b9107de3f145534aad8c5e1c84335864d035a0204753866f13f618bc39086a70c9a06b420580bf018a05a40408ea70cde0f5c18983eb07da0fbc0ba8beb157e061402b80aa954b0a2c05f80c501020fac1f683ef17ca2ab47e2805717262a940565051835a02044fd8b9304463ed45ae504f87ba0fbc826cb711f8a2a7a81cc4ff182d40de5538fc51721304660884ff17090c8e0d68169010200441b0817706260c8a0b4cfef02d140a62f5901185463bba807c5eb207140260b281a514a22cec0b7c2f1068505a60b4903f02dd2f0e07590448caf02341f441698cae05bc20f842302d22f4c5e18ba50c0640061138b7e978702cc068865702de107c80881698cae05bc211816917ae2f0c5d486031d3b089c5c14bc38166034432b816917ae0cfc1a88bc282d3195c0b7842317c6106c2f581691d3a1614800860317aa2e8c29a857506222792800c16f084617ac74e85850cae2f8c0b482890836107c205808100c6169c2cf851f16da14d479080b502da3e264f1855313c93c86318870f0d3e18b438f86ad1fd614045ba84a50aea40da74ec65702de106c74e8f2117aa3bac5df4f219e42195c0b7842317c605a420f85eb0a6a3e244f085530b0227927c4c5a70b3e1452790c31102d13a7632b816f02d2106c06880b31d3a3c845ea833f06a22efa790c16f0846167c20f85a70a3e195c5f180d1016614d44f0850120013a7632b816f08462f8c0b482890836102c06880810166018c0b680b50c621c3c34f8661201e076c2808feb041e40245ea416982de108c32b81691d3a3edc3018b909d3b05bc21185eb02d2161432b8be30836107c20585a70b3e147c81588eb02da278c280902916e9278e79089e291d73a74146c283051a2dd2311c22716e105a632b81691f6e23ac5c841698cae05bc2118be30836107c20580d1018a020405980630b4e167c28f8623209a412c0b48fc516e20a347c488a50c1505a60b481a51531412e2f685eb011e0fbc202904aa09b2e5479a8bd504963c8419f82bd13c5412e4e88557139d188e32b816f0816034404080b302da05ac825862302d23f145c8833f06a22e3a0b4c65702de108c5f1841b08162a840b48a9ea097195c0b7842317c6106c2058b95170205a614681688c4700dc1f780950c461c8435789aca0930b64823c5351341195e7f78656a08b01bc14980d2a03b2fe460385352039410e55a8fc5172d0d1e2d3859f068d282e326866b141540761d385a70b3e40745c150418bd6104481c8ea69dcb02341f48365004a0f942f5829301a603ac72a46578cae3b940b7503f816612ba32bc16f0166195c81ec40b095d3ffe1508ffea0770d2c4e34bcf8bd63bba32bcbcf050e06b40b780810166018c05a862f0e42193433586572076282c7528beca077195c0b780b3201b1eb42574f05816612ac25882a11e0a0a4c7f985690ade10c27f8c22b18091ebe258842a8f5b107c2118bf68caf05bc0598657095d1c8e335864d0102004400981710e0b0c7c1204657979e0a1c04081ad00c602d431787210c9a19ac3918a0b0f5a01bc318870f0d3e0c4c06887050482094432b8255174d195e05f80d100de02040d68063016a18cc37e86870c621c3c34f862f0e42193432b900d17cd195e040801102e2195c5a047ad8e46152c1d38bcf050e02040d68063016a18c438786610d3e18bc390866b0c9a0c4c05985a70b3e147c5058b811e6a076c1078f210f5a1ebc12082270656278c1288ba7138a39f45a08be70cae00440b84a0b86260a1c0d6808114151c8e0b785eb20761c8c7f88bff084640e61508eee9fe305bc05990311fe11c8e81d903916d91bce37987230e5217da81dcbcf050e02040d68063016a18b438f86ad02de02cc81d82931fe22ffc2118569095615bc5fc9037896210c27f8c06f179e0a1c04081ad00c602d4318870f0d3e18bc390866b0c5a1c7c356831302de02cc81b8feb135a13e41f583d107de3fc43d98245095e094405f8423015a2afa81dc3a702de169c2cf903917fe108c1a3c297068d) (q (ReplayFast.packedGroup 6 0x2d8c8078059017e02a2311cf4b1715186e113831087bb06b45eb4323862205bc74e431182de0aa45d4416f82de103c208840d20aa186c753416f85520c440b78603064601f6113807c82df0aa42f583110b0a05bc0b480b306460f743118fb7167219b2311c32302de089c81a8b8487bb0c8c15485eb062216140b7816907ba3edc311866d97c62f4c5c88575142a1c12311cfb7055217ac188858502de05a4311841f15f9188e5fb8b930aea0c4c4ee43dd864605a40b78311055217ac2c283dd083e19b21eec5a70b3e2fdc28f87a486470aa40b78ba5064640fc5d643238552107c5d6431182de0aa4059831105460d0c191900f05c227f2191c2a906460f748144323974a1084814431182de0aa40b4808100c60c441918fb7201e3f842118421209e2f4c5c980b5062618bc390864d0cd605dc0078f3a864705bc18880b307ba0c8c0b7831111d60aa42f585890102018c0b78311050202d431787210cd619345a8816f06220f742b4829d0c450f76210900086230aa45d284211ffe198c5ba416f855205a42d3859f0bd60e9c188858502de180c765851f0f4a27645ba85010a9e29120b7c16f01660c8c18888ef1f6e2fd40b482a90bd616145a4816f0102018c05a862d0c5e1c7c39086ad0d4e29245f18b910aea0f743e1842d15562f52524c31111de3edc5fa808100c602d431787210cd61934316871f0d5a05a415485eb0b0a2d240b780b314922d461898b5094932e742ba8431096212ac5cc48ef85520c440b78169074e167c2d3851f0bd6161405984af175a3b243d2c57513b10c460b782a90bd64044154816f201e02cc1888323895e413a188c2a90102018c1888fdb016a18bc390864d0cd60c8c3d2831311d7089c5bd47a5855217ac2c48b508647020403182a91fb602d431787210c9a08e40b480b31f721e940bb80f101ee051457c431185520c441918faf04fe2dea191c31102de020403180b50c460f6c14e8ffd06450c461548ba3171a0f6c14e88ee82df0aa40b485eb11d63edc0b786030b0a2d2418881ad209e2f8c5c8841b0aea1c165ea853514910c460b482a911d63edc0b786030bd616145a48bf50102018c05a862f0c621c84387864d0cd61a7c382831116a305a4040817713ba003c157824096933ee45d989db148f153c4ee47058bd616145c68b9d0aea29242ab8b991fd6106c5ca416f91d6034405984230e0a413c0b78efc8e0b108c47580d101661c141a182e117911c1620e80d10552020403185eb148e3f6c3824a47883a23ac7db80d10552020403185eb17222e34140870491d70e9c15481690b4e167c2f58b9b0b0a147c47581ad17c627642ba8b75175a2d44280841b148a14d45b649d99492155c52348eb85522e6c14680d1010202cc03180b511d618c4387866113b20d0c76582d71eba01f24ecc2a917360a3447582390102018c05a83a70b3e169c28f85eb0b0a05a44ec8227170a2dec5c5841b06263c8479a89e293b30e9c2cf85a70a3e2dd47dc8bb30a022762146cfdf051a3b2a475c2a901a203145cd902b049e00c41d3808100c602d4316871f0d5a2d245d8842511d63b225d8c3e707d610b42ba8fdc9737108c1548f668fc71f8c1428b7496a303445a4cb5116e923be154808100c617ac7d78705816a0c8c27c866f8b121592154c0b305523edc149866f08161c145a48ff317362f8c20a88ee973705a40598afd1d4a2fba5a4c7050816104c477cc0117f23b9425547058816103c208840d20aa3a9c2558fff1dca2fb2337c2a9052602cc477866f055240643824aad88463002382c66f05523edc0b4806301022f5c3828b968cdf0aa414980b30cde23be0d690088cdf23bc154866f1dd640fc5e448ef8cde0aa414980810166018c4778b49016a18b438f86ad155a2e6c5ed8ea517a52e6e7db816901662ce62578afd97e22e646098a1506263cc45fd4aad9ffe3c145f848ef8cde0aa47db8169010202cc03188ef17ea02d431787210d4e2ab45c88be317b60f742558ee517a92ab631787210d4e0aa47db80b3095e05a40408c131732408c1ee8bfa91df0e9c15482931f6e40fc5ed816900e62e647f4831311de2fea3dac3ef0f6923be3d38b9a8cdf0aa41498fb7016619bc19083431dd6402416b82f111de27f419e808100c62e3c14480b50c621c3c3218afd1f4a054c59c49fd88422ef2423c84703a523be33782a901660a4c1a182f1067e0d14190900902d2020403188ef067a2ec420d89fd051202d4316862f0e3e1c8432a86a7094a12c41ee8b411606054c0e943dd86c20f724fec2a91dd627f2477c66f05523bac81e466f8cde23bc0d6904f083e2f4a477c66f05523edc4778169155a2e445e98be3142a3c745ea4aad85523edc4778bf50102018c05a866f02d217ac5568be50626276c2a7858113b92f965cc841f172519be15480b30cde06b40d5905115fd19be1548fb711de2fd40b4808100c602d431787210d4e19bc5ed8be308362f541b08be48cdf0aa47db88ef17ea020403180b50c661bf434386310e1e1a7c31787210cd6193405f829300de05a4337831302ee00440078be7048213e4128900a8cdf3edc5cc841b0c621c3c34f862d0e3e1ab47db866f20662e52828cbb700de0b9c7c0802d029523be1548fb702d2020403184230842413c4778bd317261c161898287016a) (ReplayFast.packedGroup 6 0x1f40598b211d4a2c9a188c079016612bc03c807d01660c4404683e9005e3034593431182fe01e403e88a701661f0418887ad05222e647fd8c128f8305fc03e83231fbe01e405980e10f82022447081830f5a03c407f82910f851f0607083a71e3601f45958b13164614040b447ad8bda1f02336c07d1fc917fe57b885116650c4603e8b2480f301e418880d1018a01f445380b3205a106c5928bf9030614d4016824f172d0c4660080798816034406580c502fe01f4059806301c201e433683230f5a3edc7e7831111c2060c01680f101fe086442683cd142a3d445808add0106053c05a8f810c620b5c2ff484d876e10923d6c07d00f219b4191817f1fbe2132336c0d1018a01f445380b30f5a3a9420d866d0a6a2fb2426c0e10816034406280b300c60c444708183005a03c407f824f0c160f3450a8f5116fe2c0456e808305b2053c77f460b881601f445380630c16020c05a86310e1e190c426853517022c0c4ec8ade909b018c5868aeb13b22e2a305c40b01a2031403180730c162dc457b808505b202d47808f588623038420580d1018a01f4453806316422cac50a884d16463ed47e2824b010a2c4454a8251016a00ec1f78f27012d01e606880cb018a05fc03e88a701660c444708183005a03fc1278fcf0aba086427c807908362774523c0e108160344062806302d2182c522cb0315be23be0418039029e3dfa03cc17f0622157406580c50166060c01680d1043213e41278fcf01c2102c03e806306462e6404180b50c5a18c438f870f0c2e1a7c1d78007103201e22aec0d1018a02cc0c1802d049e03fc07888e100fa229c477841b0aba27760d78b0d1606188e29a8af68abb3f3c070840b00fa229c031855d0c36020c05a86310e1e190c31180630a022c3457589d985b23d5a2aec0e108160344062806302d22ffc5c0860b1606157456f48ef91c2034406280b3030600b412780ff01e203843e1c07d06463f3c0318c1317322e145838ae50abb020c0ed82d9029e157230dcb9d0a022dc2188c07d114e2cac1888fb70c350c4603e8b2b114e2c4c188861b909a0c9620d8b26862301f47a4417f80fa02cc2f682970c360a5c03e80b30bda0c443e18311064a01f43da88ef13b20a5c2b4807d016601bc7ff90451cfa2c8415f817e93b30a5c1888569064a01f405985ab0b3e0d1c0388e7d02ce0bf44708f8c91df0a5c2b483a7068e40fc47747b58bda17ac0448087011a2a5420287b5164523be03e806f0166411473e82bf02fe2c9a188c8ef06222ab2477c07d08460c8c210840b019603147f782970166018c3368b2101060a1c4708183016a2c0407880ff0c622b74387814f0c8604ec47782d916fd0c46211841d17f627647db807d08460c8c20580cb018a3fbc14b80b30622060c016821909f23d4c0b4431193b23edc03e84230646102c05f80c51fde0a5c1538b15050e0c440b483eb07da0fbc27c8b1f152a159402b80ad057a2ca41188f8493b3108c20e8bfb00fa108c191840b018a0a5c05989d9030600b412789dd050e27f61458b7093bb3fbc608816893b301f4211832308163fbc589828b02d213fc5944325852e01f405985ed064a186e58e80891d9e060c01080ff0c361a9e2118bda864b3fbc14b807d016617b435383250f872c943e0c0891d9e060c01080ff0c371f0406943259fde1a9c03e80b30bda0c9430d8fff164202247678183208a03fc3e0461b9fde1a9c1a38a15064a0a5c2b4861b050e020c03e80b300c612bc1919055016a18b438f86ad0f862b3c5c047c38ade3fbc03e88a707a210b2192c2971fde1a9c2b4856f0c360a1c041807d00c6103c81f8323016a0c94316871f0d5a10b45938bfb07d602241f246a780fa108c1918421083a102c06580c50c360a1c041829700c602d4318870f0c861a9c47787c3155923be03e80b300c62c844708183160200b407880ff15ba053c09d82d71f011a9e30d8083050e01f421183230816018c05a862f0e421804210841d018a0a5c47788eb0d4e2fe2477c08300fa229c059806316422dfc5f6818303b60f5407880ff002a00e456e48eb80fa108c191841d08161f0e1928bfa8c3701f405985ed0c363edc58a80891d9e060c07f87a5208a1f0607581a08f4b108c5cc47059db2185a2a8c07d01662c745c880890aa1186e14b80b30c360d1c2b4807120a62dc47528ace8c371c1414b807d018a107421184210c3619b4305832305161a9a382c0d701c2410a353c40b052e0c94556466d80fa02cc59085511725186e03e80b3162615445b8460b80fa02cc5918b950aa33c340c1432580fa229c1e88310864706bc58388e1164d0c46042806302d202d427c862d0aca1c7c2b78eba85532e547da8b5e82d3018c042860b1fd501f603e80df01c22ea40b4807d01ba1f020b7cb7b17c6169c2cf851f17a61404522416980fa038406b80df17522f5c821831300fa05a403b880880fb0c8c03e41678aa20c9203ec07d02de3d7c603407d85520c440b383230c0601f21eeca150a3d0c8e0b782a90c362e0c556900e82cf05bc5eb832302ce05bc15481690626276c2f58585148e301a191c3231f6e05bc5cb416782de0f74040806306220aa41918fb71fc202d431787210cd619340b38bd702de0aa40b4808106261e9c0bb8175001e03d40c2824104a2095c1298ae3156a))))) (q (q (q (ReplayFast.packedGroup 6 0x102c2108f13016a18bc390866b084602fc14b82c304a202cc1898bda816709040ed8b8480fb108c03e82d7017e01b403c8143003601ec543407d868a108c3538fd7164d01e605980790476037c14f833f06860d1416b82f100fa0a34528827f08361eb2146c07d01be0a3403c407d80f2037c059829f06860b8419f835907ca01e406f80b3053e0d0c17882d7067e0d147db87ad00fa09fc211833c87cb01e447580df80f202cc06f808d07ca060c01783e901a2106c19f8343068a0b5c13f40df80f202cc1f28089030600b478583e511c201e406f807d06790c4637e863c80fb08ec03e88a7114a14d477340df80f202cc06f82a3067e0d0c1a282d704fe108c814427f811202cc0c180f11d9e06144708ac9160d08fe2118346847701e411d8fef047e09fc146c55d0c0509fe03c823b1fde08fc059829f06860bc416b833f068a3edc046827f1d9e060c18887ad030a03c420e85ff05120cf213fc0b300f23fbc331823f8476023405980df07ca060c01783e901a2102c20e828d0aa108ee7f7807904fe02cc14f834305e20b8419f8fb711de0d6433680890166060c0788ecf030a01e479f834305ae0cfc1a2807d114e17b43d688190bfe0684144823f04760cf440487e10846029c15e84c1100e203c79c880a8cdb01e4059833f00fa229c3368b1504fa08fc11d8b1702fe15a456d82bd0ebd23be03c827f01660a7c1a182e1067e23bc1ac8311811202cc0c180f1005a3b3c0c28079053e0d0c17882d7067e0d147db806f00c61eb440c85ff017e102c0418ed3016a0c4457748ef80f209fc475c0b30cc70a7c1a182e100fa2c6a13fc0790b56167c13f866311c23fb43f1cfa11eca0d4417c466381ba01f4587427f80f202cc2d5859f0cc609ec19f8343068a0b5c13f808911c23b3c0c182f9030a00b40788351049e1f8c2ff427f80f202cc13d833f00fa2c4c13f8f6f162d198e331807900fa229c475855b067923ae331840b00f2037c814466380fa229c06f807907ca154414d82a3065e0cf4815853516d1154604480b3030603c40168ecf030a238403c8063067e0d0c127834505ae20642ff8083016a18b4318871f0e1e195432181cd02762bba1f2c55101bf01e403e80b30b56167c14a833f06860d447ba82f880f301f405980df163a02240c1802f07ca01f406f8079114e198c5bd8fb7172214d45f187c397b61916211900e8c47018c18880b4864b102c2098fff17a50c4603186310e1e190c7c5813a81bf01e403e80b301be0c440378fb7148e15741928edb06450c9604680b300c6188c19281831fda00bc07f83e907ce102c20d83eb175a19143e180b501062e623e1c62d0e3e1ab460087c18aea10b2322c063173a2c344778aea864b01f40598325095e2c9a311c0b311c20c9432b802f02890c9603e83248abb1074807431180f2037c50a83cd06224004783431180f2037c188808d016615440c1802f07d2157420d8c00862301f4059841d0cae00bc6068fd481bf01f445383110c463edc33688e113ba0c443118fb70cda0224059818301fe01e47f688e11f9e037c031864516062b7c5ca8039029e020c3e080b5081641045fc47c180c63ab2322c3110c463edc33680890166060c07f80791fda23847e78063010a19143e180b48c8b01f44538fb7079e018c316871f0c2e191429a87c115a11916316871f0c2e018c3e08aea8c4701e42a888e111d601e406f862316d23c1a311c3111fbe01e42a886230c8a1f0e20a8fc88c8b3d8c1288085011202cc0c180ff01e23b3c0c28fed11c2018c05a862d0c621c7c38786210c8619141138ff901262a7c1348f428c8b018c57c8ad313b22dd2311c6451491037e188807900fa229c06f8fb70cda23847f6832f13ba19b404480b3030603fc4708fcf074e3c6c0318623148a2e52311cfcf00c6021405a862d0e3e195430b807d114e23841e780890166060c07f8ecf030a1f0c29a8f4f1696182e1a581cc879f188c586432f974e2e3429a8bb281bf0c4403c8fdf01be2384475807906223f7c06f80890166060c07f80f1005a23847f6832f095e0c447ef807901be02244708fed0166060c01680f101fe0cbc7a380791fcd0cbe068824f0c15037e1d3859f0b4e147c78d807d0bd62cac5918b130a02037c2c2832f13c5037e042807d162e037c1e7431180f20c448078079136e198e03c866291d706bc0d48aee8aa301f47ea431180f201f40598063018a032c068840b084610847f78323062223840c1802d01e203fc1278a470aa22e945f68b0115ba02140a780b50c621c3c321822702763e2c5bf455180f2034406280b30622060c016824f148e03fc470807d08460c8c0658551043213e44754a479fb63f845c648eb948e30141198ba88f873fbc0318ad115ee1f0601c90168aa301e475480791f5e3fbc068831111c216ac2cf82fd11d60d5c0b3431180fa05fe2118b2680f301f445380b302fe01e458e8be30112060c01783110a6a0f965ea83e908362f6a188c0790aa20a445c8407982fe02cc2f685eb00f20c447db82930f5a19b404683e507d2400c8224311862205fc7ef807901661f043d684af0f8529265c5822b182d1f0e148807d0646304c7718645811202cc0c180ff01e2238403e88a700c6021420a853516e22b4457b814f05b204ec32286fd0c6602d406e8b328f83) (ReplayFast.packedGroup 6 0x5be2f685eb080a06743d3831302861eb416c8b83166205bc54f47ad95de2c140b78a928f4f2e5c5998b7115422bdc1f7818905b221ca3d1c61b02851d7e03e80cd0176031c06081b90ebe093c3cfc01d00f615423afc07d03721d7c2a880bb018e3ad23afc1b90bda17ac202819d0d4f2e641898ab9168a30040b7c18907de21e20a1c9a113320f444cb4041810201f40d180cf1e260d1c78d8fdf02862f545bd8be317a63db41b086a715fe03dc0b78535172240dc7da8b570082005430087210c5e02d406c8f0882df167c5bd80cf068e2f8c5e9850100f229e42d3851f0bda05bc4f0816b11463b340cd46a7825e401a0a1c59f00fa033c1a385a70a3e033406085ab02862e045ff8f350f3e05d60dc8bfa828701f406783470b3e169c28f8f130102033406085ed0b56050c17e87a302ea08e47da8fc50496093c0ce825103aa1d7c3d28b7f15ea2cc48268b4d06c203dc0c4804101b2005435380928f4b0b64579822516151d7e3af90131e821d7e4cf89b502d621d20bac59f0b4e147c0ba875f16fe2dc45c483130a6a40823d1c59f0b4e147c2f68b8b161a2fdc16c8c1709fe267c4da8fcb02d63f140ce88748f3f0bf458182d9133e26ec18983270a9e2e544d58f2513791d7e16c875f06262bda0bac1750e470c4c823466380f229bc1898722828701f40678347019a03040dc85510cc61e7c5cc407d80fa01e43d18a6280fb01f403c87a314f101f6040814300fa022c148824b04a23f147da81ad0f461e923cdc79b0aae26fa3d2c0790aba29fa3d1c07d01160a443cfc66d049d157603c8a8d082a29b4033855c8f3726d44dd83d113611e66437832710e119b60768642828701f40458291049e01e433680bf0286190c531414380fa19b421080bf01160a4412780790286190c53c466d81160a44127802320a615a20a1c081028601f40458291049609447e28fb51e2640943368347017e022c1488643049d1a9e7b986248cdb01e42ae8a7e8c87008c2ffc01d00f5157603c8a6d150629a452d828b00820fbc06d816d9f82025a03ec5a70b3e01f40a1863d035a413c5ea8b7b17222f8c75285350a3e2f4c0b7850102da27820a1c55d163a050c191455da09e050e752823e80fb3be403e81430c7a190c2ae866d0bfe12bc5ed466d8cda3a945fd466d8b56167c17e85ff074e1a9c257866c8bff107c2ff46a78626268429a900d1825157632181430c7a167c03c85a70a3e157453c8bd516f62f4c5f1806b01da140429a86a702dd15762cf81430b4e147c321863d0b5601f417e83130aba2e045818bff1e6a0b644cf455d8c86050c31e85ab0b3e01f417e80b31df215723cbc86f065621da3afc2d916022c341e7901a8abb0c4c78d8f130ebe1e5c5c58b830aba2cc23cbcf1303b60b645808aef160a2c341e7850101ca2d523afc59f0b4e147c4d0899f0a6a2e2c81c8bf68e4701e45368a6120922a32321c1430c7a16ac2cf807d05fa2e445b88af705b205d47528b988c370ef41ff41758b4e167c5c9851f0c360c3c4cf41438b56167c03e82fd00f217b42f58297028606fc58e8b2314c62c4c5768b2500d603b416c86430842034c04381750f69190e11f8b26828701f40a1864300e2108425782970b56167c17e85ed0bd6154407680d3010e10145ed83130f2e1e9c3d987a3160e0f4416c8b808c8716ac2cf82fd01663be411f8bdb047e0d1c1898f130bda1304321466d970a0b64583464388162c1c5c28b45155a03dc16c80e5133602d431786310e421c3c326864302e2071409d455180f22a1a0a1c2970b56167c17e80790bda17ac5378b91172a2dc457b806b01da0b640a1842101a6021c3cf879b02eb10141e88798828708fc5cc407d828601f431e81750aa23a940598bdb1d4a0e9c31e8ef90cda3b8c1898ea5074e105429a87b114162d14390862f016a0394796466d9d4a304a2a8c59f0b4e147c2a880ed00da19b45ea8b7b17a62f8c3df85010a6a1a9e4f0816b11463c7c03d466d8cda12bc5fd466d895e198e1898c130a6a407a31ecfe3037d180e29a8f8882eb050c03e840b01663be42ff8ea51e2605d45ea8b8117da0f945ff83130a0202d431786310e421c3c3918f9082eb01f477c81430aa217fc7528f13081602cc0ba8b7b17a60a3481741759e26102c05f83130c7a180c4ed85351696039405a862f0e42193433589a702e918f680e8f2c8c070c4c2cf85a70a3e3c4c20586030a6a282c4f087210c5e02d40728b310a022cfa301c40b017e01b45c58b4b03b6039405a862f0e4219343358241048e09441e88eab02e2000c07a8f2915d62afc0298ec48bff2fec20580b317b62e146098b451802019c2aec0e51f7e282a2a8c0790b4e167c5368a7914fe2a341898535150e3a9428f901b14f901f614b806d00f201f41a38ea5150e03b4069801900f22a1c036807a80fb02cc211807d168a039455643e597f203945a0428d97ae039459d427f80f229940728a8282873be413f83e500f229bc5ca8b9d082a2dc4033806d01660a3405a8143172d0fa675a8aa087cb12bc5cc428d973a10545b880670c621c3c34f8be506c2186c1d7427f80f229bc076806d052e1e9411dc0d3004e05120a1c0db1542037e0258ec4816702cc143828516f502ce4fe8b9080fb1084789842308163be405a86330dfa1a1c5cc807d164e)) (q (ReplayFast.packedGroup 6 0x3b475a461b8826409a1f4c0690f561d740fa8b5c87a70a1c07681ad00de02d431986fd0d0e3f5c16b85ff1f010f3e07682a51f6e01bc5998b97204a0d365c980e500d20d841d7869b0e3e1ab421683ef07d10aa603c8a6f04fe2a0c53e8287081a01a41b08f1684d32f6c5fd804104d215447db85ed069a0674154434d81da3bca134c0411f6e3be42a882a5079e09a414980ed059215bc16182511f6e3d4c197904f069a02d4316862f0e3e1c84356864d0cd630048278fb717320c4c7d18245001e10b41e8817684d33edc7a983cf054a0cbc1a68268879f0a4c20584130c7d0d36076806f069a2d0c06c8eb515690d36076806f01ca036c79e432f80d22fc2152c4211ffd09a6076904f1f6e3be40b382bd016a18cc37e86870c621c3c34f862f0e4219ac32682931f6e01bc5cc831313f6402c27c851102df0ebc5f84167816603b41498fb700de17ac1638eb504ed01060b38b13008205bc58b41d18116393a0b7c2291651059e0b3804106ae2cec0b78be31746169c2cf85eb0b06145c5ef8573069a28220b7cbdb084617ac25780cd1ddd059e0b780411f5e06b404085ab0b3e0d5c0e880c1019a059c5c08ba717fe2d04033834b01c62fec0dc82fd16063dc416c89950626156c2a78b95137218220b3c1d1019a0304020835702de186c0dc832f04960a94134816716623d3459a416784a216ac2cf82fd02ce3ebc0d68081079e0d2c0718f7107a6191c33c8af500ca197a33ccf7100ce197e2a786088c8f197c5c543cf8b56167c17e8b751fb20d24342432f8b56167c17e83571f5e0cbc1e78b3116662d2c57782d90e450f3e0b381ad01020d2c0718f7107a60f3c03280b50c661bf434386470a6a2dc416c86848c8f06b45c58b9d05b23f5a197c32f1f723b7230dc0410c8e2eb22f1c9c7048314d460941d180820d5c0b78faf035a02041208b81174e2ffc5a080670696178c5fd8679174e2d0407180810bda2ac40ce82a50312034444384ab0ab612c40e845e3974e2d041a58bff06ae17ac5ca8313138e15762a7858513910906020835702de090430d86470aba178c03c817514c91a1618789948bc73ebc1a58685095e2e2c2d3859f0bd6107c2c28b830a3e178a342c34b035a02043428679895e019c04580d104960944134867904422d8a342c4af0116034412582690cbf08845b746478082191c329c1750aa1191e1ab85ed033a2d141a58ab903120c3c43b461b975a191c2aed031054b022c2f58edf04950906020835702de3ebc0d680810b4e167c2f582a50cbe186c332806b0482021c07480d3083e1614789851f0ca60c4c353855d0c5e1c84335868503b6282c5c54685848e14d45a5834b139215dc60b4653973a2ccc5cb834b0bc715d45044241808205bc1ab865f0bda17ac13a819d0d0a194c020816f06ae197c2f6819d0d0a186c25781db00ce0c4c7d781ad0102107c12087210c5e178c353d01d17dd090618980810cd6282c1208257157d1a162f5827516662a841a58189109e0c5c43b466580f22a345378a650a6a0c4c81d465f9f5e0cbc5ba8b8d1f722ecc3d889c70656282c5d687210cbe3a947ae8ba482df01040b7829d0cca033c5e746658bd6022c14e824b049e078413c8023003a01e4332842301a603a43318a728ccb2eb4762866380f23d54536416f82de033c066856900823fd2329cb3115ae2a7a0b7c16f085e2fea323c07902ea29ca31ac6330169186e02083570aa205d42f5827517322eb45a28ad7157105be0b7842f170915762068f4482eb012c0358ec482df01040b78faf02ea10bc0748067035a02045cc831303b6180c31787210c9a19ac12082511e4615740c28fab02e1180e60085e3881a02d407380e516691576074806b0bda3c8c0cd80fd028905d62f685eb080a067421786a682df10bc2a8404180822ca4589807914c608940598b1082872f5c5ea85ed0bd62a9c202819d07de0624448404180822f7c5bd807914f208945ab80b3809e286a03ec04b143501062d5859f016601045c0817505fa2c0c16c807d02862ff203ecbff0b4e167c18989a10aae145c4cf404180fa0334060816f049609442f68fc5033a3ed411c85ab0b3e05d417e80b3008202040d185970b4e17ac2ae84050b02145c27883bf0bc6180c3cd832d0f5a0b645c1904b2099180e2f58581180e2afc60b83ef142505be03e85ab0b3e05d417e80b30082198c2d3859f0bd605bc2c085170f4e0c4c30185eb0bda2e2c58682d90f450aa65cc831318262d1455c8535031221fa0bac07d037202cc0208551019e02ec06385a70b3e01ec00f8ff08167020403e81a3019e03342b684f901662e045fe8067051605d458180f705b2050c18981db041e199433086d50e1e2d0432386530d0a04ec0b881c31fad050e11282a8816701f406780cd0ad202ec06380c100f217b42d5859f0bd61d7c17e80b31f6a3f14125824f080a0af400e819d02861e9403d8a6c8287059c0a1816b0f3102ce2d5859f0ebe0bf403e80410102068c05d80c100f217b42f580b302de1e9c189863515ea29b45c18b3100ca03dc025840d01ca02d431787210c9a05c40c2861b015518d605d80c700f218d416c8eb514c118d60ed8067019a033c2b684f9034617b42f581431342266410783ff07a6199436a8635016a0ef413f47a78176031c03c8eb514dd) (q (ReplayFast.packedGroup 6 0x19f416840158c0a00522fec5fd002918b607b80651dd105c60d281708c3701bc7c046078b9e3a7a301c08b1ce902c604380b0815b021c05644f18b6e13c210bc06f042d0f8e04683e287cf02341f3421f80de087a10dc06f043508660378218843b01bc10e424f8116093a124c08b0491092e045824a849b022c126445d8b7211720a4c06d0291052e036814a8157021c05540a9810e02a2057c087015d051e0368146828b01b40a244ef8b6e13ba27bc5b709ed13ce2db84f289eb16dc27a44638b72118a22fc5b908bd116e2dc845a88c316e423045e58b6a17920bec08902f905ee044817a830302240c04041879a0102300c08b15850c8e0d683228bff01e430345e38b9e18322aec06f1c6d156603c8a8c87d301e454243e580f22a0a1e9c07914fd0f3e03c8a7c877301e4539434d80f229ba197c07914d10c9603c8a64855301e4530426980f2296a122c07914c5090603c8a78847f01e454541778cb207320b8c08101ea061c0b84143809601b476241338a920ffa06fc053024502d603883b880f71b543444041800a16ac2cf804111c21f8a020c041000a0a542ac83428083001405a8ec1028603b4020808b0bfe2b0a020c143000a02d4760807b008217b40ce80ed174223e4434407b800a3b0406f4041800a167c2d580b505f206dc2f685a70bd606740208ea5047e147c19e863d0a6a2dc45998aa117260624280889b07a210144474041964e001414a859f0b5602d417c81b7067e01045a285ed033a03145cc824102662ae2020cb45000a050c2cf85ab016a0be40db8ec100f6001405a8ec1028603b42f6819d0bd62e3c5d088f910f608f4020885280f70a5407680d3081602141e88b8517322ae4033828501b23ca401a807a828702d40b341338ad2062415e87510e9502d6002829506a20cfc06080c7017606ec0998005052a0d4419f80bb018e050c75a8005052a0d4419f80bb016a0b0a0a1c005052a0d4419f81bb0aa104ce3cf8ac2816b17ac020c0b304ed001600280410266059a020c00500f209a40028079048a01040bb8fb7148e0d5c002813311c201e45398ef714c229940d7834b0552297c0a6814300f223845308065010a3b3c0c281cd0cb61bf431980b5081612bc54342a980f229bc53985eb1ec2296c13a8257061a233a134c13314f109160998a7e82ef001447085ab0b3e0bf40208357060104ce099817f00d617b403d8ec5017605da099c0ff1d9a3032022c0f3029a04ea020c041000a011403c8a7902fe01bc50c4045808201bc002804501da04ca120c2411731060e01783a4808b0104002807914fe091454680791f6e29bc20a828711c229840328a650352021413f80b50c5e1c84300807911c22984032808501122a1c0da8ea503061cc453e80f101fe29a41b08a5f03ae011400a424580f229940d4808505263edc0378089054a0aa427c856d0432033c016818282cf01e453b4041800a010403c816714f105fe02680890bda3df20bbc1a11d9d010600288e10b56167c17e804102cf03b40358133811217b403d8eb500360134768404182ca04cc470808900f229b453f8a6514c20a2c0d482d900822a3429a8a6f0522093c0168c0d028706d45434041810a019c03c8297150609fc20680b50c621c3c3308041041e07540ed824f14dd010614b807909f215b42108a8b09fe29f2002c005164601047db863d054a2c841b0841305422c7458a82871df22c9458780690352039405a86310e1e1a7c1d784f902fe15b2002c16717aa01047db8b91000a1f0c5f18535167601e453c806f01be050a0b3c00506ae01047db85eb02ce2e9c5a08b9506960c4c4e38bfb0c8a15745ff416f83be08020b3c041000a0d5c0b38fb702de09a41898177048a01bc03d828d817602fc25742698bd616145c68b9d16662e5c1a58575061e2722122cb9906262eb45a2834b0bc505de2f685eb009a012c78f805111f2101c43d887f07a221e20b7c041054a0a8400281ad1f6e291c77c85eb201e108c5cc832f0c0618bc31887210e1e1934335869f13f619bc152832f09f2186c0b741679f6e01e453985510c8a1992002c1770082001403c816714f105de0bb807914fe0104002816682ef01047db8ef9000a05dc0b3c5eb0b02059a0bbc1ad1f6e2fd403c8a8d14de105429a83130f62282c390862f04fe02d2002c26900820a4c03c8423054a15a42b6856f09f2001453c8bd516760c945eb828d17a601a41b083af0d361c7c3568431085a12cc1f68bd907822f42002c041052609a421185690ade0a947db8ef9035a00145ca8bf907ca2fb41438069081e02d47b4862c800b06b4020829304d2108c2b684f90ad215bc1528fb71df20aa4076861b079e0b0c128834d050e0c4c1e9800502ee2d0c59f80db06c22a641d78f770d3a2cbc39081d70cd63e8a0bbc28704a20a9430d82930ada13e407280d91fe60fa41b081d71f4619cc35183ae800b0c4c14382510c3606b42b780b50c5a18bc38f87210d5a193433582451f46003c00281d702ee0f440b6842d07d32d8c1358ab487a70a94211806500d21ccc58081b920890d3630d8fb700de2ccc1a68b96879f0104152861b1f6e3be41498269084615a42b684f9035a0aa42b7806f0b2e169c2f58345057a02cc27883cf06260fa41e9863f0c8e2d0c06d8a988c8f039406c8ab48c7f) (ReplayFast.packedGroup 6 0x1ac5a58c3b029a30b25a5c06d1696056466c4b51845634d25a6c06d00d631146858b4b8042005c0a781530252339a5a4cb451b7636ac27d8dbc968b2d1470e84fd1c3d2d1627f85011c6527664ec86d6968717ec353c6a70e5d2d061108c60966b2cd473d4b0f82a6056466a4785961e1ce23abc7850ead2cfe11382231ae12cee2a384f69673135428d4b358d821b5a36ec5410db92cce24f845a966302fc05e856c965f0d941f14b2983d6085a593c3730b652c96142820e963f06743d580ff18192c7620e837307c52c6e32686d0962f1fdc432811712a92c3e3a681170eed1e160fa8784847701b411d4b0d8b7e1762585c4871d412c1e26584e4960b126c26046f39412163c2c686f30a6d0cf619e82a30ac92826504848c960716f42ec4b018be62bfe0ce819b00a602b257ec4d509dd26562a784cb132a14da57cc54d099e14da57bc549014e09d257ac389073600ca0c1c01b030502c602b80b095e70a9c2bd46758cea1c0a571c20d1b451dbe571876e95df1b042354aed822e2aaa575caeb19420fb464e4aeb87de0fc46934ae58b9e1792571c3170eb52b7e32f844895bb021c0138019011204a40cf4adb8a7e17d256bc3d11c692b4e250840495a3121422d4a95810e022c15e8a94959f17cc13a4aad810e02245564ac999c206246404ac3865a391255fc08d010e101255cc1f5156b132c2734ab18a66176a556c49b03391dee3528aac8e9f1d3c39e81170ef52ab63a783190edd2aae21b847508952a9e2e6813708ea045c2358e8108951a960438027003202243528198954317cc0ce4a9f803200a40fd4a99866a09da54ac54304e92a3600c802904011c765468d3e85bb0b7439546138c261c72254c03716fa3e9c2544a93831a32aa546ccbd0312354a545c29903ce0862543c29315052a1602b80ac83db07b40f785b29507077c10c4a7f81d609940564a7d8522092253cccc5007e33da392c7250e2129de2658e4a94e739242ed4a6f899613a2536c3ef07da3232534c8090a7129962bd8a638c1e1c62366c6cd091d298602c812894bf194431380948dcf011c3734a5b81160a6c0694a51853e085a524c0f301ee31f2523c05d0065291626d8a198ba616ca04fc2bb0a92027c13a4a13882e13ec1d7414b836204140a54a0b85260b1a504c6610e5e1b44326854f0a6e162c2fb49fd84de0b2e07580ac858b0b2c05e82c493f7128405381a093c7278c299852f1311278e4c98531130d277614a834293b726f435b89d99c7e17da4e4c32106a9271e2388e8e937f132427349bd886e11c422546e18c7a1b824ddc47113733dac25b86650e5d26de35d872a936b125c22d412d8ba21792093c12d0036049a4d3c54f0bf1266e2da860d1333167c2fa49978b5a13ba4cac4e511df19d437a48eb8a7e1622467c5a70be9229e35c86e309ca163c22448a5886e1ae422448a38b6e17d244dc0a70811223e2a585f6910f11dc25b487f872e118a43dc39d09e914ee2a7853a90ef0e5c73544b9839612e243ac12108c121ce26c84d7006521be15b8bea90a7121425e484f857a0d5a40cc2bd0b09201e042807f100d203e04280830f81202638a86f4900f109c1fa47e39d0e1f8636787c38e2a17723e0c4cb0a791efe21c8492882b021420a86728f6b006c0fd47b380ae02aa3d8c3d70cae0d9472a47ad9e661a72310c03f00ca036404980451d6e1882049c18f01250cd62db820080f70a041a58f7900f60cd23d5c49b03411c1601e83af0e0a2df23d3c04b01551e960d8810502f51e8e2a484068f3f02fc05e85688f3706bc16c813a8f33036c02183f3012d14360178101020602d4283c5070a1a16ca3afc5b90be91d7624f85f486db0dbc1b685b28eab020c1438ed68ea312641ff474b88721232399c41f01691cc603681b701a51c9e01b83f316fa1c8e7d380948e430fcc216471f8036395a38bc29705851c3e2a085f48e1b150c13b46fd83761bf2384c4b308551c1e1ae83ac8027004c1d746fd8546396a314c03701ae18a237bc3f301291bc625981ce8ddf16d42fa46eb8ce61d52373c44702391b961b180b48dbf13e405a427184e217d236ec49d0be9080e0f282028dab013c72b46d389fe1b161ae83ae8d7b108406946b585460d02355c3930a8a39dc2774629812618a4121436986d20d9c2d943fd80aa09c41fe80ac8d53013472b46a78cca12d2352c129093e067217dc1530c590bce17985a505f5188e037862282db01fc0b6469f81ce1f020b4c41302d11a6e070842a8d3301fc7d446938b6a397a347c0591cd101160d380448d17103c5f344a980fe12a2344c05903f517a62da85e8812f01fc04b42438106090a0b9c08102e50ebe03483ae812701fc04943d9810a0f621d6c06907590ec603483b0841f019c107413d80ca04f209fc065027d04ee032813a812b01fc04a409980fe0262123c083048d1a1e0368ba08d0b1c5c38646818e2e1bba33ec7170d8919e638b86808ceb1c5c37240158e1e005231dc70f0c7519ce38f90048bfb1c7c2fe466f8e3e1a92335c68f0ce9192e347864a8ccb1b7c36e46618dbe1b4a32fc6df0d79196e36f86aa8c9b1c1c37b46478e0e1bc2322c7070d5118fe38386e68b271c9c2c9463d8e4e1baa319c68b0d6918c6345869885a31bf4168462f8dfa196a302c7210d25164e384859285a3)))) (q (q (ReplayFast.packedGroup 6 0x2e7629f8b9c9da714fc2c04ed18a82160240cc54310313ace2a185809d3b160433c858694e729cc5834adf9cea3acc76446bf8d7e22f2374cadf0dd139ae7358e9c9d33128474c4ecb86fa1b2a0cbc19704ed387e70f85d89d93155c2e285f69d8b0df4453488f911e1602760c1f51c953afe18d88c09d7716542cc85149d6b22c418f885c9d5b0c7c42a4eab863e219231ec63d0e213aa67dd85889d4f3f442c44ea58ba60be235fc31b1271058609b86bf0c96058274ec84b06362162747c4890c192c9e1b88b269d1b2d0428c8587179223f2740c47308fa28ea5cec031003e2e7273ac4cf0aae14da735c31d063e22b25cec37306ca2e72734c557126d398e2a58580994f329c1f14e5f95ea13ba72dc54b0b05393e1be8dd49c6f0f0c02883c89c3f1c4c3418e349c3b071c0e1883a9b7b047c0194815902a220a6d5c49d073e21d23e1c5bd0f85354e016802f049e034432b4ca1819a033c6504d4d83660cfa69fc315123934ee48f83151265349e5308c0d033d345e37a87151561342e1c9878299b30c245a94cd58b920cac2fc4cc7805e007c0944cab86e6195a32fc65f0dd1329e1b9836509dd07be0f781e109e1328612780310cad20262df880915f11f862de847d0fc21d2a5facbf50e552c362938b0c993b0e4c57e4c6189aa311a380ceb10e0215e262dc5c50aa617da3bac7750af608842814a31946228d2623c5cf0a2928c62a98a309467153c2ab8a32962b153c58a4c45883a1602365c4390f7e1b2c2244c3b9cae0f1a61bc0e71df530b608b8cc69853007c1004c17857a16222c2c41d0b09304e15d82789823246418a892c8e4b1c942ee4c078cbe1c6c58147658a9e1d92602c1f909e930061c983c697ff0af43c843a1874210225fec4ff0ec523be47784e697f716f47254bf98e26176240ac1c510292fc642e831d12592f9e0e587d296570a742c14b23860a0d52590c927063221aa413c477104d2c7e48f831910c52c562ab898c9627248418c886495332a64571c31d062a215a568c30317892a9e492831910d12a6642c83191229282e24d8b1e8eab06b43aa49db8bde2a624dfc52b15c5226e2e389da8a1b1084286416981c205a2379c54f0de51bde06d86f6900f10dc5534093807e024a3c8c5410b111c9e06d87268d3300dc34c478f892e2b420f4c1e917cd05ee0da817a8f07128444d477f81da282a3bac521137d1ad61958e8c8c8b06ec35a404580ca011203cc0791cc50f6e0408085164628545908083162a3edc58983db1656169c2cf86448eb306040178ecf019e195c0d980048df7031c03580cb095e15420bec1b502f91be6267853c8cc3108c14e80d28c8b140428f878a8a77109c25a43f5890a1312130c1df042d01fe29d879104c2021403f80830f0219843ba866b0da219141fa85750c9a1d62335c7810102021424846618df61e0c3c0866b0ef2121404080850a8a3a843c3878f086a203c24ac6f90cc21252335c081010a1efc368864d0cd6020404287bf0da21934322853b0f22098403f808307ea15d43acce4d0f1d1bee3c08081010a1bec36884908df714ec3c886450c9a201c335c7750a8a1e1c407878e8a77021429f878f0f0e203c37c86610f0238d43bf426180fe020c29d87910a8614fc3ac878f0f0e203c37d866b03ea098232dc5a30c1914ee3c7854f17e21d6432d87950a660214041853b0dea2fd638a867e8cb717cc03f808317ea1bec37c866b0cb609840fa87870a8a1dd4403878317ef12242624bf5810a020c29d4bf18a8e150c3c387910f1e203c2978eb10e0215ea5f7c52503ea26fa5f6c29304392fae016801b04012f9e16f821a97cb077c10d4809901217725f1c5d305f22f7e2d7851a97b715f4531ca630bbd2f662d882f897af3afc5be4bd5809e3cda5e9c1bb09552c960ed8b2497a30c543f5412b80b204aa5e7ce031c2e14d46e14a6f86fa29ba5cdc31f11812a4e5cd8a931a752f262e984d50a292ef625984308f4f03a43d3416d81b610440b64bb389ba00ca3b1c5bd0ec617da301c1e70c052ec602484e307052eb642581f510c919e616185430591159624d8b8c8ac7158c06885648b23154c2fc872b0cf21a0416d85910a052ea61498218974f015c0544a2d88ea11e423d8a2c974b11f423987ba974712840d04ba1893a118230ac6150bed2e760fd84f49737063c0c38ca6973319943464b978b4616c417e470f89321c3a5cac4ef172716b42304b918b8217725c7c7250cfd2e362a185f4971705540d381d2938327041a64b8980820f4a5a0c4d509e114765a08c5a8a3314742d08518970b16f42fb489b8a92226a5c1c665096d2e0629f84ee96ff00f45be83830c0a18625abc06d00d62d5a3d6c7ad01292dee0a68c4680eb01d476a4b758ba20bfc2f24b718402151c2fa4b6f80e201ac1e4470586ba1c125b4cd0f189e054c6a24b519a2e054c6a64b4b96d22d2c5a8877d16da01bc6db822b1c5d2d465a5877d16de2db4036806f16a234625b7c77d08ca2d2c5b6806f00e236ac1158e1c96db01c4036806b18ea30ec2328c6c96d3032c06384ac96c731940aa8c3496af2d545ab8c2700da01ac5aec14d18692d5e0368b5500d631025aacb5502a605646694b5599c6053c6834b4d986e05346144b4b8e72032c0638487095a2d3406380cb095a008400b812900da) (ReplayFast.packedGroup 6 0x1f2e1cb8b808f9311f473647c78c1e2bca3e2c06f1b411eee0a78b7a82c7038407281628f3b1e743e647b99ee607cc11c82728f3b1e7478e87c70b7e176c3888e3f1d921f223cec7cb0f3a14c480d87c50f7213545c08ba50f760ddc3d4ce93114a1c4a3cec07100de14642a58e45064240843ce8ac30f514086038806f00da40762e98ff90b5e0bf23e5c7cb019603242b447cb8f961f365a587cc8eeb1324394872b0e5a1b8c340860f0ee91f2e3e5901d0f8e16fc55887111c7e316a80fc547172613d2790c5331e41407603780710a31406e29985310f961f1480cc53f202f0e5c57e47a3814e1e8a7f9c49917ed3e2624e8f8890f7151443d409381b2024a77fc5471fe5100e0328efe80f706a403d4401880617cc2005013809e3a42808c2bb056a034a806cf15075d402e21d816b091d3a9e7538580a01333cc632814f1a3d401e13c8277056a093a609c09b1825401606680cf0ad1022604480870339101e043808d080d400e2d185a5021d400607480ac9fff135c1c784ee9ffb143c2d94801864e20027fdc1bb067d3fe62e9851a9feb11046064ff389b207dc27841ef83de093a7f8c561049d3fbe0d0819d01fe2982212c4a508493fb606783d700093fae26c8fe482db010c0b64fe99b0a31dc1118db88d771aec3a54b5d85d616ca5aac31511551f465aa8c4116ba309a134c3b90fa209a27f3c39d08113f9629f84f09fbf2cc42c349c1811a3f7a197c3b9000a27041974fe38522092a7c7cf8f03392e765ce83e29a4f03446934ec7864239126ecc05d09dd354e0668ec68e2f2cc438b4d27817e0b0a3e8c2050fa2095c1a646f780861bda650cca11aa6349a6d6c1e104991ed601687b498df36b463782271bb13f7e1b2803299af0f9c26b836509e930ae7ef8ce51856054c66b4fe1857a09e27efcc43187205646844c43829a053c621429b8536093a4e0c2051381090e29a82429d8700c40168c0d1d86033c7eec65700093f6e17c82f5036e05127ecc5a90be93f5e14f821898bb31746068f5e98bb06cc7af45858b0a0f5a4d7c5d31b1e16ca4d2c9a5135d2cfe62e8c4d167e359a7eac2f91fa304242d94fcf817a02ec19f4fc9925208f44c84d8f85a6363a62ecfc918b9363e16a803298bf317c6c7823318b1317e114822b18bd390e1508218939716f472146158b7a18524d7c9cb065a26ba7e5c1b7067d39a673489389f9308b41108c569f8b394c408c5d106011ec640887b09f8731a46e882271b453f0624f8e390066047c22e4ad3814e2b4a62ecd8d167e31727dfc05b025124f649e83151251269619583271349040608081030b6527e64fc8d8d045631723d1c4a10f453c7629587c69cb303fc0ce4bf586123c724fcc2290466315a4f8cbf51709204e24d85f48f631ec44f84811902211cc40884811025207620f83c8902327b423d881087bf0f7c72c47b193f211d440e43df8f620f7c7304ee78b9a10ec1e88e791dce12327ddc3c91c6e395a7dcc49b098914f611c83cd0a793ebe18482f29f57132c29b4a39887210dc51c4fa98ba6145a73cc43b1cf13e9e0fa88b09f4b17447474fa3826e3e862e386c70bed3e4679980989f1b173c74746cd8b8e10ec36685f69f17127c22e4a2188ee28825d9c28f01ea3f0a58dce7d06b1124629b8b1b0921136e26d8bb29f1315041c883fe9f0b0e2c23046c78d8e11aa7c0c52d1eff2fd47804ec189963b02392c5bd0e491f0e7b587c30e55238e23b847d11c52bbe57787108fc711dc3f14ec18a623b0212ec54f04b93df6338842a9c9317647248ab490671204239883294df197c53746758b8e10ec36685fa84bb07d42978ab50cea0972772c4711c9d23be2508ee484bb132c2bd825504ba23bc7b94f758b8e153c4ecc9d9096d3dce26585389ee3133c2e5854d0a0708342814f6f8836129a7b6c41d164e195a7b4cb1b0a6d1af603886bc9ecf00c42214f658b123d8e05983c686db0db405a4f6186ee2e027afc19b033a014c0944f5d85422ca27acc05d03f5390e72185dc8fc717043f14d178b7e345c57c4bdb8a660ac45ed4f578846129a7aac109028d2cd659a84b49ea70ed428a4f51879a0ffa7a7c5270aa63c827a6c729111d3d2e20d83d69e93109c7a3c533055e2f6a7a2c54f1df13d0e1e6837707fd3d0600e802d02513bae21d8eeb1c691aee36786bb1f39223e2e3888e9e7b0ddc7ce4f3b873613ca79cc41b07c53cde0b2819a9e6b17f434883829e6313542794f2d8a7e2d02794c53f09ed391e21c8e469e4f109c2a78578943316dc26a8a189e4b0f443f04f238872123a534ca690bb517262e485f8874312842a280a307413c861578ef88b2317242c84f1f8a9e391278ec14505e53c6e459831b125d28261e88a089e1b3c343fa847b12c13c4e45f831b12753c3624184770fe13c2e299852b13191d8e2a787629e1302b40d04f07817e129a782c0d1017e0b1a56dc5b715b53c062a78b848de70f443794ea380ca3a8a77ec5a308a2183277cca650cfd32762a28c9c9de715141ce84ee941310ec5044eef83ca07ea249c16509253bae367867d1cf53ba61b283e69dcf19f43674e6f9cde1772772c5410ddd3b8e14985829d7f3afc49e4edf8ba613742d94edd893a028c1cf840897372e6c4364edb9c92176276bc53f15f91bd637a86810a053b5602e805908c1)) (q (ReplayFast.packedGroup 6 0x166c15f82b7057a0c2461089c5021e2bec58c80d303660bdc5da82170fce0b645bb4b199842359415e85b5061216dc5f58b531782038481849c5984216d415e8309207e041458c8b37138a061c3e94c219aca0af42da8c20a063359401d840b00e600bc00d85b70b72150c2b7904116fa187c319842d07d640c2820c4210b012b462da8ad0a07f16d41848ad49f870384218855516f9359600d82bf057a3152658c5b5060629d262ace5718913136338842c9897103c1438efa989316d41848a7493b700c400f89da98430c2459b815915a9306e60d8d7d1b4630761118c689837306c11582251899306e6b3823118ad2ff65fe8c21183a08a460d4c21845608cc6584bfd99762ff4610480393f23f0a400c8011005147628e8c551aca312428e8c551aca312a62ac51d045e08c41128c54989308a4624503d80b603f4094503b818602dc043808b059209d2225c43708e6112a81cc54520712a4e21c8117089529365498a4c932f0e5c4cb878ea07312741ce840690ff125c242887e8e1b021c045870c9ed3145c525448d87a23da42464d398a92394266ec5a50b5e1452564cac919b932a66548d39031a33826b2c22b046608c46b24bdf8b4a2f7a81bcc8109c6323233cc6790b01006605b80191cad40d60c481cea067031406084aea0630e941e3502f8a9e3c82816c54509dd40ae2a186ee972712741ce8b9310f53b6e76d8b06932b10242028377079a2652814c3910811228e2a388a2980b151c1d18c04a04f09dc812c0eb01551eb62db87ac952b40944ae476f952a1dba812c37d1299408e014808b0032021c4ed876ea043411428b501b863a217a800c97903ea22da3d6c26b03f910f606d843d07de1eb27fbc0e11fed28a6514848310593ec623e848110793cbe2f884c49e3b15842c144958ba60bf2248c49107a239342c7849489230f4424845038b96140a777c7c317da160a534c4cf0a9a149c5344ec9813609e2763c2a709cd1d762dc875c9d47229c5fc4d918a8e13c26b6c49d073a116a309c32d0b8614ac10586130cfd082e106820a8a3b35b428e8c529adb35b411382231ae535b66b6822d1b21364e24283a4865f17ac139832e84fb0a24142827d1b253a0e17387c49ce3170473846c78b8e1b1c2fd4e6d886e171c7b584710d8d3916025900086cb3f741b280049c3716f45394dfd80b6116a6fdcdd5086e3a0a6b8c5c3156135762118bb09a57151427b4d0f893e118237fc5210aa6171437f49c58be2066a4d5c9c5065a26aa672c1a901ca18da14ec29d049d337e66f8d7d1ba208846d14cdf99be08bc1128d8c99bf35c41148d66996f12742314a4d992a337c0c48ce49497292c5264c6d83ea2622619c90d03ea22a2525c52b0a6214cc5254c07809e3bba526cc07149e14a45264c078a4a14bc52a4bfd844e32da5ebc03b16f92ec6151856896c72d8c0af81531a3d01de5d8815f00ed2ec6627815518652e9610e821905d207aa5b6c02d02452d5e08081228ebf125c3af4075834e054c03a4b4b806e2df25a2c1b90291211e0d38847027518c6318862a913f013c10081fb110b151c27747db913e1f6c0e588848de3039437841e783ce0a6410b4af384c2013c05e8e5695df0134094485388320dac05a47e386ca3ce23e7c54304e51f1607e81468f870a8410e47bd836e05223dcc40d08591ea623b87c28f27125c429478d886e11cc603844a8f1316fc2ab85f68c7f154c2938ac289cf132c31f864d0f72139a380c54f1d8e0d5c1538ef88a6f1c0429b477d88e61ea2383c50109fa37f21b6c3ed176107a60f480b506da00c4174821a8a3f103c2328706887b104c1b083ac826304140bd407782a6343a030c06100e201bc036813108de1e4c3be8b910e2238fc7b586150642152c03b876905fa16bc28f87891d921e3203bc0cb018e12b409887930efa11bc5c887111c7e10f403b479d872e151c57e474381ba011401c8bd688cf18745be443d8f260b5c7d8407780de01dc7b542dd8b8e0b747b5413182621df203bc0771b4104c606580c7095a04c406580c7095a2db45a5879d00da1d2423c8d3102a6357a098c5c70f3a11dc0378db700da34c40388e1b08ce04c45b687bd02a603740d3874308ee171c392828b08791ef63ce87a188ee171c736479396961e4a39ac12916ad10f62ee871b0cca1c4436087130d0610ec3f18e35096a11ac040840d1d450eae079843d08d50b6e190872481f703ec079844a84170b3416d4135886e11a2030c0cb018e01c4036806b095a01846958c6d0e72054c6ae40618f3a1df406580c7095a018423b806f00da04d468c820b16061c6c332879d00de01b406580c7095a34640358c590e72054c25b420b8efa11dc39c81370ed218542e984fb0f1104d6038806f026a1e24104c519039b152c30a41358a022ff2098c72505b22bbc5c8407780da0b64690407581ba07347978b7c80c32d2c06580c700ee018425687c480c301dc3a4806d00d6018461a822b1a4501863de87350196031c038806b00c204dc09881350f42174c3e784ad0412082c63380751bf501de57980cb018e01bc03580770e9212b462c81531a9d01de06580c9018e01c418285d30f9e12b42b68b4480eb0ea41d5807700e92dee16b830495e70c1406580c700e201bc03685d30f9e12b468c8d2b09fe34d23e6c5531c29) (q (ReplayFast.packedGroup 6 0x3f4464882b7081a10aa3cdc421027e0a5c3bd8b8a8da704fc144c3510681057e06e815f16f9090e144824285f704fc13d82831716321a09fc2fb19063ccc09f8c8f19b20bec6418c930da6325c0dd8c8b037231ec16c8c7f036a292409f8c8f081a32447e884b302aa1e6c4238649208218cc2b784338cf610ca369ccb11f6a3fc460c8c7f19fa1b4a820c0bb019a0d141a582c9190d33f617d8c8300ce324c7e88cfd03460a2c78c8f5b027e323c16c820f001e0efc201903782aa325267ec08119f93fc617d8efb9df6320a7e8c0e518fd3ed627c82fb1906033c0668c9909fa15b464d4f3398323bee1158c98827f04fc369cc7b0372325a09fcc93081e0bec6418067034604fc64a8c7f01ca325c0dd81b5191631f4524828b05b2020478c84031e2a054c60c83c119321b4c6464cb19962322a09fcc7f1926068c07284b302aa04fc78186590de20c740e9413f82aa0bec641813f19620b646454d858be616226b2c0e318fd32c60dd8c96967b2acc6454643967a306217dc2fb18f602ec06686431832395c00e8abd042d190e17d8c7b019a322461082e704c10bee658864318322cf417d4cb18176033410b801d03be395c6108c188c87190c05d8213025e326401a8c87045e1b54640464381760334321821885f7326460c80cd04623204644826105ce31ec17d8c7e984330846404b3d82a631fa17dcc1901ba033459e8c9b1aca08c46408261150e32c416b84f9191e325c0da8c7d05f6192473386a30c3a2df4003868b1925359660c8d078466321a59ecc1901ba2cf467ecc7d036a325a658c0cd0a222a0a59ecc191962077c59e4cb19962306434f80f70102068c0668622996330641448283190a321c7da8b3d846232023a2c0d3053e0a546418229190d1a7621080b484c7106c64b403581da0a4c10c8e5718f631fc6588c99003e00d40278051206e3cc464482e11916323464c8c9301da0a4c13183bf191e103c1ae8b3d0d3a18141c183eb07ce0ada131cc9318fe32643bd806f192a0f0c25981550a220edc41d87451936034c26184110ae206d41318c7c87b310341af83d899f715dc3dc436d86be0db266cc3bf1929334606880cd095e325a61bc575186d32c60d381a918f60bc46454c55993202fc05d80bd016e308460c8b8b188308bc6434c2184623262083c1071fa119161a8864497a303b46438c99045208bc6418bbd99123bb46404bbb8be613125c5c06b01da034a098c7ab02612d8604182871e31291e1b48a4696b332241738c7a967b0ebc50984f909fe326c64186431c852c0607386b10f7215dc64c4ad989fe326256ac41119352b460768c87045e326255ec2e719112ace1708c88954b08a464c469f8822324a33dc3eb07c119de0068c9885672a2c642400d850615d4073840f00d208a41178c89190632047768c7f191606a41598a1306b600341b08aa51df50ace33b867b045e32046448c7f0452320c7768c8b035215d407382830566094420780691e2a3c640418603190919ee114822f1912320c6408eed18fe0d2c6454677881e19dc33d8f150c66284c34f835b06c22a961f58c911e72325a551c40f19252a6e64c82250166320254bc541160127362598d46911b223418c89cc938712042418a2693570c5c18d8914935308cc1168d84933b26744d4832d1385267619583271339267e4d5832b064e267a536cd551882055c683472182ae05740af8cd08d672d845ac83f315351ab63ef884b022e22c2316c43b0919166e5e887e8865329b467d42b7856e33f41f88c92856f0fcc1f68c9084c703940328155096610c435886ad0d663c0c339862f0c5a0ca45c540938b6a0af41848b3704c6166c2dc82bd056e0b5c6588aef057a16d415b82d706062b541288a971546098c658859b0ade2f040498ab315f5024e049862b0c66189c317818f01b216d418181a7029a1bc456883bf07822eec5dc840f0e412a5e15e82b705ae098c55242b784c60af46248a97157a0af413182bf056e150c62a801d0096086413b8ff10b012af60278ab78b6e05ba54bca970b360af4559cfcd178e16d4184413f834e119409f4aa9881e2ef254bca970b6a0af418482630b3616542ce85b9057a094417c8cb115462bec3108aef15a92a5e13185950b3a0af454b82f9154b05d46584a978b6a0af418449db803a02aa131c2630b6a0af418482311795271602e83a48953035c254479987da1ee429a86998d5e2a941ec4263856e0af413180dd01ae2cb47bb8a9684c71e642cd85b9057a09445598aaf04c62cf45548d650d3206140c7812b15b1098e13189db0be216dc2da85b9057a150c02e83a5080a27142db805d0b72098c4ed83a507d6166c15e82511aca12a47308ab68f331e64559c2bd04d62abe2da8cd88f330af4610803d06ee166c2f885430ade10243cc8ab31536098c6b289db16fa187c3198ab7157a108c3dc83e3155d1ee61f687b8957b2af42088f39085a0fb455747998b360af412885b519b200f42dc8d6516fa1a6430c8185031e3ccc095879915c135962dc815914c240fa610c5b5138b0c2459b459b8b6a0af41848c210b3603f46b285b717d62d4c01682b7057a0cfc4e2503182a62cda610c59b01fa16dc5f58b531aca00b415b89c5163306ec5e349c58b2a167417b821704462dda2cdc021004e00b42ca859d0b6a) (ReplayFast.packedGroup 6 0x83e006800b19361dec035813f04f6083c643427b954a320a131c00b19361dec035813f041f0a5c0edcc5501a501ee0288e56801b002c64d82a11c862a0c00e8c8115a2395a005cc990ef601ac000800d09f213f427d8c83191e2a2c6428c931fa210442b8800b1902013c0ef803306b60d8c1b58c8d0f323242005cad11932003427c84fb191e324c27e8c83151632143bd8c7f027e0ef41df8c8d192a12cc0058419208a3102006cc9300f632540d58c8f1932003464385711fa20f0464680671e2a325c358835d03b501ee107878b0356323c64c85711fa2105c034877b18fe2aa435886331e2a0ebc1d8836108ca324464b8c7b00f6106c17d8636841f06ac6478c99001a321c07685711fa2105c2a5877b18fe04fc28c9045041e32341e08c9515521ac478a83af06c2098c648420f8356323c2a5851919321dec09f800d190e03b482285711fa2019c78a8c970d62106c0edc7b9192106ae1488c990ef601ac00081ab190e08a41178c831902013c0ef803306c60dbc44f41ab8ef604fc07690451536320a09dc41d052e2e2a098c001056501ee63f813f034a325c63e841b0262129a033c40f0d8900d664c80131a0d009e0a98b5880272fb463f8c930007322416b82e705c231ec0018c8a800300bc09d8c8f0002102c0ed4001820a019c63d84670002320c0138c8b00260a5433b40138002320c0098c8905ae009c645813f154a0a22009c13b191e00040098c82804f04ec647806718f6000464182d90027009c64d807b15b2019c63d827b00ca3c647ad8f150002320c09d8013191d009e0008c830276323c0338c7b00ca09ec280820f192e00bc0428e611921000664b800101a204fc25740019926019c63d8001004e326c01a8642804f009c63e810d021600b45488a8f16b900066498105004e31f4086810b00ce31ec13d80f1005a2a445478001183231fc0d380351936292403d821f05ae100a01ac13b191e019c0168217193200d40068c868003019c63d8c93020a09ec078802d0002188c0d78c8b005a0c4a000cc97005e04fc042800119222df420d83e30c3e129c1f586330f5d01ee0168083053a3212013c07b190619dc1428c9b00f6320c0338c7b0356020409d8c8f04f603c4013813f052e041414c8b8b183231fc6498153081e32242018c9705ae0b643228c8a85330a1462a8c9a850b04ec6478285053201ec641806718f60a5464582d9020a192214cc1050276323c14c8285850a321a14cc06718f601ec641864919120b6464582990da5192609d8c8f082e019c63d81ab04f6020403286370d463de475c807b1906140400942998276323c20b807b190614040338c7b03560204032827b05ae0414107cf790c6e3ae435180138026083a03dc02d0c9201ec6b28ba9190d01ee324868b005a1a7c14c829f052632146458c87157a01ea34fc64916791a2e09d8c8f0042009c09f840b082e326c64b82a1051a034a189cab3042d01ee0338c7b01020194189807b18fd1926033813b02ca192409f842f192d19268018cdd0a2a16b4087443382160434289413b80ce31ec09d86491906322416c8c8b0866306416b813f0d161a7c144c289190d1a7e219822718311a2e14a8227190d19262198c1902760b5c016861b0c9110ce09d82d700ce31ec016843319160b646418cd1042d10ce2198021004e04fc1db8bd10e8a3262219c02f052202d209dc13b0523107c64b413b827630642198c83052219263458c86852300b414882930d3d10ce799813b8276192431983bd077e31fc6498c8d192a12cc4238433190e0a443cd8ad48277019c63d813b08cf069c63f413b80ce31ec078813b0c860efc81b8c7e8523019c63d806504f600bc2338293052a0a446418c8b190a06bc04186df020a3c62233c06718f609ec0788021004e04fc0698b8b01aa306463f8153034e04ec2018e670002119a34fc69f1936144410c46df9eb61b7c5924abd85ae086a33bcaa5190d019e0338677190e0a4c6418a9b1e6519de34c8067017a1c7a142c6771925091e1238c8280cf019c645828519062a946438fd31911019e0338c55050a320c0138247835a32620edc4130cae32420d6c13f045208ac6438b8b1831019e03381059fa2324a033cc9b020a31f40d682851906019c13d802f005a093c64281db06262af412385351922398464b4abd810209ec788869f1f790a1655e82848a27142c28985b2967b00b410c4285805a085a13dc28504f600b410b8285177a326c1478b3c977b2ef462ac423192d2ef6142827b0042009c016813f01a6093c6428287191631545de4b5d843229262848ffc850b320c1428c8504f600b4127469998321a2e1198c98856704fc0a2400b8822324415b88470a6a0d7c34c4003835e01947e881530006001c30b8f0f1db23adc09d800b0022292464d82a5191e103c3458b6109f20aca003cfd116f9000e0d780651fa200040038003007604ec64086491e062a1c35184f90d16323c2888c9b149310441478f1886bb3234647835d081e01a40468fd1027e106c5248c9b18fe0f1c03580ed171641144d68295190632146458501035240345b04a49883604fc14b8b8b078d10ce3518c8d1fa204fc5488a8f0866323c2078aa90a3e1c242ba8c7b07d6326c64b8b1d028a2d1464482d502122d72219c4b31fa232642bb8432908f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffa3c6c29f04391dd61be847d1d451b1e21a85ad1ec211220c5c18b0f19172e2a1875c85bb2c2c2d18e9e837f15141ce8fff170216b426c8d0f1b5636f20c5c1bf12fa259c41382dd0316264216ec7fb12ce25cc21d82dd05fe172c48842dd95ca0b743ba898f1316158c3e645cb92ce04dc363832d1249062e4b385c1037e25f423b8775131e25cc2e5894910521c4c38d86830cca38d474384b7079a20140c5854915a621a22e5c1bf12fa1dd44c784270b95134e26484d31e69172e0df897d12ce11dc3ba88391ce1082e2e5820a9137086454384d909e11f2616088ea875704dc16642a18a860af43698fe084c3173c6308b3916820a841304177886e170423e85dd0f921c4c388871b0d721b04332844b1baa11ac1d584b5008e069c0a6811b01ca18ec0bb4861813603ba372c3cb0dca0f22414cb0d0bb221844c5482788f21fea16ec1bf09490b3619682cd05b91dd620c88048d03072c23f84b68b77084c0f845058a421dd20dfc82913223a3c413898f105226442e7898b18b61cac34085530ac606fc4b385d1122216ec44d8489041a141469b84651c61226e4148991104e263c44d88291d1e26423bac5530eea316a0dfcaa7093606fc4708fcd01fa066a49cca650bb520a6413898f0a6619fc5c787130d06249418789671d0e25ca366c4391d0a123c2bec1111e6d12f624b83f4837f06fc4c286cd104e263c4a884bd08de27b44c88b030e32183c2be82a70e26289449c8f47117a20a44a484990a9228a42dc8a1f12b120a62378ec51051256643487fb0d9a16e44ac8127022e2b820dfc9ed13221fec5828869037e2662514c2a7093217d40df80a71dc23dea4a8c827131e27b44a84a25904e263c4f689910d9a12f42378bda943f029c7f7827893db122425e49998b7a209c4c785b7063e22f42a385f51562125c389895912e61ae42408a9292a314cc4c8489b8b9e14a44c548119ca6204430648618a5a32744c246cd8d9a1e4c4ac46cd8d9a12f625e849b154d1b3624489910d9a259a3c6cf9b12711b3622287fb104e263c5828869024e25cc08b878d19ce15c40c586cc907314cc4c74829890a2562413c839104e264232fc37d1c9e197c27248279052209c2c0884788de0732413c839104e12f44b9849b10d2125c4ac89910b7a30b43fd4839904e122426148298a8620120dfc8690eb206fc492816b12e5209e4138581105226442a58839098a210e23786149073152c4148991092e25644b384730c2a2642418c3650be920a624485e3104e16042118ea6904f17cc4138bf71321209e4b38541129214fc4c28bbb090a25641be877c900b2d9c45e4801900229542ab8a569003153c2a98a528f5f0e4c5c0479b893a116a095c7b502551d862948f7083570bdc17c829f03551d1619d8dec8e0b352c68a815318ad1c0e38186810a051bd6207842c8c63010c1c0863101291b7e08285168da707f410085431f8d1b1624281288d7b069c0e746a3837610ba2bfc57f0be91a7e2d782d505a62bd45c04699872634aa345caeb1a4919de4338957022e1fe2324c657080119162a78f728c87056c3788ebd0dcd188e0ce8053033502ae02980aa8af33f742d94173808603640c48a5f02e5143e2a18a968a03171c2fb8fa111361cbc0a68b82894f109c2bc437386e60f9a118c467046235ac1158c50846308c41128c5888cf361c63c82231b7510662a18c1687630df4272437189aa3cea1b5c5430b110d764ad811710d50c4e4a8811710c10ba651682e90902120c50f42fb9f6228a2005c00b197632bc1298cb885d328b45208a2d08fe2892170c5710aea379214cc299108620c42388838856706d47b7415da0120acc669815d18690ace0ab8151184d0a6614c883310510a6623e88268523168c2d882f6851339d426786f4850b2d8c536427b872232da131c54709e9095e2d085a310ed091e31d811c841f11cc72741eb8642272a0edc595133106b618b891e827f02cc2c441318a922b4a082c5af0b420bd206ac1270fa100ee0758055015a3944795403580d60f047e0401390020cac19688048017002c6e082591ae5002e12f82571add001e14981df150e0b1c0fe8f591dad000e50a84008003000c00080bf017a02dc1238c931546323c0058c190822326c28880348007000c0828c831566002c60c87611841000e0058c191df6004c64380031916002c60c88fd190200ec000813118f631fc0a98c93035e035403181e7190a2d847878006800704146418c930002002c077800b00063062082c00b1e65009e23b847d13d90006000801380161a62000cc8700023262006c1e711fa09da001c00318fd00060058c19000213e400980010ef604fc27e84ff1936323c14b86bc8003002c60c800100de08ac64140018ef6002c60c8001027e2a44547822b046200346418c811912411447e81df05d2102c16f8105148e32341db8c8f0e0a009c63f40138026320a0d5c1eb043100360058c19045608c46418a871901002e006800b04c6321a005c00d0016326c3bd806b027e09ec15081da801b003427c81ab191e002c64d8c990ef601ac0008a91151e02f40768c871926103c0d68c830a1e08bc6408c89009e09840ef82df00662924523835b06e232341d78c911e2a2c020d6cc99017e02f43bd81ac801b32643bd800d1906083c05e80bf0359) (ReplayFast.packedGroup 6 0x11b24d6c5311359060607f818090eb108c14b80d29083127c2d886fd073221d241bc837147e11ec4204837890611dc41b49af823e1dda4d6c533130d005e08f801692b325647ed49a98672034a488c4770c2921ce63b8fe91352186c6f0487186b20d544ee81bb1609055e05384a1033902e62a780b881971284065407780ee21c46a281571a0921c603b8c3e8ff71fec437c86f07de0fb465f486f9be60fcc66047fb998638041f88df48fa30c141ac47c784e609dc07582c88297052c0cd47b78366066a3cdc5490171005e00b8ab28117005c0454433802e10ca3c2c017143d1dde00b89108eeb005c516476b802e277a3b4c0170ff506fe00b81be8d3f005c34f44db802e136a3abc0171cfd1d3600b89ae8e93005c4394741802e404239cc01713811cd600b8fc08dfb005c6c746fb802e2c6a376c01715e91ba600b89ac8bf7005c52d4591802e21ba2c6c0170df9139600b8e7c89a7005c72e40d3802e034a019c0170065124e00b8e3887173ac437642e385c61ef216cc5490ddd067e1be87750b16163437484e4824b1c643e38356820f3b145fc40cb814e1e8c0cf83cd09250326054801f1cc1031e2a480a704ed02e63078ec70af501c60168f6680df0e2c3cd406d84263ea2035c0fd028901860838144802f0184438801700c10096167870a8047360c63a82231b6d008610685290b21005e3bb80b9083202e400b8023004a17cc01081fb01963cb47534021804a125c5b784bb0936005c01181ff004204943c2875719d5009605c806f00d6005c0118025060a07ec60d40258df601c403580250042005c01181fb00da048c5b783c7090a1e1456d87571b262b2c387406d8eee01bc0368021002e12f409487410b3a16543a482fd06a22c2a05cc73505b2031c037806b0046005c0fd80c901720b1c28e42d989361d32063c2d90eee134c37d806f00da01ac2fd80c70bea16742ca82fd06a21472063c735018e1ce41378a0b0e991ce62fd806f00d614722fdc6fb002e008c19a8b7089a70b6437d806f00d6005c01187490ed217ec2fa85470e72134a2fdc49b0bf51da606480b900de01ac00b8023058e07ec59f474980de01b42ce859505f11ce6037806b04da306a16cc2d90ed11cd618c876a8bf701ac0368021002e048c3e8873885b32dec16c84850bf6008400b87348e8f04dc691473f82221f422fdc7490e8e14cc3bb89c9171d0b665a587b70e8e35c43888e3f0b8601bc0368b590e7e347c6cf82d90bf52d6624b84c496971d243dbc06d00d60a123a0c6fb0172005c3d5856516951cfe3db874108e61cfa5a5c70f01592c2e0358071078e2dbc01280170f2223ac6c9477796161dda59ec5470eb92c9609b8d08961b2e641a747778e7201b40358021002e1ddc22281290fa11dde036806b0eee0a1424280608f6f120423d87b688af115c7df44d384022cfa268c4d109a52c2e030830910e301ac244887096073aac45c4b018b5e16942d585b10a363d7466e4af38a8a0e7424e8b9495d70e4c8164ae1821a066a569c49f08c521de2d085a3090e21da225c1170895231e30988c6871f135c479838f09e923a626c81df09e1239647188e908e62392564cad315912b662f7858095ab15c42bb8de295a732a40c7818719492b4619c8354959f125c2214abd998a063c6ac46219a6a358c66786211a0119066b184b31c59181632086050705285e1e88eca8ce328742978a16812f10341f7842b0ce2025a559ce3908c10a661748298950711946eb441780d2105c78b4433876a10cc0194a1f8b5a287a345caeb0d162b3c64f40e9809e395c05e8a8301d2077c5598509113d2ace55e8af3009e395c05e8ab315052b3e1f98d2c957b013c72b80bd150603a40ef850b113d1abe7c886ae9567077c5e4820082df10442ba843081d33edc0598bd5009e05bc2768e5701d209d2558c0fd1d9a05120b7c04f02dd1236267854d091929a62df8a68955301541004aa5863221b2330c0e719f5022e0458660954738ec7208cd4953735dc1128d96952f01441d24a9386ba1ff2548c411186d2a3e71585731bb529964708198880b12642c4840501d62992516c547145a3bfc57a4a6d8b4a16bc28b4a65880a2e9c1ff4a5f883a2cba52ac4410245294e6b685ad10f5291e23e8e84948305546114a2d89de21cc0fc84f690e301c41e4482785220a7c41347978f2e0c9c196887086270c4c3f94a298fd2045c48c4a258ffe21b408b895c943f043c26d4a0599d21eec68641ab8b5e06aa4efc5af05aa397a145c9df062a2812143c28b050e362240dc30903551f76420881b038e1f7214ec319123507b62d785a50b5616c40f68fb7053a145a254ce211c4e333463a83ef0951042e085818093db0cb47b5499992360c6442f46dd8b721b72434c1a510d126460728aa88bef171c2fb43d9890a3ee209dc3ed07b10236046813a931f12747c242699dc209a24c5c08717851d462a08750930b035c5a547cf857a1f3a4bec5431fc125ce2cf85a70ac6146c2108a15176200121a3c423068e28540028041052e1dec1d385ff03762e2a4b3c06b2025256616a8fd492a3171c73c415182a2310a4a4c2d31dbd24960fe820103c22b3a488c0591d2121a606c9034907309ac01d482989321312413c5a317b1201629f855f076e3a323fdc121023e136a3e6c5450726)) (q (ReplayFast.packedGroup 6 0x57425580bb036a2a1412c415d81de26b407b84190ef602fc0678a8509a617cc0d0829c81df26b42e9810f01ee0dcc7748183083207f42eb829909160bb41da83bd074a110c02b815d01de0734470825983320a72077c77b06720cdc27280ef01a507362eb810f0532174c17e81cd14d905761f482a50c062b64178851305be05742548d83199a09646e342ed8306174c3bd83c91c6e3eec54b84db01760b041b38ff90a2a051417782ed10dd0cbe05d8f0685df40741a982df0805074626e81d0821f043c25e84a4853b14c458141698ba60bd417b8215028208ea087c0f7135a174c3bd841903fa043c0b48339053a09ec1b9820509ca16242f9845d114a16c42dd8492853b05a408780f7135a10640fe85b90ba60a741b289ad01ee05a423783390642174c3bd837309ca161c2a589ca853b0ce42dc877b070e0e6422883c10e9a3e5c32b820509ca0cba0b4c10f01ee26b420c81fd0f26174c0b4827b06e60f5c00282ef08be0f0c23183cb15a616c42f981750b02152c15282fd11c21854285848308ee0a743eb42ef8ef60e1c1cc86fd14420746109806d03a207c20b4c10f0b7226b42e9816905de0d967c48ba11da216a42d88f6c85df043c4d6816905de113c21a89ad02d211bc1b28f370a623a4c3898683091e25ba1b2c0f7135a106423781fd039a10642e9877b0b0e01b428a82c109260efc057805e85df11bc4d6820908c105a62dc85d30ef60e1c1cc84510dfa16cc7cb8364821f26b407b85d30ef616b4087833909d20e44177837302d21172274c77b174211841b981698be605a2177c9ad08de03dc08783390ba61dec1c8837309ca07342c3410f8b5a26b4087845f08c211bc104c5f3032707342c0410f8b5e16b44d680f70ba61dec1cc839109b60dcc0878ab308ba0bf42f9814102d313942c4410f935a0e642e9839106e61e4c23783bb078226b407b877b09b63ba41bb810f02821d5a087c9ad01ee1dec26d81690b5e16b420c84950f0a1424201858109ca27f40bc810e82d316bc2d685d305ea0bdc10a840302820b0411d410f8b5e131c2d684f902d2043c173820882d316f43928e930e36199438986e31d9e068c0b282ef160613a430a84b5096e2eb4147819302d10bbe1778623087619d424786cf0e2a1a1471e830b1015188e2988a3a84d32e24134450ba0022b24298889c85df14c452141b7876a288207bc5d7135a03dc28585610a960c242dc877b05de0c8431181b704260bb419f867909262bd471b46798abe1dec2018a491aa6059c0ba80b3158906de311877b135a03dc2eb850b0abe158417783210a960c247fc8be30b5a06dc398814501fa2bd41e4845d01da3612311c77b135a174c07b85d70a16157c2b082ef06120ed41528fcf0e62188c17c42ef8ef603dc2858679054a084c2a582ef0926210c71b42ef935a174c07b85d70a16157c33c8309054a14242a582ef05ee16ac42185b90ef60f0c71b83870e990bbe2dc82ef149217b41b281671562118233cc5d701ee0c242e9877b05ea2f7c1da862390822132285c9ad0a16034405f8e9c8a17175c4d683090ba6188c19086df0a161454559846f0e49142e2eb877b135a161c07b83090dbe0bb410982151f2a16e41da850b0a26288433c83990ef62e2c2c8898b079607f4229805e8dbf174c53682f9036e3e7c2c346238bae03dc18485d30ef6188c66e851505ee2384426849f0ed2066a311c9ad0bae0c2436f8f9501ee1dec10983b50a16174c2eb83090c462132510c5b909261d32452c3990796013423146238b72127c42085b305ee124c47086228dbf174c36f4679817619e2446c8a50e5121365718ada880721bc2c343738abe0edc20183730a29100e2af884c8217042c2988a21144d0a1618a8918821714c474040f7935a223459f810b0bae1dec5ac82990916296c17782df1a3e12b405d81b51a82020407b8e051f760b7c6aa80e505da37b41778d1f035e0b5c1da82a50dfa3844208828f08060a140a6804d19e5296e08585d7167e2f4c2e98a5a96b32cfc08585d717a612b40dc8fae96970f2c0ba8648967f042c2eb82991637122c1848e0c9567142c28483c91c6e286c2c3488d81a202fc2af8e9c90df403c52485798bde1622283c5ed076a141c0848ace85e70a9424a410b9566152c17982a50216210c1e48e37051a395a085c9ad15660bcc2af877b160a21bc17782ed111a17cc2c4810b037a15e2446c59d0b5626b4582857f06d639aa437cab305e6142415285d70612152c2e984c10bda17c42d9886f16360bda437c061021202ec221801f06ce30ea179c5d7061226b45598561167e0b544378ffb05e606e45fa486f898626b4559855f0ac22cfc260849907ae17cc2c48b0517be0eec1df81270bae0c242988c1b111a2c5c7bb886f19e12cfe2eb8309135a2acc2b0855f0a96174c3bd82f505f21cc41468b1b86422c2e2618af588de272a559c9ad0b0217cc2a185871566130256dc53112692ace6938d53095d05a66648c1f02d2332a43ec53110f9296e18482f7037212ba51fc273155209d2516c0931aa515e62c88e6a85e3174c17782f10a1615e250fcdfd08b9282e2de8e6e93bf1ddc23049c9897a27064e087ef08f6253a4e0c47309021fc23d4c55f076e1462097ce930e221b0471f85bd0f5217dc190854b14da14641d38495025e) (ReplayFast.packedGroup 6 0x3242db800309aa1dec0de839b07121bf413f85d709160fa41e483b701e2174c28b81098ba640145d88061092903c606485b7037a0e6c3bd84d50712000c13f85d709160fa43a683c90ba60b5c1098033086603c40808109025e0c241a2812a84ff14cc515425b8a662c820dec0c9000613542e985d709e6122c1e58169809e395c074879f0a2d04ae2528d5f1a8633fc6988c75030e2142077c5b70ef613bc2f585f313bd02be10a8568800f1e7c5e44003819214fc003877b0eea162415f8581005e000c42382088007032429f80030b12001c15f84190ef61dd42c0854b0d3e175c4028181061205a419081bb1615001e064853f0006160475485890ef61a7c00382c31a4e03b4598853f193a2bf42e98f2d07360e243da81fb173a23a41788b3914320eec56784c4800f032429f80030b021f240038367084203bc72b80af078e0e240de40af819214fc00185810f920b7c00383670846108426180ef08de2c14057854b0ef6265c3da812b0e922e041bb825b0b1e3a4c389852b0d7211244ab41bd8192000c16f853f0b021f24003836708462c14057854b132e13dc278839506ee131c0de820901fa11bc12dce93154e1c4c29586b91d6219dc29c8001089a096c47340ef8a7e162400d839b1ec60e52003c7c90a7e16042c4877b0d3e16dc57e85d31e5a2014077838906723f740038b39092a141c2fa424b80360e8c13f8fff0b6e1dec27785ad0b4e16844ef41bd8a7e13641e785a10b5e06f417e88eb06a2349c753403b823e343a001c0c90a7e16dc3bd803b00060dcc1cb87cb1ffe16b42d385a1135e343a104c2b91f75000e00185d7019214fc27b839701ee129458d853f09ee0e5c3e4848b1d4e16042108fba8077000c064853f0bae0dcc1cb87cb1ffe3ca42d685a70b421364104824b08be11bc1e7803b061204141908e63139500ee1b980c9072e1f2c2d6853f0bae000c7ff8f290b4e1684104824b08be11bc01d828b109e1ed40a280cf1d4d08263bd869f0b6e082440d43738006175c064853f06e602fc2458fbb07660ae20e8c0f70bae07421e7c2191c863b8a1e1c9670dda0f1a1cac53f0ef613dc7f586ec86e70324001836684131dec34f853f041206f41a888ea86cf14fc75343658bba1c4c35c8dd5069b24bc18a891a84b30a4c13941ff8bba1c4c35c844d17e101060208bbe807710643e4877b0d3e14fc2db84ef1e5216b42d385a109b207fc6038259066e1cc42c08421078d000e06490190bae000c1a6853f15fa0e241cd88051e5a40643bd869f0b6e1f2407783391fba0d5c427803b03f61ed453088e914ca1252001c0c92032175c001834d8612122c14c812f894a3832001c0c90a7e201480c85d700061dec34f87c901de0ce420c8299100a14fc57e83891fba28643e487b32032049c1cd8f2d0ba607ec4748b39092a0eec3d28a4d20323a4c3898b1f0d7204bc363889285f3274c23b89d485e32e2447542ef8ba6158410a851685db0ef40748b38804f009c4f9847313dd06fe0548f2b1fbd000e3d785a10b4e16b41c98c9d0ef61a7c2db82df103606fc24583cb078605d400141bf8a7e1dec57981bf04950b7e3d785a10b4e16b434c8c9d0a7e16dc20c85811d4e301c2108c0085731a742c041c78fb6070c0e3883c849703f4091805904fd08263bd82091702017437e824b05f9082629f85af04110a2e19083511cb6272a0ffc5af03fd09fe3bd84f709e20e8c3a4425985ea086415c8352849714fc4748e43103207ea104c4d905fa390c543858283ff16840de41d18612049c679852b0ced07363248c45080106f617c82f711d23f5a058c0b11c8a0f2a0d1c3151241064e41d847d105506063bd85430b2216220aec5310a560a2a087c031003e07fa064c0c90a6214ac4c140f78a560bea064c10f135a03dc0648127160a3ee4237815d017606d4287819282bb26b407b80c9021e049c58284af0ef602fc20f84d303a203fc287410f897a03de07b89ad0832032408785411d52092c2c0855f0b120b040778ecd03020ce40fe85d702b906062a085810abe162416080ef0672068c20c83eb0ade12740c0840907fe3abc0ca875d142a09041f283cf069a0f6c13f80691895060624e85b91061043e064810f1d9a175c0c0848b039a060c1e5418181ee26b420c810f0672033c05d85d301921dec2dc8181093e1da40908357015a06741eb80050afe145c28a806d08650606064810f135a03dc0c0841903fa26b407b84a501923b3419c80cf041206f4741823083a33efc57783c6839b3efc57783ca821f12944d680f70ba61dec1b984e50b0e152c07b835706423c344e540ef8ef6139478e80d2819326b4077854101ee1dec20c8ea90b121604160855f01a6043c24c84c1036a0f7c0cd854101921012087c0f7135a03bc2a08ea90b120b043bd85810abe034c2eb810f083207f419c815d8ba61dec2458fbb076a0a945a583950dfa074417e8141006503be4d680f7039a0574077841904b20f2a0aec1cd01de26b407b841902ba12ec12c83c7076e12bc0da819b053909660ba825882bb26b407b815d039b03bc4d680f7021e175c24581cd079508263bd8ad10df507360ba85d70532106414e8209034103be4d680f701de10640e6828d150a09663d5829c839b26b407b80ef02bb1064582829c81df03bc4d680f70832))) (q (q (ReplayFast.packedGroup 6 0x170c2ec87111c7e1ad20e0c1c11269072608b8cf6838300342e185d90e26070449786b9039221643f5844b1259072600685c30bb21c4c3718b0706ee0de42a181c9038224bc1d187a11265070600685c30bb21c4c37181c106f324d455a820f83ea22b20e0c5c3038224d42a1800d0bb21c4c75886b90dc62c1c2828377039224bc495820f125907263af85a90f1d07063f5800d0bae0c1c02085d7060e003424f814b0a1213e43a389f513e6170c2ec87110d8238fc3898eb10dc6203c5838505125e24ac09b85f71ed60de4236828f0f4207240e084168a1324dc00685c30bb21c6432384cf1cd2140a283c54d094d141672484cb1db613ce0f98377018d13a644481cb11410f6e1ed8e1d102a27fa0cfc47d033d05be073816e83db16740f644af8b8a1412219c0e508650b7e18b82de825f1154097406d89ba01b2145c4d7051512ae21f898e895317ac13bc2790c0209da24ac5ed009601340d0448f881a1e62144c557051100d6028803488a30a0c548444f893a40a2226c293113510d62a284088867103c38444058a563dfa0a5c7c50295031e063853d0f450f6e44187d9039622721d1c36910b21fac0e2893286d30c745f38862868329dc0c540a58a8a13c202dc0a500b6102210cc36900b60e920dec67f01721c6202fc0a300bd06060f98e48825311bc26282988083122c707400d801a3c2c006800304320d043ce85d7037a151c0c0812900810866006853304b104a61ec8305025106f61a0800d074608642a38f0b132e06f21d1c0030682003410c85471e161e74020cafd0a66256c020883706ee184404c4219801a08621cccad5151d0e5624d8e590f550dae2f985eb0b660404570436591620c5c48c4341801a26b2065c37701950b2e74284b702e23c8a12dc93b062a249a0d1c1a3126907fe2a785f683d7153c5514129893632741ac81eb16820dc44fe87ab033a03fc09441eb9fde09fc0e8c26b05950606006825a82bb0e54425831710ad042e23e883281ef25a423d87fc813328e422440418b82170c4d9400d801a026401d804102b9026602081eb083200342a18099072e01642c480b3079611bc202409983d610644264059872e3ca2020c1eb083200342a190170b72000c2eb83030082127c0c0856107460cec5db857f0a8637340e882291b2901060f58419001a150c80b884c804f0e6402c8462801b009c00681eb0f06342c05383eb0006106419d83a3030a09442b785d706062edc5da8deb197a159406d80990c5618cc216840f1bce0eec08583da804f00340c281eb04a215bc00185d70ef61064181802703fe16dc3ba8eff005e086c1f3804101a2033c2058341000a15941b580f71eee0d946f58de9197a0fbc06d86af085903de00180d1019e0d0479480f706ca37b46ca8d750782088c63141ff804e05760f5841902b9010621980278bae000c0f58419060600343bd80270b6e1dd44028eff003600bc1f1836b057e186c02085651cae0a642458c650456367a013c00d004e11bc7dc810a804f07ac0c0854b0832009a0e8c1e7042e077c13941819d6607aa013c3a3139500360f5800d017602fc0c0400d801a07ac20c802703fe11bc41481d083ff009c0f584190809009e00681eb08323274426400d8006009c06781eb0a861dec00681ff000607ac0138419001a10161b2872486d70dac0f541ff88de03dc26984c2801b03442a1855f0f52161c10b89db0019009e0f58405000610642de854308663b5c1bb80270b02152c4e489cb03fe1e5c0098a29022e0cb4482440583d610d42a183a30b02152c2eb89cb080a1ec221ac41903d510ce0f585431d4d0d96001852b133d009e76b837706ca2b8c01343658b7a0d945f84405862a0c7443e44038b3a2c021edc00307461d12125c69907261ebc3c88f2b09ae192201dc53f0ef6127c3e58397049616b401d8748868f0c5c49042db9f7211bc2eb830505b60d5217cca15078d06fe02a81be8327270c0c941eb83d614ac064429d91fe0c5c45441eb83d6406420141eb853a07ac24d800305f216dc29f8f2d11d6160458288fd068e17d217cc29d03d6000c2eb830510e20f6a0f5c1eb080614fc2c0854b0c2a239418b891705f2247c48e8f250315100e29883e992420c5c45c4343817a02ec05f83430ead0f7e4d58b55115907ae0f58c9d07b726ac29888b883d73b442a58c9d0006175c182810b03d60d521d1c0030a6226721cac31f063222aa14ec29d20323b5c1bb839511621df44594395863e217c3be885c871b152c5c24373919a0c5c4d143398656269a178c8bf063e21aa16fc31f10ad0b5607e8fcc85170e3481640ef951603ba10cc9ab043222b213fc05500b2068210cc31b062a14cc46b40c991760c5c49140079296062c1e889748007001c25e80031e1614cc00180c90432151c12cc8bf062e249a10cc003019206f626a853309de0ddc4ad81698efa25a2084c6fd03f6084c26a85d30b6e2ce428b83b7021104be0818fbe800f000c0038f0a82570334078c0bb058d03be12c8218800f000c06485d309aa001c1cb84f302d203240018007202e17ac26a839709e6174c2db83c7076e0ed40788517021216c416a80ee81e303240038397078e0ed426a84f3202e17cc2f580030ef6084c510805500b2068412d4007800603240de839b01e2395c1de800681e3) (ReplayFast.packedGroup 6 0xa9c00682fb06ae1d1400682bd054e15ee2bd870f9e8a062a2bdc5df0e32183c38986830e1e15ea3a7c5b705e2204a3a2c745064200345c747458e62005c00687450e8f1b7c12c47458a7e3f943e48f291fd60f3c2d785a1150a0bf481e8a6485f716f417d8a2b0aa624e22bdc5690af6256a0d5c5ad0b4e06aa398c15d0e620af40068aa70e022c82398c01702ba151c1398357066e07ba392c49f0242068238ac00506a2059a363c49b15fd08e653182388b770b4c2dd45079f6e364477f829b020912462db88cf09e10bc666b80048473141c12c4017802e1b1c1788547047200345a084908d8f004c20c82f1802e0a7211cc2390b6e126c36382f10026005c00686df06e5141e0c581ad0e12141c06446c78a8e1b1c2fa46df8e02062a367c6c71679170e24f82630896407a2bec5d90e36199429d42f1851208e200bc18b05e2005c2be85c3129618f43ce89468b8700342e182f10472005c2be85db0e32183c386818b0dbe1e7479386ce8dbf00342e185db0e32191c3ce86de8afb005c2be8f0d05e2005c0c58715129618f44a383971e611c5617880170afa062c12c863d072e3cc43678f49117515f61ec8238802f08e42e182f10afa1c340c5800d0bb61c64323860f0e2a250c4a5893f122e11f400b47158a8e062c0068b410d9e3c9c36f470f800e1d2c4ba470d8a8e16dc40986c78b4e36422bec2f10b8600342be818b0d8e176c38c82590c1e40bc79388b68afb0bc411c800d0af91c264578317122d1c0e45a8317123915f62be846f1f7115f6009818b0b861b1c38185db0e261a0c35c849b0afa1bea381c70112b515f6723857d1d091bee38089748d8f22bc817894a85e3004c20c8f2d001a062c33f87190192191c0f542898a7e16dc40985a71fc906b60d688b68473004c11c87c91e521ecc4be815c847308e448982390316170c00682f10a8e2d04003898d041a0a22178c2f1047308e442a890303161bec48483d10a7a345c4874239831608e431e86c71e62219a363c3191e62248a29ec547168108e6363818b0b8618f411c88671682151c817884a84730ddc0c5800d0bb61c4c758877d063e0e6c11c8b410a8e22ca11cc9471176151c29e82390a9e39344b846c78d8e062c75a863d0a8e2d044ab46fb863e22a2376c7e906321f4a248c90b1226240c487818b09222422363c39716761b1a36fc1eb13191b3e4bf863d12f51b1e1cb80590d9e3cc436346cf9d5a22a2363c18b05e218f40644211951608443e346b588f23a6a357c613118909d60ba80b304e91a162458fba8cf314bc50e46758a5e295a29bca2f0a5e28da0e8c05503a1070e2a181c28923133c29b416b82d6124229bc54d07a2109c29b46238c46224c21d889487172be41c587608c7b35c431e87608c9317743c94623887210dc44b461b97da087414f83568c2b3524689815318a5184615789388c070f44507447b947a11ec41f46019a9a06722eec81d0dc916465878b4c8153102402980a907fe02fc655458f9ea220220e0c1c107fd140e2a0844e86530ca42818c2e8b0f068405680bb181915a65198a3086eb16c41ba453da04e09ca290c521109114e60e38816867b200419e425584aa362a1c2c385078d14d66348d5902a6348a295c8011c650aa66ee8db504423602122c1a5034e091447082a8882f388c20b8dc88a272da41118b50865328140ac815319b50ade15b832919f1142e6ad8c6b02a634a2284c29f17491416698814f19fd140e3dd8c3c89ff08cc1158ddf0c3636da27ec295058d13ee27d84fd09fe37fa27dcd9909f63692279ce091bf20fcc66244e79ac231dc0a98d32894f186c5288356882f14d47184001807200dc00043a39c66372c29a8e2487330e647188de10aea38a21bac5af06e90da66ff8da509fe385a078c35906aa277414a80f086731c0c253431d8dc63ac45838f431f550b0e52284db0e99032e7428f9d0222032a125c4cb14e613cc55a41eb899e155c28141c38e1a164476480d28217042c4a7847712a5070642983c4802f0cb43b24013802e2034009847b002e3e6c4fb40178382005c3f341c18026005c23d8906802f0f7c0e180170381070e009847b002e406c009847b125d005e00981c303d627042e1800d0bb61c4471f873d04961fdc00b83390ff9092e00685db0e263ac434184cb14e6392c1bb81f3018e1fc43f98ad70fd907ae0e1801309020a1400983d91e19070e2cd8013090224b41ec8013090624ca009c18b0386004c18a88fe8387004c48040d5838613a2009c0d504960034009876481ab0b0c0f580d5001a170c2ec87110d8225a44a889748587003416185c30bb21c4471f8f008587035449d424b81aa096a0e0c31d0fd5035620b81c10a7e175c183800d06d2265c2c48e091d52049c67b874f0746354c69382c302922e2c1258b9d01d62af406a8e03198a0fbc3ea43a39c1214fc2c484b1179a16dc12883a304d61dd43878a79198a00bc06d809707ce380a1b4c417001a07042eb83071ab2383c1d1850506d2139a282d0190915139e2eb830717ca26fc49b44178382175c183800d082e0f7c2db8bcd0ac9112e090811f0e91105e1ef85d703821a940068017060e010200bc49f00b21dd41cb8eff03f2005a1d1cf2d1fd6086c7078f291afa368c1e08c1c863b0c743e943799cb6139a0e0c1c1001a)) (q (ReplayFast.packedGroup 6 0x175c044845501360c2401a8f9512921ce41a080c103da0a6a060cbcf031500d62eb84e1068208fc044845501360c242dc8121093e2f344a4857f04020a840908e57016e00d204dc11f024216e412985610abe026a044c23f0682127c27085d70112116c2d480c10356172c0fe40c1893e116c21f85a9023e04842dc83090b5e084c10a87351cca02dc060823b0521022608f8121047e0d042dc84e10bae114c0e1825306123e544a480890ed23d4c01940898056030c062808884a7047c2dc81ab151a3e5425f41c38b720d04090811f08a608fc27085d70ac2157c04d83090abe158424f85b909c2022401883b5049e0f7405d8fcf038601ac17b85ab0afe370c6be8dd11be2083c129832711550f76090849f0b72395c0b3857f054331a46be822d1ba10226229849f0112047c09085b90ed21bf4019874d04263f747e58ea4813706ac54681fd097e0ed41508fdd013626a211fc12507ba36ac2a086dd047e286c2c443dd8a82127c2dc85a90b623b7455f83410926084c7c48f6d07b90ae615c83c688d311dc70f43a9886e171423885f70af63e84394872b0e5e1ae433e8665137a11a425b8047008a0ea4302450188e210dc2804747890a09ea3a2c12719c5079620683ed0d3501c603881e48e43051c0a4801b0176395a164cddf150634720adc0cd0591054661587210e8a05440ad8c308e8b1c845208c248443360c6ef82211b6d0b2605d82c88e63034480a445f8cb6117a02fc12100bd192624286488b5f168c2d7470d9526154c33b46cf91c22a820fbc1f70d9e1e3a37dc397089613ba27ac4870bcd07de2a384d903ee13d2367c5ad180a124a35ac6b5096d0a4641382908d6b3a24742416b92ee21b4460894d1252062c7e4816a82631e0c0988377079a1aea331c9bd1d121ad2156c2b1055a22fa300c1f5117d170e0fa87de89bf018426f81448b772c9c1f345af8b5a16c44ac4587954a24a22c2c8c1062e24a22bdc88d0bed0e7e4e68d7e80bf0e7c02f453d962a062a254c4a507450a6e14d8fb705e90cfe06680cf0ad90a4619f829089033a8452a827a86830414009431d93c20c5c47b4105801a04120cdc54f134e0c743944105868204141c880b906821e0c05c85d7090212a405c8341020a066c2de84a11e1a176438986e30e8e062c5838f3f06ee06747c4850782ea0be20cdc4a10f6e0e442508507033514c61c884008a0f3fd45d044bf876a1dda082c0b90682041416dc9fb014e12840ce80ff0a923efc20441258a8239da082c4bf0316096408283211e3d041616d84bf04b2062c09281050e2619fa082c4e10dc6041455a41258bbe153c09244bf81720d042eb84a10a820c141aa835913ba1edc0dd8ecd02ce2f1c2fa44a98bae2c8a16dc2db01711206182887086830d040d543b5806230a205cc013001a02e21bac3b506e90fd624c83f48173057433f87190902152455380b916421204247c54904c5120e5238f23030e12da240c53108f60d060f985bd068111ee0d58a9887a72fbc3ef4091812232ba126c4dd0b7501be21f806e831b21dc74f417f9cae12540ba804f003a12a402685ed0b5201442308acd0d5a09345a78b5b003e17ac20483e716be2a741f8817f16220634448823d10f10de61af848e838f0d140e343718b8e2d0a189c18506250b4e169876a82e706940b94035870e00d21a9c7ad10710d1e0ce8f3f03410bee55a89d08547198c1dc423988f611dc2418834835700340d5867f0e261a0c11c818b0e0225a456b86fa847306ac36f894a8357041c11c81aa8513248c18c886684c70af41bc4239857a150c33f871906f2062a0d5c00d020e06ac11c8017128a062c38089870a860af44be85cb02ea25bc2c283d107a506ae00b89450cfe1c4c35c8955035625e40c9896f0fc2282c1f68f9c835708e400b81ab0dbe261a11cc01716250846793818a8357126c5568543109e1304609858d1031041e08381ab0422088c00188af047222dc3ef84831156062c33f87130dc61c4471f8eb10b7a2c1c4598f6b061a39bc1f687c084730f640ae4107842206ac0838223800619fc38986e31572062a083c0030b7a22bc458810709021f7a108c0171172005c1a341ab801a005c0d585bd025e0fa20d5c67f0e2238fc14e88b313da22aa097cec10315041680081f511c503be10e829f06a501661118a8880830a8c1ab4017802e14f41b8401785f60dc436780170bae0a6400b8059001a175c1848040802f0bec24d8059002e175c0778397090a21fc3c78121023e0c242d68263020a0a444138fcf015a1802082cfcd097d03be1448059002e16dc2eb83710a8e04bc13185af0b4213640778309035604147ed8141047104be17d837100b2175c144849b002e0e6c56e8d910e9236442d085470b6e0c240d580ef0a0e04140a0812e81df0844077409781b6025a144c28905f50dc602c83de86d70c5449542fb80b22a620d5c309035508e614d812f9f3e09ca02cc0170e62016426a8f3106e22d046c885f30bd60e241cb85d309aa16dc56e874d0dfa04bc1b585870335016639882fb072e01642a385c30052021c803405985f61cc402c800d07b23c3411c444b8b5a112c68742fb8e6200343a284190e9e0a9c38682fb0e8a10643a782a7001a15ea3a7c745002e1d3c19b854703de09ca3a7c7310e8a151c3a78357057a) (q (ReplayFast.packedGroup 6 0x13ea04ac77b0e6a15dc2b88d8d10ea3692000c77b0022366c6ce83ed01ca00dc676804706c2104c034808505aa1cd407a8187000232cc04b866105ee02546c68da51ace0a5c2c6836d1b2a1a443aa85fd1b1207541324097830e03d402386b10c76046a04ac0111b360fb439a86f50cc20bdc2b78d8d1b4a0a5c13582c6811b00446cd82d50776365c1af8d9d01ca0fb41df8c571b463fdc5bf861f0c6614bc3dc4011806e33b46a5808d002232ca046c08d07ae106c6d0408f877a365a046c3fb07f21ad201fc03719da00460c7800182f605f401b8ced000203cc68a80f51a7a06c40088d9d007e1cd46d183c11a96367c259808f0ae215dc6d28d8d011a0a5c6cd8097058d023e6ce817d006e33b41de81228003000404a83c9006e33b401f82d5011e02540d28c56812b05f41de817d011e02541f58760812b36746cc80011b3e036c01b8ced007e025431586330866352a047c0011b3a036c01b8ced007e0b546cd83ef012a189431d811d02fa0b5401b8ced007e36746cf8d9b07de0eb462b80db012a18ac319840d085611c421e86a68003065462b8d9d01b600dc676803f011e0b540718000832b0f040becd9d1b2e1bdc312863b05aa00dc676803f023600dc67680f301ea1812008cd9d01b600dc676803f05aa05f46cf81951b2e111c37b86310c4a004412341958ade367401b8ced007e06546cd83ef081a1d320cac1950bbe00dc676803f05aa069633d83ac832b15bc6ce803719da048e01f8d99081e048c3a64189881e06220bec17b0dfa15bc6ce803719da00fc207817d1b2e06261f9874c82fb0f040bdcd9d006e33b401f82d518ae1c9c6cb83ad02470fac1f787611b35038e30c86390235037e071860a81af00dc67682d5037206d468a8d4b1a7a061c35e40ab9fee15540f240379b3a1d7c62b80d70156366401b8d9716ee2de40ca84110a1a369206bc0d702f634f406f8c57009a048a06fcd4b006e365c0d28d9f01ae1d5c25882d501c21874317886901be32ca0bdc17b034a130c3ab417b806e069406b875702fa26d409340e1807a057a055c735034a00dc1d386a9078900de01b81a50ebe0f2201bc5df015632cc01b82d5130a187431780d70eae12c46d0817b1a7a21a46a540ab81ae0b546ce83bd18ae038405586b11e1e2f5c6b38f2b100500de01b8189196502ae06b8d9d0e6a02ac3ab84b101c203620c4c73516f20ef46d1876513f100de07f8d3d0eae12c41de8c571b46367401b81891a9506963ab80d70e9d065606b875709620b543be8ff70aaa1a6a06bc75709620b540c280d71966014c0ca8d4b1a7a06941558d971b3a03940e786591e1e3fdc3a48c568557035c6598d4b032a34f40d28081030a1d5c25882d51b3a03940e786590cba3c3c31983e11b3201a420786eb07ee315c5eb80d908620aac6b381d11b190fde6ce83e11b32103c6a5875709620b540c280e50e6a0f042328d9e87c3177c06b8cb31a96065469e81a50eae12c416a81851b3a03940e786591e1e1cd45bb8b7917ae359c1fe881281b30fac1fb86dd0855035e06c83e11b2e06143ab8c57096236746d18037806e035c16a83ad130a0fac1f7861f1b3618cc5978a5f081636942b8843081b3352c6ce875707c2365c06c87350782367c0c284b105aa0ef46cc840f08cb04f43438d14827b069c35e8465027a19521f0c3e101b303646a543e1830a1d5c25883e11b3e147c1df8d9d1b32103c382451f830a0b5462b87271b390f861f08d15030a1ce402182d50e6a0eb43438c5687c3010c0c287230d42189c28f80951b320fac1f883e08e4706143ab84b105aa18bc35e8d4a8a3f147c6ce43ad930a035c391413d9db23adc1d6801102791dae62b82d50e6a2de4787876a8efb1cd41f583f3015632ca3b5c9851966200c3b2cc1b07fa0d4a3b0c7e31b41148e40f88250a462082290c5230a411d7e39a86a88eaf12946d04103824e048c081845a8e9f121409342d585aa352a07ec0fd08ad025e12880968e9b036c62680948e3f1e9469e42d58e6a0b5462b871f1a2a05343548cec8e931cd472b463187e618c238fc2d518ae1cd438f8fcd1b410b5603982d51b411ce61f98d9c84cb09941244735851a3682382c3f31efa1bda37ec3bf1b311b762068d9a8d6b2ddc5bc85f48d4f0ef46cc42d59a960b5462b42f788220bda302cd3d11c234522efc3bd18ad0f861f08d9a85ab1c140ac82d519d916be5748ae70be914e605389948137026c3ee40d581aa14e22d5ca93144a19dc5348f828aff169c2a3839309dd09a600282691dda059a2b0c2450649157e0e2823e89d32c5c1a08a24898326941a0899c897f36c46ed822718e111de35385f688ab11d423887f487bb00745b642f78ae210b2150c74920590a6e21184c0852307f41298b6a84ff09fc0fd425398da230211fc47f0d6908ee1dd8260847307cc0d5420b865a082a10ac00d17f5084e0068f44841f0c042e88308800300045be41ed8a7e160458e841d165e2e020e3c881062a222a0e1c1a1033a03fc5774107841e24d206ac7db038e0714500409b89d2071406a8a028113003401ac3410ba602242a18035093e16e404d85df0e261b8c060837701873f6423040c1960e062a04dc5430b7211bc7c58ad30b520ddc4098e1b0471022611f84e103fa041a01ac11f024208fc1a085b909c2) (ReplayFast.packedGroup 6 0x103c072842d0d623c0c00a8045099a0092046c7f10a7e3d3435c8dd506ee2bf40468f28808f1ff40b487ef0fe211543fa8047031614bc2a7825d03fe1f7c3cd872c808f0fac21b85c70e761cdc3fb8c9d15d61fe4263855318b6062c2bd83a91f421ca456f81390d721c2c1af89bd059e011c79a41698fde1fc422a87f50fda109c08c8476811f1064047411d8fe21fd41f584e11ed61ca437186b91dca1fbc08e87fd012a1fe42cd841907a5057e09187ff0c1a17443f3832d0fd1047609187ff0fea109c08e40958fee048c3ff85cf012a3a7c3f740958fda1fdc1be81230ffe178c23780950fe2152c2e38e4f1bf61ae41d38f4d188e14642a184dd07be2dd4253413d9d1e083c2f4411d8dfe0472091c59b0bae062c265800d027a1ff4091867f042a1c640f9848f035504f629685d70316166c2658123042a07cc0de8549035504be7c687f882471ffc2de812f0fbd047630387f882371cf43f885c1072e003408d81f70fbe0464308411b8fe217043f687f51e1a15f208cc54f031504563f68545193a0e4c3fc811d022a163c0c541158fda046c64e87f90b7e04742ec87131d621ae427085d70e761cdc24e84a10fe61fbc3e984391d0a3e7408c811509a21c2c2b7818b0b562be41ea81dd1e6904762378393193a151478684991caa05d40e0411b8a4e14b43fc8c9d0fed041e6ec84f081ef03dc0838b05097a130c244811b001a384a08dc127144a33d2083c0f70986122408384190611041e07b84c309122c1425e8127020e2e6c0068d00820f0b7c35640f7a06614fc083811b01ee40cc07a8f4b0a7e16dc06781b5037606e442780050aca23ac2c08ea71e5a3b5c0e8811d0bea174c25d82ed05a60bcc1e4411d80260c0c4d2871d038d046e819853f020e3e3419f8ed281ef3b4c146811b01ee03d421781b5067e1b1c7c6816a8237003407b89f0820f0a3426940f78a963b4a07ac393193a023434c40f38afe228a06fc1e101bd038e1298b5281c3170c3fb40df849229f459540dd8942152429c40db8f8a3d545d040d988f23dd206bcef3073a40e42254097822e2412003c259000e256c056809706ee05a2056c00d13e1025e04b854715fa14f204bc0ad12d2001c4ad847317221c4c35c809712fe2a4c4de40ad800e256c4b48473130e2e4438986b91c9e252c2e080ac812f25a4003895b08e6261c5c887130d72393c4a584990ffa025c4ba400781ee001a055c18b001a29ca003c0ab0b7a001c4c383410006096c0d581810315001e74987131d6202ac0c580071cea26343ce8258815702ac59040cb8b82003423483cd1ce502ae006867f0e263ac437185bd0316032c05589868197342c12c40ad9d621b8c006818b0157092c12c40978d721a0c55586cd06b9025630385cf0fde18343f8837d08de15ea047c7df062e1fa2046c8eb016614fc5c08f6506de0ae2045c145172d019e21c80ca807f278c01f81fd061235f201fcf13020e0ac475f89e30e1e3c4a01cc1f5116500de1ac84fd06a900463208e2e801f00043838368801302f414b90208003352c0088d9b000210346ce4001801e36940338d95035200046cf8da10022366c042803719da1cd40048c57007203740af80950c3a0a1c317808b0156035a004c03719da36840078da50e6a019c6ca808d001200fc143808b036a34f40c380f5037234540d480011b3e0b546ce84b30c8604f43538d96801300046cf80111b3600dc6768065001201a468a8d991b3a0ef46cb844707da023a01fcda1001e369421180671b2a06a40008d9f0022366c042803719da0b5439a86730caa00fc6598087012e061c69e81b501a60a5c6c6834b03a602ae2598d9c812f06a40088d9b010a19cc32a82d50de23672007c00f007e32ca04ac0630129003e0338d95051e06a40008d9f0022366c042803719da003c62b80630072037404acef102bd003e0078d9700ce365414780011b3e0ef46cc80691b3a06a40088d9b010a0b5439a80e5096633943758633030a03643d9400f8002367c0088d9b006e33b4223800f00ca002468a808f07da3672047c0111b360d7c01b8ced008e0b541c08697062204740c281870e3d003e0008d9f00ce3654007808d81ca3672007c0111b3602140d4828f011a315c1af803719da111c02382d51e323ef420a863b0d2a3c4432a838107d60fc4659804b0f4e39140c2825101be1b9c6c6800f14fe090c6c4408d80c6037477880e080cf00046cf8da10022366c01b8ced05aa1cd46ce803f01ca12cc65980870b1a36940338c57007202ac0af8fc31b2e185c30f857500ae19a43198d8d01b202b453f81d104a236246b381d70485019e0008d9f1b3a1cd46d0803f1966021c2c68da501ca019c6cc80111b360d846d1857114263c54358899080cf1cd4043858d1b4a06ec0088d9b083e034c2fd82951b1236342ba8379011d00066d08095000200dc67680951b2e011c0088d9b011a36641b0841305aa12c42448d9d01ca0fb421586b11e2a1a546d18067070613e427085210ea2148a04ac0111b3602346cc8361082601a401b8ced05aa1cd41e08d9d18ae368c072803916fa1dec3b586170c9e3b641d784fb0b1a36540d48b611b12022c0da81b91a7a34540c38171062a01d2000c08d1b2e00446cd8d9d07da03946cc8da3000234f40da80950dea1ac478a80671eae))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec0eb802280f7008c24f85e71dfa3e2c50f807b1f2605ec1ab407b80463bf47c5811f093e287c1c38023093e18340ed85cf0b4216942cf807b1ca6179c37283c901a202fc73281dd03e2147413380b7058d01ee011849f00f6196c22d84ed133501ee01181d7076a01cc02e85e30402077c0f081d50046127c2da81fd04a20614306859f03b6172c138826d00f62ff42ee856307ce317c1d18dcb18f209f4314407b8046127c2da81fd076a01cc02e85e30c1a167c2e5856303b609b4138820103be179c07d814b042e1b541de80bf065e0f8c03d82c9169208a46a78cb51a3236dc6d78db302aa0fbc410407b842e00440724023804601ec0ba804f01660634492868f02063bf422e407b80460f2c2f3860d0b3e01ec0c681c680f71a3c22c84ed0ddd008e00a802308be08e42f387c5042e03ec2f380e508f234c409b8855038a357a011c217047203ec2f3807b0476092c37680e508f2008a125c5e317d908ee03d82390476154472985b50c1a3bf42e7850906ad07762da85e303b908ee28e807b847203ec2f38721077a01ec2f180bd01da087411d8247002208bc1644247842e039211dc239042e08841cf80e48473129410bc4c50bce03ec10b872102ea125c24d807309860a3403d8e57003e3ce400a812704720adc11d868a8473216c49f88071205085e7c685dd0985077610e80d103d101ce7f984a500e5073e1d588a880ef04dc166892080e7073c0398175174612840fb81dd1d4101ce11c80fb002a039423c81cf0d5607f425085e7029601dc61980730bc6186a0e7c0fb002a039411c85e7042e1f1409383dd0d12294c0e7847900ee2eb461981c51649085e07d801501ca11e42f382170e42090e67f8d31029a357a10bc0fb002a039423c82390bce085c13d8242842f051c0a4802d0f6a033410b80228487049c07d801501ca11e428282428473092c12384a1093a049c07d80151052039423c85e717fe178c67f809704721c347d1424b90521292123c0fb002a20a4072847905b212946044243894a31d211dc137012d08e621d83130c45085623a847912a5083e20f869283ef049c0f2c175038507760ba8ecd1fea0672039c13700e630e20ebc65b1665074e7f18356839f049c0268480838f2fac0a381510029025e3f3809710a903ee07d85e312c906ee78286e4822b0ed44e283ca816f18342cf902b03b623bc2f380b7022a007c1d98e570dc9045605a80cf0a1e303400d80ff1e1103ee27c85e7120e06ec4b481c71dde045429f88b312c603ec0c541c79ca606ec4b4860d0bce241c1068015038e0d4417181cf1b72346c0aa8d50839f1684292896301ee3f9429f813f094a317a0e3c1bb12d218342f38907041a005448d832d1b52369c292896301ee095c072847f129d06ee2f38021920e0084196891a836b2fac53041b3822e00520d2c47906e1066e4e48f0c832f0abc15888da832b1ae44538dd51131063e7e28e9e8313071406c418788f22cd20c0c5f3032d05f60c5800d156905ee4788e5682e311c42bd416b871a20620b4c00d1efd040e081846282bf0ac4109414f865a172209ec14f0e8504e608b855e826b0e5c0fb412f800e264a079c7590bda3b0c13f826b1f1e06cc7c3820101e63fb2039c0730a25048e2948338816f02dc1a140438086062208ec0030cfd04565f2855d0f9d03960d68d3b016210644bf40b1831602c469d8b75130215bc07240b1921602c44c0811512f218f44bd81ad0a8e405c08a897901622604485863d12f613540d6854709de0ddc6b887130d72254c4b0810b1ba902c60d6811512f2151c05885cf15fa08ec30640b192f604744a180b1121504760d6811512f2151c485856f1dfe047457e897b0436153410685290ac636fa08ec115072625e208ac90b1a7604144c089610b9a14bc08a811d1286181c4bd80b181620e2a08ec1ad0a92127448f832d033504562978961023a250c4b0895312da005422a81150d86254208ac953035a1ae408a8aed10c504764a984cb08aa197a08dc14f1a5d045635c868300cd03ee2928bef0dc207aa077c2551f310396001867f0e2238fc4bf8f01031502c61e8896c812b178c29f823b1dad0246106800117da03ba047c5530a4e3be2046c54f08ed011e43d8016808b14fc37d402584722ad200ac0250ffa005402387ff02461fdc08d8045008f0054023818d0fed011e01287fd008e12bc3fc40478c0e005600a87ef011a1fcc21c80250ffa011c3f68f8d0ff212340c5408d811a11bc3ff810b1f721bb2046c08f011a00943fe80151f1a122474787f90ba2154c3f38e31041a1f0c6dc408f811a00943fe8529025e0052046c0250ffa1ffc29987ff004a1ff43b1818a808f0234022c3eb004a1ff43ff8123022a1fda012c025008a011c09187ff011b3fcc00a4045804a1fb404680450fee02543fc8015027a122420c8fb901c207f43ef80b10fa61494048408d804a1ffc09180478fee011607b8014804b011402387ff02461fdc80c8024808f1fb40c684870fee12f40af811c808b0b743ff81230fee0e7476b8025801a1fe433f87111c7e1e240c540158fde1fd43f88455086e011c04687f7002a112435c8f4d0a86023c1ef40158ade10dc2e3873b0e6e0dec1bf837d0fda15047688f4d0a961ae42fb84771f4226f4395872f01f619f43328135096e) (ReplayFast.packedGroup 6 0x16bc04981b9181d024e2da830505ae0a9c2ca859d16120bf409e8207046d01c62da830500062d1c2f885b900e23d7c0d8807d961207e400a40718b6a0c140018b4703da16dc0388beb02f205040ab8b6b161207e40704009801216d400a85f10b6e16e4069809303fa038c12980eb14ce01f40fb81c3144a2b2a075cb2d0b6a0c142f885b902b206d456581b1028205b2069c00901a616dc2da89e281a716d400a85f10b7217bc5a38bcb03f20c1458481b102823d7c0938a250b5d00262da80eb0b6e03f412980930012034c0a98a4b033d054e07585f10b6a16e41db8ebb05361a1207ec0fd001216d400a85f10b72054c23784c505d1002604985990b2a16d40688293056a002418481dc82a703f404985b5002a03ac2f885b70b2e16e42f780d302a60d4c5f586d514c23fbc0a28155144a07c20a9c5f10b6e16d42dc8b6b16ca292c24583b705363aea07ec0eb0b6a17c42db85b903fa083c55784e502522b6414d848b16c903ae2da85f10b6e16e405d80bf01da03ac094818d05820aec0fd80fd002a094c5968a67036a05640358aca81fb16d42f885b70bde06ac204822101c2278c2f885ef15122d1c605815902a616bc07e8b08844316d45b58b53042f000c182418d81da02ec00a85b506122cdc6248159031a01ac81f421596320d52107c5b70b3216542da812b1e0a0b1c0eb8009149508262db85b50ce107ee2db8a8d0e8207f20dac5b70b7205640a98ac1036a2bc20c6c18d15f507e62f885ef02a605345448f930b5d038e2db85b503fa038a0f8ca5d02a62b1a0f6ca2d02b505562db85b50b722c240aa8ac083bb16542ce85b5052a0a5c17a89a510022f820ebc5b70b6a0a420cfc5b50ac6200460a418da06229d209fc253159504c63368ba8823711fc098410d822e198a084c3d10d75041e6288d4702a6344207ac20d19dd032607281a3000630440cf8176818b1d2c71a8a2281631324292865e812b046c639407197d606aa020c2970081018607b84a50a7e23ac05880f500c2063403880c51fde1242038c07101922dd404a836680e314fc0648b75012a3bbc011807109ee0f0411840c581620572038c0c916ea02540c680b10f6a14fc06288f31da610842f68eef004601c42f0806d80da0002064c8eb016214fc064844d11d22bf4796839b03f5032629f810715fa1354064410791d602c438b8ed28203008c40840b1816216843068547020213dc1e08eff09aa0f3c0848230820323ac15f80b109aa135c0fc84eb03ae30ea058c1010a8e041c44284f1027e03d40588ed311d61bbc52f902504d104062a384f101ee1064352813f1dfe04041808ae5094a0f3c0008e130456319a080cd0b0a8e13c4442813f0b6e17441c487750d3e23ac1f3826b04d216cc080810d0331075e34e8ed28323106454c410981ee1292064c5cf0bc60eec28d40b181ee063407a84a280db0324106829c80c307440758a8509ed015628b900500c1011e2e0846c804f01b43ce8c9d00aa22bc26a87cb000e405c2f985eb0336011c08e871b0cca0424013853b090a02c202ac4d500da1f2c003879d008e327480b85f30bd6066c08e871b0cca04240138055090a039429d831f0e4a216a084c8f3153e0422036cc9d00d905de1b58916821707fc793894080db000c08e81d7021603940bb80071dae0ddc26a82ef03160644488854b03da2f2403683bb049e105a0c8c11d0e261ae44a78f9d12bd05de38d86650e2238fc38c860f0e261ae40bb8211128105de7b584b70a760d2449f8177032226f20ebc1dd01ee001c08e87111c7e000c0eb86df1e35077608e80f7000e1c4471f81d712be253c08e87130a8e1ae457e837713823e720ebc1ff031507562a28fe680ff01fc22841c780fe18da0ddc07f0c6906b603f8608815f174c7fc80af0a29064e2a3857f05e105ee5378ee480e3110c2db8071078505b67af812682ab289400184e8811b02346e985771c1502362b885731b9d0216213808c8107029c3d5407f80fe020c04285bd00fd02162ed800d00fd020e38986830cd501fe03f8771062a1db2040c489004501fe3ca878100fe008c243877880ff01fc011846f0102021404187bf0d961b441bb864d0316203c3c386f915fa1e2a0a8c1cb096d0456111834082070cdc4d440fb9c2e348c6628dd11ab237e42798e0900ca069c141816c816f0ed413b407b820a064a039cfb306b1008e2f1802280af077c554402381f6085c0118015042a179c02b872100e63e4c252824280e7015c0398e5700f6007c1078e3680f7179c02b80731cae007410d80fb042e005401182150daa0882039c5e701f6085c00a8023042a02f4197821d1c5e36dc1148dde80af179c72980730046015c03d81150bba08c203dc60d0b3e01ea02bc60d0b3e394c2f3805700f707741e4405781f601cc02b80b70376091c011851d00f6147447983cb0792177437288530d3a054405f8471150a12fc1cc8c6f10462ff205bceff020602dc00a4151905e20b42b485291c65040e2f38149019e1b9205bc0fb042e008c10a85e7094a139c27f8c7480f7008c2f387b5028e29840a8405780ae18342d08b810a7e0e243e4820880af0f2c02b83630791015e0398023079604540c18fbf0bce051c10b83a5003a015c10d897d02a2038403d83c90e660e7c0d6407b90e6313c1158d688047)) (q (ReplayFast.packedGroup 6 0x2c1c880db060a34846fb83450242061474c8e5718ce00f403a8d5680630cec01b401f872200c424e801f080e10d4090811f0066002c05b801a803f15242a2801e8063002c05380310a8a006a01bc307098237ba018c4a50ca61d72015c3411625007e005801b8b0a00661a083e88023039406589988017002c2a4844f072212742838132801712741fa800b003e0024008800b0722127400c9039193a15143e681c10036030c3da845303b6002403c87768037151481c8391093a02945c9844b01510066005839105f20044005805100820fd41c8849d07fe14c42f58019003600ac1db84248057021c01f81fd02ba027405181030926074c126401b8012174c1c88087093a2e844a480710036057200cc391093a0ffc008800b00a2292c1e583c7002a02d406880cf1e0a00640158453065100ae0048a4b0bd614d45d281fd0a390046005802b00220ecc1c2402b80160fd424e801f8a82002425285510be900460088545071d00460058391093a004417c83fe8023043c255801100de0054237843f06b6007c018800b00a201041fa839107d617ac1fd802b14960f1c1b78037094a384c22282eb05ca142c30a804907021a44337803f0c2a12941ab804b200229f45058e25074604ea01bc0090bd600fc5ab809d094a00dc0f482308057002400f802f00560dd4161401180160e4417c84008017014402083f5072212740ba81d50802014c32b8031003e043c72b80bd04920e440ba84010cae007c72b832f09562ac424e8a1b195628540ea8503015e292c00580fb002214aa029c175017e395c392815c80a313d41ef404185ba0102025c4a503fa094c083404180820e4424e804b078e28543e68f89007d012e24e81750a06075401f40418096010402681751cae140c3cf40418012012c1c883cb078e114c50a8421054a3e242988973010e014c28680410ace136c4a481b6809700241c8849d08c212ac2d185a90b5a16c47b68f890a6205d41e3869d076e14445d88055172d006e02f876914410066035814508821182008cfad000605d400881ab0a06012c72b80bb017e12f4256879f072205d424e85030032006c0398357040a002c45f82a905c238ca025c00902ea00440d58503093a0e4400c801b00060b5c00e801f009a012c231874708c22e4c1df84a50b4616b42d885311eda195c28a80d1019e137c124800b0c41006e50d83511f261dfc095801b0116118200cc1750a92113a008c6d5003212f4027811d0e2238fc38c860f0006175c07280110782024c20c812f00a208040f0809f0105014636a80bd00a1024e0fe87b50f920a8409780838216062a028c54703de09d2008c6d5017612f405f8003095a0042025c5ed0bd61254028804b081211ea03fc0090be901f65088821026e26c2038c0091daa080a02dc009093615240418d39014e055c02d8ec3040209da031c06312be005448483ab1239018e69f893116ea018a032cf6b136e3b92031c91d00c60c5449840638e060194031897680cb10644ba406383160176006870080b3007c50d40578a7e1a6464e8393051606fc0e640098be216e400485b50251002602c80090bde160c031800900ba2eac605806500c60174605805900ae16dc2cc85950b6a03a47b4405d80ae16dc2cc85ef078201c444f805d03f901c602b83c100b201f40388c1480fb016402b83bf012501c602b8009175e300c2ba814316d62fa46018009175e17c42f7840904f22aec1f9825f11bd018e02c80090bde160c03185b5181616dc525805900122eac60580570b32165428b80e900cb08bc5b2406380b200242db85b50bde018c2c18ebb00e212c45258059001230545848baf18062fcc5a38065034e0a0c0b780e7081e18cc0e340718b6a16e42454063877e015a02cc0570b6e17bc02c804f03fa0cd402ec1e104e9016602c8057001217c42db85b50bde01741e0858902ea09e420481d704a61acc104405d80ba018c08880590b6a16e4512829900ae05d43d5406380b2015c00485b70b6a17bc5b2825302ea09e202ec0570be216e40fb85ef0012017413c80590b6e16d409f40598a9627c402c85b5042d01760ba805680b3015c004805900ba0efc2bc8bcb00122e7c02b85b70b3216542da8a4b0a3608bc0748b5280bb2f142da85b9053101665e58009173e2f0402c80570b6e16d42bb8f2f07822ee4114800101d22d4c271800d149d015e02b8059801215e202bc057001201645b9807d175d016602b80590466089c5c3405980ae29ac03e8a8880af00242db85b500ae292c5458a89175e038c00485b70bde077c02c405781d6038406985b70a222a246018c1500c608b45e58b6b00ba015c776807117d22aec5ee807f161103ae06980eb151101fe1f981af00fd03ae07080d3078e0174071c22d16d503860698009175d034e06985b500120c147d9830881a700240698b9e80bb017455b40d384662a0400485f10b6e17bc1178a6703be2adc02b81fd00ba102452c8a3f14f6079c1f980030411024e2db85990b2a16d428a8a4a80fb0024115822914e101c600485b70bde077c17381e700b328fc0fe4009a046002402c800d1795016603880090b6a0c140018b4700fa16d418285b705ce05145c3801b17d6286c02c8b6a80e316e400485b50be217bc0f68215060a0d44001811d168e1c643338071024e) (q (ReplayFast.packedGroup 6 0x268410680ee8067003401988cb0c262352019c67f0e32191c01d80330d5d00ee0f588c2806719fc3898eb100c60f4473a40098066239c47b800911b900ce18b831d13ae00244e74031923e00c418b88f480630c5c463402b801a175c33f87190c1e00ac072401f803e00c408e87111c7e2c8455381ff133100c6003801f023a1c643078003006203942eb800d025e062c81784051e4e22ec64e87088063342c01380e5023a1c64307800d0bae00ae097818b1e4e10144a3401f8026000c20c800701ca062c00f83170eb622c40ae802b00c63c94457401f81ca0d14006801f00c6246423e811d0e2238fc38986830d720b5c7428b8f170a2ecc791401f81ca106418f801f116100ae34c8aeb05161ed426c83a10065004e0098007000600ac1ef8d0b02ee03940c5803b00123042015c01303220f7a009c00700060f7c12d8a991a16004c08e87190c1e0034072818b1e4e05da012c54715fa066c79e40078006009407b8007154e017454c802580060094015854701ee40ec09a849b03ca000c01285d700560c2424d8167114500960018049002e003407b8041006200940098027205e3c8418d8a06804b3ee42428b8f06420d5c0e88395004900c60248041000603dc00b81f3001a19fc3888e3f009600c402382a706ae0c8474b4047801a19fc38886c10e32199c77c8235011e152c10388f70336009c47685190fca232c09b83a7008d00c60098031011e009c47b404b8082000c006867f0e2238fc2de815f042610144d382a706420d5c009802711b101260208049205e062a024c0410006342c00680490e0222f2024c00d0cfe1c4471f8f010d7d010600180f7000d00d630180c4804b29843d54003804a000c5894025831600942eb8169025d009600181a30006009401583e8804b00d4024802500820472024c01300be01ec0098e9300831c4471f816a806b000c1f440258006068a00fc06308fa3a4c38d86650e261a0c35c848280133c940314003804a007c2d881f30b52168c02080090682000c03180350bae014c0c583d10612380a012c0490681007e1a0811d0e261b8c001801f0082012c23d802500a22cca012c01f0082012c23d8055023e115c012811d0e3619943888e3f0e32183c00180150f1e039402d8315125e062c00f8041021617dc12d80891cd1016e48a891b0396221a02ac01f0082012c23d811d0e261b8c0018d0f00a30ddc060403580a2041408e87130dc600d42968041035607cc55a818a806b015400f8041006a016c003808900be00344f3867f0e2238fc3c489e880bf00fc2e5405b8172000c020847b03e6047438986e3156a274403180b9023a1c4c34180411282402c42d4055868a014200fc01f068101460208176803f0104028801f02ee047438986e30006015200fc051023a1c4c3718003003e01561be83b10b1602aa00fc04103560104001811d0e261b8c00f81f305f5014e02081aa803f014400f811d0e2238fc3898eb1008200942de805300aa0c544f589a7061a191202ac31513d1014e1be80aa804b062c08e87130dc6000c020802480a30144020893e80a3014400f811d0e32183c00180351822256c015821112a50146020811d0e261b8c23d81f302f9007e00f804b83e6012608e87130dc605f200fc035008211ec02485430bae012c00f830902ce05d424a8a1b04f1012e020804909c20322024c419006901061a0811d0e32000c01a8549031601041318341031600d40018549037a001a020c341023a1c4c371817d03e63ac40c580350996000c5838377018e2a6201ac049022a018c1ef81050006047438986e3156a01043888e3f0d0613844558319175a2e145c78ef5061e00d47918fa6808301047c08049822a22f2020c11507be041408e87130dc6000c3008ab511f500fe01f85eb008209e40ba803f0bd601041398fb70545010601f8049014e05d40208550809317b42f582771d86067201fc03f016617b41ab8175068d00fe0b38345007e090400280490bda09ac079819c80930f342ff806904a20ee41408ef700920f5c7a583e50816107419181ad0aea1562024c5ed0016029c6508af6807f0d442b083b90ea61a8c2a8402b8056342c24d88a30832151c040803f1682005c19e8192807f00ac55681350936228c7f7817504d60122015c49b005605d41ca87ab098a0134362402b807e0d5c582849b010201240158d5d06b22ab44308051009602041ac83b70a3201cc1824051960a00fc1ab805b09361924028841f078e060c62e4051807e21841ab8aad020600fc04087d08097040c182404986b20d5c192824507721d4c3518b04807f016c01f8b0500833d2c38a403f9f72126c03f826f033a018c0b287ab072a09b415e808100b611bc24286cf035600544c484570082142c01f8614808314dc33a8a170cf100fe0f981ab152a262201ec11715da11d40b040378a92126403f4031832e23ea004c0090b7500ae0048b8c8053002410c401f8012159200dc0091a710066004881280230024594400b85ba018c00c83f500360044005401b8032161a005c019001600ac2c3401987b2035c24e801900160684053801a8033002c252801f003200c200fc009003e00a40058391093a32742a2844b10f6175474c83050daa078c0b385b308a6070200cc00b094a0c1401b854903fa35ec00c8252806f) (ReplayFast.packedGroup 6 0xa7c6f74005800a2162030c00501a9000e030800280cb0014398405f800a056a02ec0051531016e00283de80b300141ed4057800a267a02acf8d0005014e244800280a3394c001404b8c1a000a024c5d10005011e2438002808b00144974041800a24aa01fc005127500f60028934807700144804039800a0b1201bc0051229006e00d81a100fe02844fe4035800a0d32019ce8f000500c67d28002801b000c7298489001900ae09680028053000c0028487031d009e00283008047001454980268043001460840118a4a33da004c5c50b8e2592003c56b07c6003c3fd807d1a4100160018011001200145728021128e17440488902800b000c0048011002a02040728007127e001428084370ee6008c23782ff120604dc1d581871cf639b420886c30d9219f419883330d721a0c32586db02c606ec32882cb00c500862f280028013000c0028015001200840308b7500ee2432010c0030316001404080e5004611bc04280030316001400a802308de2dd44898ee700c500260018005002a001c0048b75120a0eac48c40098316000c002802308de393c35c86d90d6e1b0404080e516ea0df40bd8437099600542e3806502e2002425a8e7b096e11ac14781a90ab60c2c07c81d905a210a43b381ba800b000c0038011004611bc4a78941000a01844b1837d031604240314005800600444a0808101ca25a45ba8907031600144b284cf0a9a048a002c00506ee001c4a7801112820df44b1803115f900164b480030046005404080e50022250421380210b9e2dd4002800700560f041dd84030066060c0148963028e1644297809519d100ce001802116ea0984018c547006500ae001808101ca00444a0842700423864297896315fa3cc42a38dad031622cc6e2823d12350086001896516ea0082008c011005600c412c8003002200ac01b8035115600545ba81ce806f0044355802b07d2000c01a801500221aac01584a1062e07f45ba81f50a5e052c47f81371a2500d6008802b0067246c18b88b28063000c00288ee805700fc00d40118006001c0088015024e00ac018806116ea1a645f2818b0066253c42f896912ca241c08b852901e900ce001801501020394003803310ba255c4ad8905038a14a41068d508067000c00a808101ca00cc43588670a9a1402019c003002a020408680e48063000c00a808101ca001c4b18955021a2192015c003002a02040728011000e32745ba896312aa2194015890c8023000c008800701022ffc76880e5002a049c2a58eb50062140442f403189c207f40e28117021a00e467040118006001c04080e5002a00444b4895b021a21aa008c015000e049c01880110a5e07240018ae5095e219a015c1c50079004600182ff004602040728007024e005427083eb08de14bc015885f10aa10dc09b8011168a39ec66d86c30cfa044c0ca86db096e0ca40ba803319460f341598eeb02e6340a008c003002a217c17f8855026e34d40018023000a0bfc2f0814702923d543908beb019a0044233402b822e00aa018c003002a001c4a7885d010203940c4818a8057001c093852f002a071467440058006008c24484a50aa2000c01587590b3e17942f685eb000e049c01185a716ea0f040ba84ef081223e4002884511e23b845d6817e800b00141ab805907cd00ae2f6800703ca000c0118489094a1542003c0070005009e04d8744804b2b94001401f98c635d41168dcc802f040400140138bc6000a006c4a51c0d002e0668e948007000c0134009886e171c2c94007890e008a001c003002604ba001c00300c60094015803f006e0394005800d02360052001c0170ade0024001818b000e132c00f862d00c500665048062801300c40318547025e00240728025005600fc00c4013883200aa004c18b0de6005c0048d0b0069002600186f3002e15bc00983190012278c06e40358012062c01a800d0272005201ac6f30016005a019c17507821002018c02b0832009a001c003131100ae001893c804f000c2c240258006161a00fc00312d5005e001894c8027000c494400d80062572004c00310d9001e08c812e8007000c0048027000d00260018009002e004c006876f0089005e0ae80130832003629e80ac800f002400980070016003400b84190055005e00180090016005c0068be50bae0c14036400d8006002480c879d0bae004c18280f08013000c00380130012007c012800d0cfe1c4471f8f01001a000c00380130012007c33f87130d061ae401285470832327457e819b06ee018c04c8034804b066c20c800d0b7a176c38d86650e261ae464e802512a628d429d8a0c804b0094031401f831600c400480070006003433f902f0e32183c00f891f1e4e3274468401f801a153c817801f158622a2018c2590006001c006800909aa14fc3d78f2d100a037c653867f0e2238fc5c2854b0951002600f8003001a0024019803b006219fc388831d1c7e2634817854f11a6053c464403b806600240018d0b051100ce004801f0026000c01984191a162c842028aa680670034018867f0e321c443238e8b00660104202803b04162332020c8fb119618fc46a4033801a00cc18b8f4f13c900ce33f87190c8e10140f583728063015c09287ae8013007c00380130006003400b81f317ca00ac20c8dad006219fc3888e3f001200cc3c4800d062e)))) (q (q (ReplayFast.packedGroup 4 0xcc07281cb047e018a008c031000d003e0e58b0d097100362ab8f9b0aa6152c0038049007e000c0148ed100960084022846f007a02c4020400b8092001a000c00105ae009a002c0050081001e0138000800b109c01f40018056001400087bd168a009402b8dee800b00040a3802d004a0524066821f019e00bc05a856d001d00060128001008a00ec00a83ab006d00060288047000a001c0008956800f01440238904800b001c4b2890700030014000400780d2001407280150d021b6435c873f15550006106832b00220002002c00502ea002c003800d0166286c076806500be00e424a81990dd2060400d400d801a007410d804f19bd00360058051001a01a472b83bf017a02ec05f821d095a15ac007898d1c2a02342ba8dd0800f002c028817507820014034804d008e0efc72b8aef1e82331c05e80bf065e03fc10d8aa11d32001a005c005001615bc028800d02ea0f040c28069003e04c400083bf094a384c54d82251af2010c656401f8016007c00e821b19bd007e7ef8e568017000c0ba804f01661b4a002c051008e01a40058003024e008c012800519ee338c294806080231e345f68be5003d002e0128069024e0014671806100220162002c677012e0834000821d000a002a034c05300a1001604b832b000a06cc010400b8016) (ReplayFast.packedGroup 3 0x64072895b08fe008c4b440058052006c00c80e5000a008408b847f0046217a002c02900360064002801d01ca003c0108045004739b40a689b8801f0ab40e5834f0d1a19940a840058032007401480e5001e0b6c002400f834a0114158800e800b00a42138005128224fc0e589ba803b001c024801c80330064018829c803300640188906803300a400c8031120900660c585c7003217e402a8b14803311d401180311226006448140238e52017434186b900ce018a00dc00b0066039400d81cb0046271c01a402380520a1200dc00b003600a4010803301ca011400fc1190a010076237804a803700a4005803f12b6)) (q (ReplayFast.packedGroup 2 0x1600181cb08de12dc36b8e3f111d000e02d800500060002002c03d002e00a401080530002005407280450a863d3428086b90a963b94768804080030054014802100020044072800f000a007c01f40058002003c00880e5039600041938005124d003e02283271235001606c818a8003000401480050036) (q (ReplayFast.packedGroup 1 0xd9418d88bb116600342804005802200540728543001e000c0e5800b009611bc004800512ca00344ec400f8026015400180e5002a016c2a183151236) (ReplayFast.packedGroup 0 0x2001c0148005001e000c018801501ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32407 : (runProg 6 (evenMask 217) (s32407,get4 s32407 0) p32407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h47 h63 h64 h76 h80 h84 h90 h93 h100 h104 h107 h109 h116 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s32407 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4799 u76 76) u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z5633,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1972 u104 104),(R (R Z6680 u47 47) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3319,(R (R Z7754 u28 28) u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4977 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R Z6010 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2258,Z6887,Z2258,Z2258⟩,Z3575⟩,⟨⟨(R u65 Z421 65),(R (R Z5314 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z6208,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2632,(R (R Z7170 u47 47) u116 116),Z2632,Z2632⟩,Z3827⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z5401 u26 26) u90 90),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R Z1734 u36 36),Z6428,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z7559 u104 104) u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R (R Z4283 u26 26) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4854 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z971 20),(R Z5755 u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u71 Z2022 71),(R Z6729 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3372,(R Z7837 u47 47),Z3372,Z3372⟩⟩,⟨⟨Z290,Z5039,Z290,Z290⟩,⟨(R u71 Z1174 71),Z6056,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2394 126),(R Z6912 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3647⟩,⟨⟨Z484,(R (R (R Z5334 u26 26) u90 90) u93 93),Z484,Z484⟩,⟨Z1553,Z6268,Z1553,Z1553⟩,⟨Z2667,(R (R Z7254 u28 28) u47 47),Z2667,Z2667⟩,Z3868⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5427 u93 93) u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1757,(R Z6496 u28 28),Z1757,Z1757⟩,⟨(R u121 Z2955 121),(R (R Z7594 u28 28) u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4886 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1044,(R Z5800 u107 107),Z1044,Z1044⟩,⟨(R u121 Z2119 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424⟩,⟨⟨(R u71 Z324 71),(R (R Z5206 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,Z6102,Z1228,Z1228⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6995 u28 28),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3716⟩,⟨⟨Z531,(R (R (R Z5364 u26 26) u90 90) u107 107),Z531,Z531⟩,⟨(R Z1604 u127 127),(R Z6328 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2812 126),(R Z7358 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z765,(R (R Z5513 u93 93) u109 109),Z765,Z765⟩,⟨(R u100 Z1859 100),(R (R Z6550 u28 28) u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z3021 57),(R Z7641 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4632 u109 109)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4944 u26 26) u90 90) u109 109),Z88,Z88⟩,⟨(R Z1099 u54 54),Z5964,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2187,(R Z6837 u116 116),Z2187,Z2187⟩,Z3501⟩,⟨⟨(R u7 Z341 7),Z5266,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1372,(R Z6150 u104 104),Z1372,Z1372⟩,⟨Z2560,(R Z7068 u80 80),Z2560,Z2560⟩,Z3775⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5383 u26 26) u90 90) u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u1 Z1672 1),(R Z6382 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2858,(R (R Z7484 u80 80) u116 116),Z2858,Z2858⟩,Z4236⟩,⟨⟨(R u65 Z843 65),(R (R Z5577 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u109 109),Z6598,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z3107,(R Z7728 u116 116),Z3107,Z3107⟩,(R (R Z4770 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4818 u76 76) u93 93) u109 109),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z921 20),Z5644,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1976 u104 104),(R Z6692 u47 47),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3326,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4988,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6022 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2285 100),(R Z6891 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3611⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6226 u116 116),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2652,(R Z7198 u80 80),Z2652,Z2652⟩,Z3833⟩,⟨⟨Z654,(R (R Z5406 u26 26) u90 90),Z654,Z654⟩,⟨(R u100 Z1741 100),(R Z6444 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7568 u28 28),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R Z4294 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4861 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z977 20),Z5769,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2045,(R Z6743 u104 104),Z2045,Z2045⟩,⟨Z3378,(R (R Z7844 u104 104) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z294,(R (R Z5193 u26 26) u90 90),Z294,Z294⟩,⟨(R u20 Z1187 20),Z6070,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6932 u80 80),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,Z3675⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z5338 u26 26) u90 90) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1558,(R Z6288 u116 116),Z1558,Z1558⟩,⟨(R u20 Z2673 20),(R Z7270 u116 116),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3882⟩,⟨⟨(R u7 Z713 7),Z5437,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1779,(R Z6516 u104 104),Z1779,Z1779⟩,⟨(R u121 Z2959 121),(R Z7603 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4394 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4901 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R (R Z5832 u109 109) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6793,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3430⟩,⟨⟨(R u71 Z328 71),Z5217,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1233 u84 84),(R Z6112 u80 80),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u57 Z2509 57),(R Z7019 u47 47),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3724⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z5369 u26 26) u90 90) u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u30 Z1609 30),(R (R Z6344 u80 80) u116 116),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2818 126),(R (R Z7409 u80 80) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4042 u76 76)⟩,⟨⟨Z776,(R Z5518 u93 93),Z776,Z776⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R Z6560 u28 28) u47 47),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7683 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z5976,Z1108,Z1108⟩,⟨(R Z2210 u47 47),(R (R Z6846 u28 28) u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3517⟩,⟨⟨(R u71 Z361 71),(R Z5278 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1376,(R Z6164 u116 116),Z1376,Z1376⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7080 u80 80) u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3782⟩,⟨⟨Z606,(R (R (R Z5387 u26 26) u90 90) u107 107),Z606,Z606⟩,⟨(R u65 Z1695 65),(R Z6392 u47 47),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7497,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5604 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z6622 u116 116),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7735 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩,(R (R (R (R Z4785 u26 26) u76 76) u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4828 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z954,(R Z5720 u107 107),Z954,Z954⟩,⟨(R u7 Z1987 7),(R (R Z6704 u47 47) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3337,(R Z7765 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z267,(R Z5008 u117 117),Z267,Z267⟩,⟨(R u71 Z1158 71),Z6032,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6895,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3632⟩,⟨⟨Z440,(R (R (R Z5323 u26 26) u90 90) u117 117),Z440,Z440⟩,⟨(R u30 Z1455 30),Z6240,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2658,(R Z7212 u47 47),Z2658,Z2658⟩,Z3858⟩,⟨⟨(R u30 Z664 30),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u100 Z1749 100),Z6460,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2946 57),(R Z7586 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4303 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4866 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z986 20),(R Z5779 u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z2055 u36 36),(R Z6749 u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3385,(R Z7851 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z298,(R (R Z5198 u26 26) u90 90),Z298,Z298⟩,⟨(R u20 Z1200 20),Z6080,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2454,Z6960,Z2454,Z2454⟩,Z3691⟩,⟨⟨Z497,(R (R (R Z5344 u26 26) u90 90) u109 109),Z497,Z497⟩,⟨(R u63 Z1571 63),(R Z6300 u80 80),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u20 Z2681 20),(R Z7287 u47 47),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3886⟩,⟨⟨(R u71 Z742 71),Z5459,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u36 36),(R Z6528 u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2963 121),(R Z7623 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4928 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R Z5863 u117 117),Z1076,Z1076⟩,⟨Z2164,(R Z6803 u47 47),Z2164,Z2164⟩,Z3446⟩,⟨⟨(R u71 Z332 71),(R Z5224 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1256 u26 26),Z6124,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u57 Z2521 57),(R Z7038 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3738⟩,⟨⟨Z550,(R (R (R Z5374 u26 26) u90 90) u109 109),Z550,Z550⟩,⟨Z1637,Z6360,Z1637,Z1637⟩,⟨Z2828,(R (R Z7421 u80 80) u116 116),Z2828,Z2828⟩,(R Z4068 u93 93)⟩,⟨⟨Z782,(R (R Z5538 u93 93) u117 117),Z782,Z782⟩,⟨Z1879,Z6572,Z1879,Z1879⟩,⟨(R u121 Z3048 121),(R (R Z7695 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4953,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,Z5986,Z1121,Z1121⟩,⟨Z2243,(R Z6874 u104 104),Z2243,Z2243⟩,Z3524⟩,⟨⟨Z387,(R Z5289 u109 109),Z387,Z387⟩,⟨Z1384,Z6178,Z1384,Z1384⟩,⟨(R Z2608 u116 116),(R (R Z7132 u28 28) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3789⟩,⟨⟨Z620,(R (R (R Z5392 u26 26) u90 90) u109 109),Z620,Z620⟩,⟨(R u65 Z1703 65),Z6404,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2884,(R Z7512 u28 28),Z2884,Z2884⟩,(R (R Z4263 u26 26) u90 90)⟩,⟨⟨Z859,Z5615,Z859,Z859⟩,⟨Z1931,(R Z6644 u47 47),Z1931,Z1931⟩,⟨(R u126 Z3205 126),(R (R Z7739 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4834 u76 76) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),Z5744,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2016 71),Z6713,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3352,(R (R Z7810 u104 104) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z271,(R Z5023 u107 107),Z271,Z271⟩,⟨(R u71 Z1167 71),(R Z6044 u80 80),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2388 126),(R Z6899 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3641⟩,⟨⟨Z458,(R (R (R Z5330 u26 26) u90 90) u93 93),Z458,Z458⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z6254 u28 28),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R Z2662 u116 116),(R Z7224 u47 47),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3862⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5423 u93 93) u109 109),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u100 Z1753 100),(R Z6484 u47 47),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2951 121),(R Z7590 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4874 u76 76) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R (R Z5793 u107 107) u109 109),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6760,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3413⟩,⟨⟨(R u71 Z319 71),(R (R Z5202 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,(R Z6092 u47 47),Z1217,Z1217⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6980 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3708⟩,⟨⟨Z509,(R (R (R Z5348 u26 26) u90 90) u117 117),Z509,Z509⟩,⟨Z1585,(R (R Z6312 u28 28) u80 80),Z1585,Z1585⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7293 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z749 71),(R Z5485 u109 109),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R Z6538 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7628 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4939 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1082,Z5954,Z1082,Z1082⟩,⟨Z2180,(R Z6815 u47 47),Z2180,Z2180⟩,Z3471⟩,⟨⟨(R u7 Z336 7),Z5242,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,Z6138,Z1358,Z1358⟩,⟨(R u121 Z2542 121),(R Z7050 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3759⟩,⟨⟨Z557,(R (R (R Z5378 u26 26) u90 90) u117 117),Z557,Z557⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6370,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2837,(R (R (R Z7451 u28 28) u80 80) u116 116),Z2837,Z2837⟩,(R (R Z4191 u26 26) u90 90)⟩,⟨⟨(R u1 Z819 1),(R (R Z5561 u93 93) u109 109),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1894,Z6588,Z1894,Z1894⟩,⟨(R (R Z3092 u58 58) u64 64),Z7719,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4968 u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1128 u94 94),Z5996,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2249,(R (R Z6881 u47 47) u116 116),Z2249,Z2249⟩,Z3550⟩,⟨⟨(R u1 Z401 1),Z5304,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1391,Z6192,Z1391,Z1391⟩,⟨Z2613,Z7146,Z2613,Z2613⟩,Z3808⟩,⟨⟨Z626,(R (R Z5397 u26 26) u90 90),Z626,Z626⟩,⟨Z1718,(R Z6412 u28 28),Z1718,Z1718⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7524 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z909,(R Z5623 u107 107),Z909,Z909⟩,⟨Z1959,(R Z6656 u104 104),Z1959,Z1959⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7746 u28 28) u116 116),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4800 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),Z5635,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1973 u104 104),(R (R Z6682 u104 104) u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3320,(R (R Z7757 u28 28) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4985,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z6012 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2261,Z6888,Z2261,Z2261⟩,Z3579⟩,⟨⟨(R u65 Z422 65),(R (R Z5316 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6212,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2635,(R Z7186 u116 116),Z2635,Z2635⟩,Z3828⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R (R Z5403 u26 26) u90 90),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R Z1735 u36 36),(R Z6432 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7561 u47 47),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4287 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4856 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z973 20),(R Z5758 u107 107),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u71 Z2023 71),Z6731,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3373,(R Z7838 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z291,(R Z5047 u117 117),Z291,Z291⟩,⟨(R u71 Z1175 71),(R Z6062 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2396 u109 109),(R Z6915 u116 116),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3651⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5335 u26 26) u90 90) u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1554,Z6272,Z1554,Z1554⟩,⟨Z2668,(R (R Z7255 u28 28) u116 116),Z2668,Z2668⟩,Z3875⟩,⟨⟨Z705,(R Z5428 u93 93),Z705,Z705⟩,⟨Z1758,Z6500,Z1758,Z1758⟩,⟨(R u121 Z2956 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4380 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4887 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,(R Z5817 u109 109),Z1046,Z1046⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z6789 u80 80),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,Z3425⟩,⟨⟨(R u71 Z325 71),(R Z5208 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z6104,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z6996 u28 28) u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,Z3718⟩,⟨⟨(R Z540 u76 76),(R (R Z5366 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z6332 u80 80) u104 104),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2813 126),(R Z7392 u47 47),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨Z770,(R Z5515 u93 93),Z770,Z770⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z6552 u28 28) u104 104),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u57 Z3022 57),(R (R Z7650 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4945 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z5968,Z1103,Z1103⟩,⟨Z2188,(R Z6839 u28 28),Z2188,Z2188⟩,Z3503⟩,⟨⟨(R u7 Z342 7),(R Z5268 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1373,(R Z6152 u104 104),Z1373,Z1373⟩,⟨Z2576,(R (R Z7072 u28 28) u80 80),Z2576,Z2576⟩,Z3776⟩,⟨⟨(R Z571 u28 28),(R (R (R Z5384 u26 26) u90 90) u107 107),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u65 Z1689 65),(R Z6384 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R (R Z7486 u47 47) u80 80) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4244⟩,⟨⟨(R u65 Z845 65),(R Z5578 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1920 u117 117),Z6600,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7729,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R (R Z4776 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4819 u76 76) u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z924 20),(R Z5647 u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1977,(R Z6694 u116 116),Z1977,Z1977⟩,⟨Z3328,(R (R Z7762 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4989,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6024 u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6892,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3613⟩,⟨⟨(R u65 Z430 65),(R (R Z5320 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u30 Z1448 30),(R Z6228 u116 116),(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2655,(R (R Z7199 u47 47) u80 80),Z2655,Z2655⟩,Z3835⟩,⟨⟨(R u30 Z655 30),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1743,Z6448,Z1743,Z1743⟩,⟨(R u57 Z2939 57),(R Z7576 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4295 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4862 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z980 20),Z5771,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z2052 u36 36),Z6744,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3380,(R Z7845 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z295,(R (R (R Z5194 u26 26) u90 90) u93 93),Z295,Z295⟩,⟨(R u20 Z1189 20),Z6072,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6942 u80 80),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3677⟩,⟨⟨(R Z491 u90 90),(R (R Z5341 u26 26) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u63 Z1560 63),Z6292,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u20 Z2675 20),(R Z7275 u47 47),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3883⟩,⟨⟨(R u7 Z716 7),Z5438,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,Z6518,Z1782,Z1782⟩,⟨(R u121 Z2960 121),(R Z7615 u47 47),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4921 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5854,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6795,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3439⟩,⟨⟨(R u71 Z329 71),(R Z5218 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1234 u84 84),Z6114,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u57 Z2512 57),(R Z7024 u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨(R Z545 u107 107),(R (R Z5370 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1614,(R Z6348 u80 80),Z1614,Z1614⟩,⟨Z2825,(R (R Z7413 u28 28) u80 80),Z2825,Z2825⟩,Z4056⟩,⟨⟨Z777,(R Z5519 u93 93),Z777,Z777⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R Z6562 u28 28) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u57 Z3033 57),(R (R Z7685 u47 47) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4949 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,Z5978,Z1114,Z1114⟩,⟨(R Z2212 u47 47),(R Z6861 u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3519⟩,⟨⟨(R u71 Z363 71),(R Z5280 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1377,Z6168,Z1377,Z1377⟩,⟨Z2596,(R Z7092 u47 47),Z2596,Z2596⟩,Z3784⟩,⟨⟨Z609,(R (R (R Z5388 u26 26) u90 90) u107 107),Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z6394 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2876 u127 127),(R Z7498 u47 47),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R (R Z4258 u26 26) u90 90) u93 93)⟩,⟨⟨(R u65 Z853 65),Z5605,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z6628,Z1924,Z1924⟩,⟨(R u126 Z3197 126),(R (R Z7736 u28 28) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4829 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,Z5738,Z958,Z958⟩,⟨(R u7 Z1990 7),(R Z6708 u47 47),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3339,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z268,(R Z5012 u107 107),Z268,Z268⟩,⟨(R u71 Z1161 71),Z6036,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6896 u104 104),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3633⟩,⟨⟨Z444,(R (R Z5324 u26 26) u90 90),Z444,Z444⟩,⟨Z1461,Z6244,Z1461,Z1461⟩,⟨Z2659,(R Z7213 u116 116),Z2659,Z2659⟩,Z3859⟩,⟨⟨(R u30 Z666 30),(R (R Z5415 u26 26) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u100 Z1750 100),Z6468,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7587,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4306 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4869 u76 76) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z989 20),Z5780,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2056 u36 36),Z6750,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z3386,(R (R Z7852 u47 47) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1206,(R Z6082 u104 104),Z1206,Z1206⟩,⟨Z2472,(R Z6961 u28 28),Z2472,Z2472⟩,Z3692⟩,⟨⟨Z499,(R (R Z5345 u26 26) u90 90),Z499,Z499⟩,⟨(R u63 Z1572 63),(R Z6304 u80 80),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u20 Z2684 20),(R Z7288 u116 116),(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R Z3918 u93 93)⟩,⟨⟨(R u71 Z745 71),(R Z5478 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1792 100),Z6532,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2964 121),(R (R Z7624 u47 47) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4929 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R Z5864 u117 117),Z1077,Z1077⟩,⟨Z2166,(R Z6804 u116 116),Z2166,Z2166⟩,Z3447⟩,⟨⟨(R u71 Z333 71),(R Z5230 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),Z6128,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2522 57),(R Z7043 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3739⟩,⟨⟨Z551,(R (R Z5375 u26 26) u90 90),Z551,Z551⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6362 u28 28),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u63 Z2830 63),(R (R Z7444 u28 28) u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4105 u117 117)⟩,⟨⟨Z783,(R (R Z5542 u93 93) u107 107),Z783,Z783⟩,⟨Z1885,Z6576,Z1885,Z1885⟩,⟨(R u121 Z3059 121),(R Z7696 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨Z141,Z4955,Z141,Z141⟩,⟨(R Z1124 u94 94),Z5988,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2245,(R (R Z6876 u104 104) u116 116),Z2245,Z2245⟩,Z3525⟩,⟨⟨(R u1 Z389 1),(R Z5290 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,Z6180,Z1388,Z1388⟩,⟨(R Z2610 u116 116),(R Z7133 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3803⟩,⟨⟨Z621,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z621,Z621⟩,⟨(R u65 Z1704 65),Z6406,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2885,(R Z7520 u116 116),Z2885,Z2885⟩,(R (R Z4269 u26 26) u90 90)⟩,⟨⟨Z864,(R Z5618 u107 107),Z864,Z864⟩,⟨Z1937,(R Z6646 u116 116),Z1937,Z1937⟩,⟨(R u126 Z3207 126),(R Z7742 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4835 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),Z5745,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2018 71),Z6718,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3353,(R Z7827 u47 47),Z3353,Z3353⟩⟩,⟨⟨Z287,(R Z5031 u109 109),Z287,Z287⟩,⟨(R u71 Z1169 71),Z6046,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2390 126),Z6900,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3642⟩,⟨⟨(R Z461 u26 26),(R (R (R (R Z5331 u26 26) u90 90) u93 93) u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z6256 u28 28),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2663 u116 116),(R Z7225 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3863⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5424 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u100 Z1754 100),(R Z6488 u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2952 121),(R Z7591 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4883 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1027,(R Z5796 u107 107),Z1027,Z1027⟩,⟨(R u57 Z2095 57),(R Z6761 u47 47),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3415⟩,⟨⟨(R u71 Z320 71),(R (R Z5203 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z6094 u116 116),Z1222,Z1222⟩,⟨Z2481,(R Z6990 u116 116),Z2481,Z2481⟩,Z3710⟩,⟨⟨Z514,(R (R Z5349 u26 26) u90 90),Z514,Z514⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6316 u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7303 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R (R (R Z3987 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z751 71),(R Z5499 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1846 100),(R Z6542 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z3018,(R (R Z7630 u47 47) u116 116),Z3018,Z3018⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4941 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u30 Z1084 30),Z5956,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2183,(R Z6816 u116 116),Z2183,Z2183⟩,Z3472⟩,⟨⟨(R u7 Z338 7),(R Z5243 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1363 u28 28),Z6140,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2547 121),(R Z7051 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3760⟩,⟨⟨Z559,(R (R Z5379 u26 26) u90 90),Z559,Z559⟩,⟨Z1659,Z6372,Z1659,Z1659⟩,⟨(R u63 Z2839 63),(R (R Z7466 u80 80) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1895,(R Z6592 u47 47),Z1895,Z1895⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7723 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4971 u93 93) u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1129,Z5998,Z1129,Z1129⟩,⟨Z2252,Z6884,Z2252,Z2252⟩,Z3551⟩,⟨⟨(R u1 Z402 1),(R Z5307 u117 117),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1392,(R Z6194 u28 28),Z1392,Z1392⟩,⟨Z2619,(R Z7147 u104 104),Z2619,Z2619⟩,Z3809⟩,⟨⟨(R Z646 u93 93),(R (R Z5398 u26 26) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1720,Z6416,Z1720,Z1720⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7528 u28 28) u47 47),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4276 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5628 u109 109) u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1960,(R Z6664 u47 47),Z1960,Z1960⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7751 u28 28) u47 47),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4813 u76 76) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5638,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1974 u104 104),(R (R Z6684 u104 104) u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3321,(R (R Z7759 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4986,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z6016,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2279 100),Z6889,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3609⟩,⟨⟨(R u65 Z424 65),(R (R Z5317 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6216 u104 104),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2638,(R Z7188 u80 80),Z2638,Z2638⟩,Z3829⟩,⟨⟨Z652,(R (R (R Z5404 u26 26) u90 90) u117 117),Z652,Z652⟩,⟨(R u100 Z1739 100),(R Z6440 u47 47),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7562 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4290 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4857 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z974 20),(R Z5759 u107 107),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2024 u104 104),(R Z6733 u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3375,(R (R Z7840 u47 47) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z292,Z5048,Z292,Z292⟩,⟨Z1177,(R Z6064 u28 28),Z1177,Z1177⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z6918,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,Z3661⟩,⟨⟨(R Z488 u76 76),(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1555,(R Z6276 u104 104),Z1555,Z1555⟩,⟨(R u20 Z2670 20),Z7266,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3880⟩,⟨⟨(R u7 Z707 7),(R Z5429 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,Z6508,Z1763,Z1763⟩,⟨(R u121 Z2957 121),(R Z7596 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4894 u76 76) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1047,(R (R Z5828 u109 109) u117 117),Z1047,Z1047⟩,⟨Z2136,(R (R Z6790 u47 47) u80 80),Z2136,Z2136⟩,Z3427⟩,⟨⟨(R u71 Z326 71),Z5211,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1230 u84 84),Z6108,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z6999 u28 28) u116 116),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3719⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5367 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1606,(R (R Z6340 u47 47) u80 80),Z1606,Z1606⟩,⟨(R u126 Z2815 126),(R Z7407 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4027 u76 76)⟩,⟨⟨Z771,(R Z5516 u93 93),Z771,Z771⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6554 u28 28),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7662 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4650⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4946 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,(R Z5972 u80 80),Z1105,Z1105⟩,⟨Z2198,(R Z6844 u28 28),Z2198,Z2198⟩,Z3505⟩,⟨⟨(R u7 Z343 7),Z5270,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1374,(R Z6160 u47 47),Z1374,Z1374⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7078 u80 80),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z599,(R (R (R Z5385 u26 26) u90 90) u107 107),Z599,Z599⟩,⟨(R u65 Z1692 65),Z6386,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7490,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4248⟩,⟨⟨(R u65 Z847 65),(R (R Z5581 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6604,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7730 u47 47) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R (R Z4780 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z926 20),(R Z5713 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1981 7),Z6700,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3333,(R (R Z7763 u28 28) u47 47),Z3333,Z3333⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5006,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z6028,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6893,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3618⟩,⟨⟨(R u65 Z431 65),(R (R Z5321 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1449 30),Z6232,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2656,(R (R Z7200 u80 80) u116 116),Z2656,Z2656⟩,Z3837⟩,⟨⟨Z657,(R (R Z5409 u26 26) u90 90),Z657,Z657⟩,⟨Z1744,Z6452,Z1744,Z1744⟩,⟨(R u57 Z2940 57),(R Z7578 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4863 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z982 20),Z5772,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2053 u36 36),(R Z6745 u47 47),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3382,(R (R (R Z7846 u47 47) u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z296,(R (R Z5195 u26 26) u90 90),Z296,Z296⟩,⟨(R u20 Z1193 20),Z6076,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6949 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3689⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5342 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u63 Z1566 63),(R Z6294 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2677,(R Z7278 u104 104),Z2677,Z2677⟩,Z3884⟩,⟨⟨(R u7 Z719 7),(R Z5439 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u36 36),(R Z6524 u47 47),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2961 121),Z7619,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4402 u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4922,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5855,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6796 u28 28),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3443⟩,⟨⟨(R u71 Z330 71),Z5219,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),Z6116,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2516 57),(R Z7031 u47 47),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3735⟩,⟨⟨Z547,(R (R Z5371 u26 26) u90 90),Z547,Z547⟩,⟨(R u30 Z1620 30),Z6352,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2826,(R Z7419 u80 80),Z2826,Z2826⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨Z779,(R Z5536 u93 93),Z779,Z779⟩,⟨Z1871,(R (R Z6564 u28 28) u116 116),Z1871,Z1871⟩,⟨(R u57 Z3034 57),(R Z7688 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4950 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,Z5980,Z1115,Z1115⟩,⟨(R Z2214 u47 47),(R Z6866 u47 47),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3521⟩,⟨⟨(R u71 Z366 71),(R (R Z5281 u107 107) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,Z6172,Z1378,Z1378⟩,⟨Z2605,(R Z7097 u28 28),Z2605,Z2605⟩,Z3786⟩,⟨⟨Z615,(R (R (R Z5390 u26 26) u90 90) u109 109),Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z6396 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7499 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R (R Z4259 u26 26) u90 90) u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5608 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z6632,Z1925,Z1925⟩,⟨(R u126 Z3198 126),(R Z7737 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4788 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4832 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,Z5740,Z961,Z961⟩,⟨(R u7 Z1993 7),(R Z6710 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3341,(R (R Z7767 u28 28) u47 47),Z3341,Z3341⟩⟩,⟨⟨Z269,(R Z5013 u109 109),Z269,Z269⟩,⟨(R u71 Z1163 71),Z6040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2321 u47 47) u61 61),Z6897,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3635⟩,⟨⟨Z447,(R (R (R Z5327 u26 26) u90 90) u93 93),Z447,Z447⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6248,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2660 u116 116),(R Z7217 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3860⟩,⟨⟨Z683,(R Z5418 u93 93),Z683,Z683⟩,⟨(R u100 Z1751 100),Z6472,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2949 121),(R Z7588 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4872 u76 76) u107 107) u117 117),Z35,Z35⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5783 u117 117),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2083,(R Z6754 u28 28),Z2083,Z2083⟩,Z3388⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,(R Z6084 u104 104),Z1210,Z1210⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z6968 u47 47),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3696⟩,⟨⟨Z500,(R (R Z5346 u26 26) u90 90),Z500,Z500⟩,⟨Z1574,(R Z6308 u80 80),Z1574,Z1574⟩,⟨Z2735,(R (R Z7290 u47 47) u116 116),Z2735,Z2735⟩,Z3967⟩,⟨⟨(R u71 Z746 71),(R Z5483 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1794 100),(R Z6534 u28 28),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7625 u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4524 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4937 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u30 Z1078 30),Z5866,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2171,Z6807,Z2171,Z2171⟩,Z3469⟩,⟨⟨Z334,(R (R Z5231 u93 93) u117 117),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z6130 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2535 121),(R Z7048 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3756⟩,⟨⟨Z553,(R (R Z5376 u26 26) u90 90),Z553,Z553⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z6364 u28 28),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2833 63),(R (R Z7449 u28 28) u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4108 u117 117)⟩,⟨⟨Z811,(R Z5544 u93 93),Z811,Z811⟩,⟨Z1888,Z6580,Z1888,Z1888⟩,⟨(R (R Z3069 u107 107) u127 127),Z7708,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4961,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R Z1126 u94 94),(R Z5990 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2246,(R Z6878 u47 47),Z2246,Z2246⟩,Z3534⟩,⟨⟨(R u1 Z392 1),Z5293,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,Z6184,Z1389,Z1389⟩,⟨Z2611,(R (R Z7134 u28 28) u47 47),Z2611,Z2611⟩,Z3805⟩,⟨⟨Z623,(R (R (R Z5394 u26 26) u90 90) u109 109),Z623,Z623⟩,⟨Z1706,Z6408,Z1706,Z1706⟩,⟨Z2888,(R Z7522 u28 28),Z2888,Z2888⟩,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R u20 Z877 20),(R Z5619 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6648 u116 116),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7743 u28 28) u104 104),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4836 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),Z5750,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2019 71),Z6720,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3355,(R (R Z7830 u47 47) u116 116),Z3355,Z3355⟩⟩,⟨⟨Z288,Z5036,Z288,Z288⟩,⟨(R u71 Z1171 71),Z6048,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2391 126),Z6909,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644⟩,⟨⟨Z462,(R (R (R (R Z5332 u26 26) u90 90) u93 93) u109 109),Z462,Z462⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6260,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2664 u116 116),(R Z7245 u47 47),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3864⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5425 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1755,Z6492,Z1755,Z1755⟩,⟨(R u121 Z2953 121),(R (R Z7592 u28 28) u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4342⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4884 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1032,(R (R Z5798 u107 107) u117 117),Z1032,Z1032⟩,⟨(R u57 Z2099 57),(R Z6762 u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3417⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,Z6098,Z1223,Z1223⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6992 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3713⟩,⟨⟨Z515,(R (R Z5350 u26 26) u90 90),Z515,Z515⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6318 u80 80),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7322 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z754 u80 80),Z5500,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u100 Z1848 100),(R Z6544 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7631 u47 47),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4942 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1087 30),Z5958,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2185,(R Z6829 u28 28),Z2185,Z2185⟩,Z3475⟩,⟨⟨(R u7 Z339 7),Z5263,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1364 u28 28),Z6144,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2548 121),Z7054,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3762⟩,⟨⟨Z561,(R (R Z5380 u26 26) u90 90),Z561,Z561⟩,⟨(R u1 Z1663 1),Z6376,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u63 Z2842 63),(R (R Z7471 u47 47) u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4197 u93 93)⟩,⟨⟨(R u1 Z828 1),(R (R Z5563 u93 93) u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1897,(R Z6594 u116 116),Z1897,Z1897⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7725 u104 104) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4973 u93 93),Z194,Z194⟩,⟨(R u7 Z1132 7),Z6004,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,Z6885,Z2254,Z2254⟩,Z3559⟩,⟨⟨(R u65 Z415 65),(R Z5308 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z6196 u28 28),Z1393,Z1393⟩,⟨Z2620,(R Z7158 u104 104),Z2620,Z2620⟩,Z3823⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5399 u26 26) u90 90) u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1729,Z6420,Z1729,Z1729⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7529 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5629 u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1969,(R Z6668 u116 116),Z1969,Z1969⟩,⟨Z3317,(R (R Z7752 u28 28) u116 116),Z3317,Z3317⟩,(R (R (R Z4796 u26 26) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4815 u76 76) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z917,(R Z5643 u117 117),Z917,Z917⟩,⟨Z1975,(R Z6688 u104 104),Z1975,Z1975⟩,⟨Z3322,(R (R (R Z7760 u28 28) u47 47) u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),(R Z6020 u47 47),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2282 100),Z6890,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3610⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6224 u47 47),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2651,(R (R Z7192 u28 28) u80 80),Z2651,Z2651⟩,Z3830⟩,⟨⟨Z653,(R (R Z5405 u26 26) u90 90),Z653,Z653⟩,⟨(R u100 Z1740 100),(R Z6442 u116 116),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R Z7564 u47 47) u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4291 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4859 u76 76) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z976 20),Z5768,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2044,(R Z6738 u28 28),Z2044,Z2044⟩,⟨Z3376,(R (R Z7843 u47 47) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z293,(R Z5051 u117 117),Z293,Z293⟩,⟨Z1182,Z6068,Z1182,Z1182⟩,⟨(R (R Z2449 u107 107) u109 109),Z6928,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,Z3663⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z5337 u26 26) u90 90) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u63 Z1557 63),(R Z6284 u47 47),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2671,(R Z7267 u104 104),Z2671,Z2671⟩,Z3881⟩,⟨⟨(R u7 Z710 7),(R Z5435 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,Z6512,Z1765,Z1765⟩,⟨(R u121 Z2958 121),Z7601,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4898 u76 76) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1049,(R Z5829 u109 109),Z1049,Z1049⟩,⟨Z2151,(R (R Z6791 u80 80) u116 116),Z2151,Z2151⟩,Z3428⟩,⟨⟨(R u71 Z327 71),Z5215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),(R Z6110 u80 80),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2507,Z7012,Z2507,Z2507⟩,Z3722⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5368 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u30 Z1608 30),(R (R Z6342 u80 80) u116 116),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 Z2816 126),(R (R Z7408 u47 47) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4038 u76 76)⟩,⟨⟨Z774,(R (R Z5517 u93 93) u117 117),Z774,Z774⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R Z6558 u28 28) u47 47),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7682 u47 47),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4654⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4947 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1106,Z5974,Z1106,Z1106⟩,⟨Z2204,(R (R Z6845 u28 28) u47 47),Z2204,Z2204⟩,Z3512⟩,⟨⟨(R u7 Z344 7),Z5272,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1375,(R Z6162 u116 116),Z1375,Z1375⟩,⟨(R (R Z2582 u54 54) u58 58),(R (R Z7079 u47 47) u80 80),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3780⟩,⟨⟨Z605,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z605,Z605⟩,⟨(R u65 Z1694 65),Z6388,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2874 u117 117),(R Z7491 u28 28),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R Z4253 u26 26) u90 90)⟩,⟨⟨(R u65 Z849 65),Z5603,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6620 u47 47),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R Z3120 u128 128),(R Z7734 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4823 u76 76) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,Z5714,Z943,Z943⟩,⟨(R u7 Z1984 7),(R (R Z6702 u47 47) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3335,(R (R Z7764 u28 28) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z247,Z5007,Z247,Z247⟩,⟨(R u7 Z1149 7),Z6030,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6894,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3620⟩,⟨⟨Z436,(R (R Z5322 u26 26) u90 90),Z436,Z436⟩,⟨(R u30 Z1450 30),(R Z6236 u80 80),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2657,Z7211,Z2657,Z2657⟩,Z3854⟩,⟨⟨Z663,(R (R (R Z5412 u26 26) u90 90) u117 117),Z663,Z663⟩,⟨Z1746,(R Z6456 u28 28),Z1746,Z1746⟩,⟨(R u57 Z2945 57),(R Z7585 u47 47),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4865 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z983 20),Z5777,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2054,(R Z6746 u116 116),Z2054,Z2054⟩,⟨Z3384,(R (R Z7849 u47 47) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z297,(R (R Z5197 u26 26) u90 90),Z297,Z297⟩,⟨(R u20 Z1195 20),Z6078,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),(R Z6957 u116 116),(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,Z3690⟩,⟨⟨Z493,(R (R (R Z5343 u26 26) u90 90) u107 107),Z493,Z493⟩,⟨(R u63 Z1569 63),(R Z6296 u80 80),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u20 Z2679 20),(R (R Z7285 u104 104) u116 116),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3885⟩,⟨⟨(R u7 Z722 7),Z5441,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),(R Z6526 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2962 121),(R Z7620 u47 47),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4404 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4924,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5860,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2163,Z6802,Z2163,Z2163⟩,Z3445⟩,⟨⟨(R u71 Z331 71),(R Z5222 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1250 57),Z6120,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2518 57),(R (R Z7034 u47 47) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3737⟩,⟨⟨Z548,(R (R (R Z5373 u26 26) u90 90) u107 107),Z548,Z548⟩,⟨(R (R Z1631 u28 28) u64 64),Z6356,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u63 Z2827 63),(R (R Z7420 u47 47) u80 80),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨Z780,(R Z5537 u93 93),Z780,Z780⟩,⟨Z1876,(R Z6568 u28 28),Z1876,Z1876⟩,⟨(R u121 Z3046 121),(R (R Z7692 u28 28) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4702⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4952 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1118,Z5984,Z1118,Z1118⟩,⟨Z2242,Z6870,Z2242,Z2242⟩,Z3522⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5287 u109 109),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1381,(R Z6176 u80 80),Z1381,Z1381⟩,⟨(R Z2607 u116 116),(R Z7105 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3787⟩,⟨⟨Z618,(R (R (R Z5391 u26 26) u90 90) u109 109),Z618,Z618⟩,⟨(R u65 Z1701 65),Z6400,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2878,(R Z7510 u116 116),Z2878,Z2878⟩,(R (R (R Z4260 u26 26) u90 90) u93 93)⟩,⟨⟨(R u65 Z856 65),Z5610,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z6636 u104 104),Z1928,Z1928⟩,⟨(R u126 Z3204 126),(R (R Z7738 u28 28) u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4833 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),Z5741,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6712 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3351,(R (R Z7768 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z270,(R (R Z5021 u107 107) u109 109),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z6042 u80 80),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2386 126),(R Z6898 u47 47),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3637⟩,⟨⟨Z453,(R (R (R Z5329 u26 26) u90 90) u93 93),Z453,Z453⟩,⟨(R u62 (R u30 Z1509 30) 62),Z6252,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2661 u116 116),Z7223,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3861⟩,⟨⟨Z687,(R Z5420 u93 93),Z687,Z687⟩,⟨(R u100 Z1752 100),(R Z6476 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2950 121),(R Z7589 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4873 u76 76) u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u20 Z995 20) u28 28),Z5786,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u57 Z2086 57),(R Z6759 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3390⟩,⟨⟨(R u71 Z318 71),(R (R Z5201 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,(R Z6090 u47 47),Z1212,Z1212⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6969 u116 116),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3707⟩,⟨⟨Z503,(R (R Z5347 u26 26) u90 90),Z503,Z503⟩,⟨Z1584,(R (R Z6310 u28 28) u80 80),Z1584,Z1584⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7292 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R (R Z3985 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z748 71),(R (R Z5484 u109 109) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1797 100),(R Z6536 u28 28),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7627 u47 47),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4938 u26 26) u90 90) u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1079,(R Z5869 u117 117),Z1079,Z1079⟩,⟨Z2177,(R Z6808 u28 28),Z2177,Z2177⟩,Z3470⟩,⟨⟨(R u7 Z335 7),(R Z5232 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,Z6136,Z1341,Z1341⟩,⟨(R u121 Z2541 121),Z7049,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3758⟩,⟨⟨Z555,(R (R Z5377 u26 26) u90 90),Z555,Z555⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6368,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u63 Z2836 63),(R (R (R Z7450 u28 28) u47 47) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4190 u26 26) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5546 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R Z6584 u104 104),Z1893,Z1893⟩,⟨Z3071,(R Z7715 u47 47),Z3071,Z3071⟩,(R (R Z4742 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4966 u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R Z1127 u94 94),(R Z5992 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2248,(R Z6879 u116 116),Z2248,Z2248⟩,Z3547⟩,⟨⟨(R u1 Z398 1),(R Z5303 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z6188,Z1390,Z1390⟩,⟨(R Z2612 u116 116),(R (R Z7135 u28 28) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3806⟩,⟨⟨Z625,(R (R (R Z5395 u26 26) u90 90) u109 109),Z625,Z625⟩,⟨Z1712,(R Z6410 u28 28),Z1712,Z1712⟩,⟨Z2897,(R Z7523 u28 28),Z2897,Z2897⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨Z897,(R (R Z5621 u107 107) u117 117),Z897,Z897⟩,⟨Z1957,Z6652,Z1957,Z1957⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z7745 u28 28) u47 47),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩,(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4853 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5754 u107 107),Z969,Z969⟩,⟨(R u71 Z2021 71),(R Z6728 u47 47),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3359,(R Z7831 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z289,Z5037,Z289,Z289⟩,⟨(R u71 Z1172 71),Z6052,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2393 126),Z6911,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645⟩,⟨⟨Z473,(R (R (R Z5333 u26 26) u90 90) u93 93),Z473,Z473⟩,⟨(R u62 (R u30 Z1520 30) 62),Z6264,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2665,(R Z7253 u28 28),Z2665,Z2665⟩,Z3866⟩,⟨⟨(R Z703 u94 94),(R Z5426 u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,(R Z6494 u28 28),Z1756,Z1756⟩,⟨(R u121 Z2954 121),(R Z7593 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4885 u76 76) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1038,(R Z5799 u107 107),Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R Z6779 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨(R u71 Z322 71),(R (R Z5205 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,Z6100,Z1224,Z1224⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6993 u28 28),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3715⟩,⟨⟨Z518,(R (R Z5363 u26 26) u90 90),Z518,Z518⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z6324 u80 80),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2809 126),(R Z7353 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4010 u76 76)⟩,⟨⟨Z759,(R Z5503 u117 117),Z759,Z759⟩,⟨(R u100 Z1853 100),(R Z6548 u28 28),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 Z3020 57),(R Z7632 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4630 u109 109)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4943 u26 26) u90 90) u107 107),Z87,Z87⟩,⟨Z1088,Z5960,Z1088,Z1088⟩,⟨Z2186,(R Z6836 u47 47),Z2186,Z2186⟩,Z3500⟩,⟨⟨(R u7 Z340 7),Z5265,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1369,Z6148,Z1369,Z1369⟩,⟨(R Z2556 u117 117),Z7064,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3763⟩,⟨⟨Z564,(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),Z564,Z564⟩,⟨(R u1 Z1666 1),Z6380,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2857,(R (R Z7483 u47 47) u80 80),Z2857,Z2857⟩,(R Z4200 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5572 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1898,(R Z6596 u116 116),Z1898,Z1898⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7727 u47 47),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4975 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z6008,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2255,(R Z6886 u80 80),Z2255,Z2255⟩,Z3572⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5313 u26 26) u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1427,Z6200,Z1427,Z1427⟩,⟨Z2623,(R Z7167 u47 47),Z2623,Z2623⟩,Z3826⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z5400 u26 26) u90 90),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨Z1732,Z6424,Z1732,Z1732⟩,⟨Z2908,(R (R Z7558 u47 47) u104 104),Z2908,Z2908⟩,(R (R (R Z4279 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z913 u84 84),Z5632,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1971 u104 104),Z6672,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3318,(R Z7753 u28 28),Z3318,Z3318⟩,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32407 ok32407)
