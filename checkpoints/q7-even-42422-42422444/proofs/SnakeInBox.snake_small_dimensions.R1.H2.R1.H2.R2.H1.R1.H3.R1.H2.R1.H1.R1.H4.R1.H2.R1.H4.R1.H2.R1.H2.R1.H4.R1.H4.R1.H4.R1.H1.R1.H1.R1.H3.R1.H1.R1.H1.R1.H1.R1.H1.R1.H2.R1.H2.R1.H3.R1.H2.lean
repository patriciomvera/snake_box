import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s14089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 891813890684928012) (lf 57349) (lf 57349)) (lf 11745452199) (lf 53332690018385) (lf 1117002668079775816)) (node (node (lf 42334217805837) (lf 1071957876451164182) (lf 42334217805837) (lf 42334217805837)) (lf 15235375299) (lf 62129856929871) (lf 136347495776300)) (node (node (lf 116558232961156) (lf 1071957878195994672) (lf 116558232961156) (lf 116558232961156)) (lf 44535388921869) (lf 140204310257855) (lf 9150566957436944203852)) (node (lf 2885984291) (lf 48933972254741) (lf 136348502523915) (lf 6493992579054663139336))) (node (node (node (lf 1204363) (lf 6272613642368306118676) (lf 1204363) (lf 1204363)) (lf 16174686353) (lf 15369789603) (lf 1117018060974129252)) (node (node (lf 1695883) (lf 828759098794573850) (lf 1695883) (lf 1695883)) (lf 125908377182341) (lf 62129856913489) (lf 1144034160575987764)) (node (node (lf 5972860937) (lf 936856481612562500) (lf 5972860937) (lf 5972860937)) (lf 5436465223) (lf 3195149) (lf 1117009263874359380)) (node (lf 1368103) (lf 6510288981) (lf 116557561364524) (lf 882780300735184904))) (node (node (node (lf 11074084997) (lf 891794095985967124) (lf 11074084997) (lf 11074084997)) (lf 531454995955236886) (lf 57731273252903) (lf 136347495333916)) (node (node (lf 5436088337) (lf 828753601907441700) (lf 5436088337) (lf 5436088337)) (lf 57730333745223) (lf 2023635) (lf 1008922871206674486)) (node (lf 18143888187405) (lf 16040714439) (lf 3227941) (lf 9372063014101892137072)) (node (lf 101166882275492) (lf 1794139) (lf 123154362794036) (lf 6493920523659648335884))) (node (node (node (lf 9740205138888510980100) (lf 6493992586751244533782) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12819243169) (lf 66527500755017) (lf 1117018059967332380)) (node (node (lf 12013707411) (lf 101166210547750) (lf 12013707411) (lf 12013707411)) (lf 114912455598217) (lf 16712130791) (lf 136347495776314)) (node (lf 10671579287) (lf 132506252353737) (lf 3227975) (lf 6051207670890045292552)) (node (lf 26941055082509) (lf 69825498701915) (lf 136348770959414) (lf 5903651734897633214476)))) (node (node (node (node (lf 548875) (lf 5682272796012252938260) (lf 548875) (lf 548875)) (lf 16040452263) (lf 53332622901280) (lf 116557561544788)) (node (node (lf 79174300680324) (lf 891795195497594902) (lf 79174300680324) (lf 79174300680324)) (lf 97926090784102505085681668) (lf 110621361578709332299202606) (lf 136347495350324)) (node (node (lf 86871553228934) (lf 999903583229689918) (lf 86871553228934) (lf 86871553228934)) (lf 43985633050636) (lf 140204243140798) (lf 9150611993433217990732)) (node (lf 11476983971) (lf 14295908548) (lf 9328574492) (lf 828755799051681800))) (node (node (node (lf 1597603) (lf 6493992585651732906004) (lf 1597603) (lf 1597603)) (lf 3959840803) (lf 57181383442500) (lf 136348502524010)) (node (node (lf 1433759) (lf 828752502127362080) (lf 1433759) (lf 1433759)) (lf 6912811079) (lf 62129789796432) (lf 1035953265466703924)) (node (node (lf 50031738724379) (lf 936857581124190278) (lf 50031738724379) (lf 50031738724379)) (lf 6375989323) (lf 3162383) (lf 9150612004428334268512)) (node (lf 15503515811) (lf 8120967257) (lf 136347495268359) (lf 891787499989942280))) (node (node (node (lf 13221601413) (lf 999880487445659668) (lf 13221601413) (lf 13221601413)) (lf 34088820293658) (lf 135805726941383) (lf 123151745237020)) (node (node (lf 11879456909) (lf 792723700276658212) (lf 11879456909) (lf 11879456909)) (lf 57729796874309) (lf 135255098540210) (lf 1117018059967332406)) (node (lf 1302559) (lf 62127843418185) (lf 3326247) (lf 6272523563778688778248)) (node (lf 101166882259080) (lf 51683154083866) (lf 9060171830) (lf 7305577262904345001996))) (node (node (node (lf 1138699) (lf 6494019608349008805910) (lf 1138699) (lf 1138699)) (lf 12416589985) (lf 66528037642313) (lf 1144050653250650140)) (node (node (lf 14161207443) (lf 828759099868315690) (lf 14161207443) (lf 14161207443)) (lf 1663051) (lf 8121139304) (lf 9150539933640156676168)) (node (lf 14966579351) (lf 8855378520966094717072) (lf 3178833) (lf 675614716802023432)) (node (lf 3288719403) (lf 123710025195727) (lf 116557561364538) (lf 720652912099065868)))) (node (node (node (node (lf 1106053) (lf 828744804740546580) (lf 1106053) (lf 1106053)) (lf 11216124826914795126800) (lf 15101313184) (lf 1008926172627337306)) (node (node (lf 81605370723245044590002182) (lf 82470352125974) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 117111747289283) (lf 140203907735759) (lf 1008916274136809524)) (node (node (lf 2214780949) (lf 108864000032838) (lf 2214780949) (lf 2214780949)) (lf 114362968260804) (lf 3227907) (lf 9150666036628746534988)) (node (lf 8338730055520019054755) (lf 14295793812) (lf 116557561364508) (lf 792708307113869320))) (node (node (node (lf 4630585349) (lf 828755799856988180) (lf 4630585349) (lf 4630585349)) (lf 3557179412) (lf 15369781444) (lf 1117024658043895920)) (node (node (lf 1187857) (lf 792721501253402656) (lf 1187857) (lf 1187857)) (lf 1035937878814244998) (lf 16175186128) (lf 1117019159478976564)) (node (node (lf 86871821664394) (lf 999913472794493008) (lf 86871821664394) (lf 86871821664394)) (lf 14027448523) (lf 3162395) (lf 9150621013826612281444)) (node (lf 11208532105) (lf 53332287332425) (lf 139647305891884) (lf 74773770731528))) (node (node (node (lf 73735) (lf 693636811892932630) (lf 73735) (lf 73735)) (lf 17114325167) (lf 1071983720075411622) (lf 109958276907036)) (node (node (lf 14026940553) (lf 828755801064947750) (lf 14026940553) (lf 14026940553)) (lf 57729259970569) (lf 8121147447) (lf 1117024657037197366)) (node (lf 6375612447) (lf 101553901283135817486237712) (lf 3178801) (lf 5682263782215928414216)) (node (lf 90068884478223274941366282) (lf 122610245001371) (lf 116557561364534) (lf 8191020978444014092300))) (node (node (node (lf 614411) (lf 8191120063133374562326) (lf 614411) (lf 614411)) (lf 5033730115) (lf 13282196226605860028488) (lf 1117002666804314156)) (node (node (lf 1220629) (lf 936849888971980842) (lf 1220629) (lf 1220629)) (lf 113813212455107) (lf 16712122552) (lf 8855464086054305038408)) (node (lf 6509830173) (lf 1728595) (lf 3228009) (lf 693629115311538184)) (node (lf 3154468903) (lf 140202833862815) (lf 126453166161978) (lf 828755799320117260)))) (node (node (node (node (lf 1597573) (lf 6272586620770541846548) (lf 1597573) (lf 1597573)) (lf 16174686383) (lf 6913040483) (lf 1144034161448697946)) (node (node (lf 1433745) (lf 6493974574551758274586) (lf 1433745) (lf 1433745)) (lf 125908377215173) (lf 1080995317645164718) (lf 1080980466318344244)) (node (node (lf 5972959255) (lf 114361558171728) (lf 5972959255) (lf 5972959255)) (lf 112713499443340) (lf 3211529) (lf 8855446078252865290324)) (node (lf 10773348927598900822020) (lf 5973270551) (lf 136348770959388) (lf 999900281473581064))) (node (node (node (lf 4630683653) (lf 882806691967041556) (lf 4630683653) (lf 4630683653)) (lf 34638307581975) (lf 15369535652) (lf 109955994976284)) (node (node (lf 5435957261) (lf 891800693055733792) (lf 5435957261) (lf 5435957261)) (lf 48933166964805) (lf 16174940336) (lf 123151745237046)) (node (node (lf 981871590588432522) (lf 1071978764487606360) (lf 981871590588432522) (lf 981871590588432522)) (lf 13893198023) (lf 3244321) (lf 9150666050922397696102)) (node (lf 12416589989) (lf 66526963769417) (lf 112159514787892) (lf 5903624713299868942348))) (node (node (node (lf 1237127) (lf 720658409657204758) (lf 1237127) (lf 1237127)) (lf 1564849) (lf 66527500755045) (lf 1080980466318344220)) (node (node (lf 1204243) (lf 882806693175001126) (lf 1204243) (lf 1204243)) (lf 57730333745161) (lf 974951) (lf 1008922871206674490)) (node (lf 10805829787) (lf 132506252353743) (lf 3326257) (lf 666607517547266056)) (node (lf 11476942986) (lf 120410617757850) (lf 126453166161974) (lf 6051207673089068548108))) (node (node (node (lf 1663115) (lf 936849887629803542) (lf 1663115) (lf 1663115)) (lf 14161584323) (lf 60480320782378) (lf 1117012562409111596)) (node (node (lf 46732801187861) (lf 8781505956480817807402) (lf 46732801187861) (lf 46732801187861)) (lf 981896882577490058) (lf 69826908110910) (lf 1117002666804592712)) (node (lf 15100813457) (lf 14698586323) (lf 3252619) (lf 720650713075810312)) (node (lf 7449468967) (lf 1144037465621479582) (lf 136348770959418) (lf 828759097855049740))))) (node (node (node (node (node (lf 548869) (lf 936849886958714892) (lf 548869) (lf 548869)) (lf 12819226795) (lf 53332689952801) (lf 1117004866834595916)) (node (node (lf 80999653353768227677749252) (lf 855766398478565398) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1613893) (lf 62129856929839) (lf 1117024657037197356)) (node (node (lf 116558232961156) (lf 936845485422542896) (lf 116558232961156) (lf 116558232961156)) (lf 42336231399437) (lf 140203773386943) (lf 9150593979034708475980)) (node (lf 2886000675) (lf 48384216547396) (lf 9328492572) (lf 738665111585325064))) (node (node (node (lf 1597579) (lf 828750302298767380) (lf 1597579) (lf 1597579)) (lf 3691421747) (lf 15504007331) (lf 1117018061242564708)) (node (node (lf 1302663) (lf 999900282681540634) (lf 1302663) (lf 1302663)) (lf 7822338331541218279556) (lf 62129856913457) (lf 1035951066443415604)) (node (node (lf 5972959241) (lf 107759119564868) (lf 5972959241) (lf 5972959241)) (lf 6376005711) (lf 3244301) (lf 9150666041026793046100)) (node (lf 10847144907794593103878) (lf 8120901717) (lf 119856096297004) (lf 7674737322161552801800))) (node (node (node (lf 13221568645) (lf 8191246162823429537812) (lf 13221568645) (lf 13221568645)) (lf 2039993) (lf 4353927054535982596166) (lf 109955995058204)) (node (node (lf 5436219409) (lf 828755800930730020) (lf 5436219409) (lf 5436219409)) (lf 48933166964745) (lf 2023603) (lf 1117009263874179126)) (node (lf 17594132414484) (lf 16040845519) (lf 3211559) (lf 5460866824533992112136)) (node (lf 96768164659336) (lf 52232909905947) (lf 136348502523956) (lf 828743704692031500))) (node (node (node (lf 13490004101) (lf 738672808166719510) (lf 13490004101) (lf 13490004101)) (lf 1515697) (lf 66528037642341) (lf 1117019159478976540)) (node (node (lf 14161191059) (lf 999900283486847014) (lf 14161191059) (lf 14161191059)) (lf 110514207752328) (lf 17114783975) (lf 1117024657037197370)) (node (lf 12819095707) (lf 132506252353681) (lf 3293511) (lf 6493929528659879837704)) (node (lf 26391299309604) (lf 8523620447) (lf 139647305891894) (lf 6272586616372495335436)))) (node (node (node (node (lf 286739) (lf 5903633724897170210836) (lf 286739) (lf 286739)) (lf 16040583343) (lf 53332220182560) (lf 1117009264881107028)) (node (node (lf 918813498284261508) (lf 891795196571336726) (lf 918813498284261508) (lf 918813498284261508)) (lf 97926681079912863791333380) (lf 140203907735783) (lf 123151745237044)) (node (node (lf 86871553228934) (lf 104465953521726) (lf 86871553228934) (lf 86871553228934)) (lf 114912724082885) (lf 140203706269886) (lf 8855473095452583051340)) (node (lf 12013854883) (lf 14295908500) (lf 9328607260) (lf 7305676339897124077576))) (node (node (node (lf 7158066364012550996100) (lf 828752501322055700) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 3959840787) (lf 57181383442468) (lf 136347495776267)) (node (node (lf 1695903) (lf 6272640670563140157472) (lf 1695903) (lf 1695903)) (lf 98531217785703672605851654) (lf 62129789599792) (lf 1080989262411497524)) (node (node (lf 85231410240267290920763402) (lf 999907975236354118) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 6375989319) (lf 3211535) (lf 9150666047623862812768)) (node (lf 1035923583015338118) (lf 794713) (lf 136348502523948) (lf 936823495189987336))) (node (node (node (lf 11074183301) (lf 81370840498196) (lf 11074183301) (lf 11074183301)) (lf 32438948806682) (lf 135805726941351) (lf 136347495383068)) (node (node (lf 14026940557) (lf 792723701350400036) (lf 14026940557) (lf 14026940557)) (lf 44535120437257) (lf 2023543) (lf 1117019159478976566)) (node (lf 2214846491) (lf 62128917192781) (lf 3162411) (lf 6493884492663606050824)) (node (lf 58827831877675) (lf 50033282596890) (lf 9328607286) (lf 7453151215494289850380))) (node (node (node (lf 106507) (lf 828755799991205910) (lf 106507) (lf 106507)) (lf 104465954111648) (lf 13282196226605860044900) (lf 136347495333932)) (node (node (lf 12013756563) (lf 792726998811541546) (lf 12013756563) (lf 12013756563)) (lf 58829979623499) (lf 8121139288) (lf 9150566955237920948296)) (node (lf 14966841503) (lf 8855446076609906966672) (lf 3211601) (lf 8191029983444245594120)) (node (lf 3288719399) (lf 140202833862875) (lf 119856096297018) (lf 738667310608580620)))) (node (node (node (node (lf 1138821) (lf 675621313871790100) (lf 1138821) (lf 1138821)) (lf 1369155862660497424) (lf 123709957996704) (lf 119856096428122)) (node (node (lf 1187979) (lf 1071939182068957206) (lf 1187979) (lf 1187979)) (lf 125908377182403) (lf 140203907735727) (lf 1117002666804314164)) (node (node (lf 1543675913) (lf 111063023157322) (lf 1543675913) (lf 1543675913)) (lf 936861435992506508) (lf 3252619) (lf 9372062994310682837068)) (node (lf 1351717) (lf 5973368855) (lf 125353654517788) (lf 855785093397463048))) (node (node (node (lf 1409392645) (lf 765693306419363860) (lf 1409392645) (lf 1409392645)) (lf 3557064724) (lf 15369781412) (lf 1117024658312331376)) (node (node (lf 1140957193) (lf 101165807894560) (lf 1140957193) (lf 1140957193)) (lf 1035941177416278150) (lf 16175186096) (lf 136347495776308)) (node (node (lf 981871590588432522) (lf 114356189331536) (lf 981871590588432522) (lf 981871590588432522)) (lf 14027448519) (lf 3195163) (lf 1117018059967381604)) (node (lf 12416589991) (lf 66526963769429) (lf 9060139060) (lf 1071931485487562760))) (node (node (node (lf 319495) (lf 6272613643467817746454) (lf 319495) (lf 319495)) (lf 17114325151) (lf 1108012517094375590) (lf 1117002666804314140)) (node (node (lf 11879587985) (lf 7453250308979743342630) (lf 11879587985) (lf 11879587985)) (lf 57730333810761) (lf 8523800679) (lf 1144050653250650166)) (node (lf 4228112411) (lf 101553901350691461298454544) (lf 3211569) (lf 5903624711100845686792)) (node (lf 95668988559498) (lf 122060489244874) (lf 119856096297014) (lf 666609717644263436))) (node (node (node (lf 1155211) (lf 828759098526138390) (lf 1155211) (lf 1155211)) (lf 5033746499) (lf 58830516477995) (lf 1117004865827602476)) (node (node (lf 3557007381) (lf 101166479114282) (lf 3557007381) (lf 3557007381)) (lf 8043708269824413548682) (lf 2039992) (lf 9150611991234194735176)) (node (lf 53328528777233) (lf 696403) (lf 3342697) (lf 6493974564656153624584)) (node (lf 4228243499) (lf 140202699612367) (lf 9329000506) (lf 765688908372852748)))) (node (node (node (node (lf 1204359) (lf 6493947549655459119124) (lf 1204359) (lf 1204359)) (lf 1450129) (lf 7181475939) (lf 1117015861950873696)) (node (node (lf 1695889) (lf 828752501724708890) (lf 1695889) (lf 1695889)) (lf 117111478853765) (lf 1144046262788145326) (lf 1117009263874179124)) (node (node (lf 5972877321) (lf 122058139484248) (lf 5972877321) (lf 5972877321)) (lf 114362968211596) (lf 3227913) (lf 9150593983432754987092)) (node (lf 15369281699) (lf 6375923735) (lf 9328558124) (lf 101164197412872))) (node (node (node (lf 4630814725) (lf 101165002588180) (lf 4630814725) (lf 4630814725)) (lf 65425170161687) (lf 1892455) (lf 136347495268380)) (node (node (lf 3288473609) (lf 909815091565248544) (lf 3288473609) (lf 3288473609)) (lf 48933703852103) (lf 811059) (lf 136347495383094)) (node (node (lf 18143888236565) (lf 130849266532440) (lf 18143888236565) (lf 18143888236565)) (lf 14966972619) (lf 3277089) (lf 9372063008604333998182)) (node (lf 11879620745) (lf 6510288969) (lf 116557292929076) (lf 6051198665889813790732))) (node (node (node (lf 1368199) (lf 720658410730946582) (lf 1368199) (lf 1368199)) (lf 1564833) (lf 57731273498697) (lf 1117009263874179100)) (node (node (lf 1812127763) (lf 891813892429758502) (lf 1812127763) (lf 1812127763)) (lf 114912455614661) (lf 7986798647) (lf 1117009263874179130)) (node (lf 10805829783) (lf 123709085556937) (lf 3350935) (lf 666607518621007880)) (node (lf 26941055131685) (lf 999919527894007962) (lf 9329000502) (lf 6272568601973985820684))) (node (node (node (lf 1155085) (lf 101165136805910) (lf 1155085) (lf 1155085)) (lf 13624729795) (lf 1957999) (lf 1117015860944044076)) (node (node (lf 10000416900) (lf 891806190613872682) (lf 10000416900) (lf 10000416900)) (lf 981897982089117834) (lf 69826907979838) (lf 9150666034429723279432)) (node (lf 123156108132496) (lf 14295916739) (lf 3187075) (lf 720650714149552136)) (node (lf 11879702699) (lf 1144037465621381278) (lf 139647305891898) (lf 792710506137124876))))) (node (node (node (node (node (lf 286727) (lf 1071957875780075532) (lf 286727) (lf 286727)) (lf 16040452267) (lf 53332287299617) (lf 1117004867103031372)) (node (node (lf 81000833945388945089052676) (lf 882787996242837526) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 55530505183301) (lf 69826572574823) (lf 1144050653250650156)) (node (node (lf 14228299908) (lf 96764003287088) (lf 14228299908) (lf 14228299908)) (lf 44535388872717) (lf 140204243271902) (lf 8486529206778466173004)) (node (lf 11208532131) (lf 48384216547348) (lf 9060122652) (lf 828753600028393480))) (node (node (node (lf 1335443) (lf 720657310145576980) (lf 1335443) (lf 1335443)) (lf 3959857203) (lf 1876069) (lf 1117019160485757030)) (node (node (lf 1433735) (lf 101165405372442) (lf 1433735) (lf 1433735)) (lf 8412634141899923931268) (lf 62129856716849) (lf 1117015860944044084)) (node (node (lf 48380659286036) (lf 909835982286176326) (lf 48380659286036) (lf 48380659286036)) (lf 7449747535) (lf 3260685) (lf 9150593986731289870426)) (node (lf 10847144912193109417990) (lf 729173) (lf 126453166161964) (lf 891787498916200456))) (node (node (node (lf 10000375941) (lf 891794097059708948) (lf 10000375941) (lf 10000375941)) (lf 34638576050203) (lf 131407143526599) (lf 136347495350300)) (node (node (lf 9731940489) (lf 765702102512386084) (lf 9731940489) (lf 9731940489)) (lf 57729259986953) (lf 1859795) (lf 1117012562409111606)) (node (lf 17594132414476) (lf 1712209) (lf 3227943) (lf 5903588682303826657288)) (node (lf 101166211170440) (lf 52232909840411) (lf 136347495333899) (lf 7010429357724455305228))) (node (node (node (lf 13490069641) (lf 828753600967917590) (lf 13490069641) (lf 13490069641)) (lf 1515681) (lf 62129454227529) (lf 136347495776284)) (node (node (lf 10403111059) (lf 101166210678822) (lf 10403111059) (lf 10403111059)) (lf 114362699792520) (lf 139654621749478) (lf 1144050653250650170)) (node (lf 14966579355) (lf 8855446076609906966728) (lf 3162443) (lf 828744803935240200)) (node (lf 24741830492172) (lf 6510338079) (lf 109960491499578) (lf 828747003226963980)))) (node (node (node (node (lf 548899) (lf 6051207677487115059220) (lf 548899) (lf 548899)) (lf 1450033) (lf 123710025113761) (lf 1117009265149542484)) (node (node (lf 112159649513604) (lf 936831191771381782) (lf 112159649513604) (lf 112159649513604)) (lf 97926681115943860034904068) (lf 132507192058063) (lf 136347495383092)) (node (node (lf 10134634630) (lf 1071961177267748926) (lf 10134634630) (lf 10134634630)) (lf 112713566560397) (lf 3187075) (lf 9150621000632472748108)) (node (lf 12013887651) (lf 117112082825364) (lf 109960223064092) (lf 765686709349597192))) (node (node (node (lf 1089541) (lf 828753600833699860) (lf 1089541) (lf 1089541)) (lf 12013813906) (lf 55531914428452) (lf 136348770959466)) (node (node (lf 1695919) (lf 828753601639006240) (lf 1695919) (lf 1695919)) (lf 927851487757353094) (lf 62129386946608) (lf 1117018059967332404)) (node (node (lf 85232590831888008332066826) (lf 108858631192646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7449731143) (lf 3244303) (lf 9372063005305799114848)) (node (lf 11879637157) (lf 729161) (lf 136347495268363) (lf 936823496263729160))) (node (node (node (lf 13221666949) (lf 6272586621870053474326) (lf 13221666949) (lf 13221666949)) (lf 1564735) (lf 1108016365720846534) (lf 918844280247222300)) (node (node (lf 10805715081) (lf 855785095276511268) (lf 10805715081) (lf 10805715081)) (lf 57730333745221) (lf 8121147495) (lf 136347495776310)) (node (lf 2214846487) (lf 62128917192777) (lf 3195179) (lf 630578720528236552)) (node (lf 58827831861283) (lf 122610245066955) (lf 109960223064118) (lf 7674512144379207122956))) (node (node (node (lf 221195) (lf 7453250300183650320406) (lf 221195) (lf 221195)) (lf 1597507) (lf 13282160193960349040712) (lf 136347495350316)) (node (node (lf 14161240211) (lf 792726999885283370) (lf 14161240211) (lf 14161240211)) (lf 58829979607107) (lf 2040054) (lf 9150593976835685220424)) (node (lf 1318945) (lf 8855446076609906933904) (lf 3244369) (lf 675614717875765256)) (node (lf 4228259887) (lf 123710025195679) (lf 123154631229498) (lf 738667311682322444)))) (node (node (node (node (lf 1204357) (lf 8191029990041315360788) (lf 1204357) (lf 1204357)) (lf 1450159) (lf 15101198496) (lf 1117012563415990362)) (node (node (lf 1187975) (lf 6051252716781923729434) (lf 1187975) (lf 1187975)) (lf 117111747322053) (lf 1144046262788341966) (lf 1117004865827602484)) (node (node (lf 5972877333) (lf 999910180299456586) (lf 5972877333) (lf 5972877333)) (lf 936861435992506508) (lf 3318163) (lf 9150566961834990714964)) (node (lf 55528894341157) (lf 6376071239) (lf 9329000476) (lf 891813890416492552))) (node (node (node (lf 2483134469) (lf 828759098391920660) (lf 2483134469) (lf 2483134469)) (lf 34638307680279) (lf 125909249589412) (lf 1144050653854679160)) (node (node (lf 2214731789) (lf 101165808025632) (lf 2214731789) (lf 2214731789)) (lf 1035941177349128326) (lf 132507124760752) (lf 1117024657037197364)) (node (node (lf 119857371897994) (lf 1071971067906162768) (lf 119857371897994) (lf 119857371897994)) (lf 14966989007) (lf 3178785) (lf 9150666049822886068324)) (node (lf 11879637129) (lf 66526426865737) (lf 9328607284) (lf 5534689831825006821388))) (node (node (node (lf 581639) (lf 6493974572352735019030) (lf 581639) (lf 581639)) (lf 139650795946142) (lf 1108016365720617126) (lf 1117004865827602460)) (node (node (lf 14027071633) (lf 828759099599880230) (lf 14027071633) (lf 14027071633)) (lf 48933703852041) (lf 1040503) (lf 1117002666804314170)) (node (lf 6375596059) (lf 101553901350691461164236816) (lf 3244337) (lf 828743704423596040)) (node (lf 95668988559498) (lf 122060489244826) (lf 123154362794038) (lf 8781316788803793485836))) (node (node (node (lf 1269899) (lf 7305703369191469744150) (lf 1269899) (lf 1269899)) (lf 13356277955) (lf 60480320979018) (lf 1008922871206674476)) (node (node (lf 5704491029) (lf 1071957877793341482) (lf 5704491029) (lf 5704491029)) (lf 927853687049044106) (lf 2089087) (lf 8855473093253559795784)) (node (lf 10625756950164884652048) (lf 6107603027) (lf 3162479) (lf 828750301493461000)) (node (lf 7449468971) (lf 1144037465621479630) (lf 131950724382778) (lf 8191120057635816423436)))) (node (node (node (node (lf 1335431) (lf 693635712381304852) (lf 1335431) (lf 1335431)) (lf 1974449) (lf 7181492323) (lf 1117015862219309152)) (node (node (lf 1302667) (lf 828753601236353050) (lf 1302667) (lf 1302667)) (lf 125908377247941) (lf 1144045712428351662) (lf 1008926169741606964)) (node (node (lf 2214764553) (lf 12348883032) (lf 2214764553) (lf 2214764553)) (lf 1695823) (lf 3260681) (lf 9371954912317672259668)) (node (lf 15369281669) (lf 531476438982475846) (lf 9328574508) (lf 7674728314962298044424))) (node (node (node (lf 9463472261) (lf 101165002719252) (lf 9463472261) (lf 9463472261)) (lf 531458844581576742) (lf 61029942616135) (lf 123151745187868)) (node (node (lf 5435957257) (lf 87967910264864) (lf 5435957257) (lf 5435957257)) (lf 57729796874311) (lf 64877763379250) (lf 1117002666804314166)) (node (lf 18143888236557) (lf 16040714443) (lf 3293473) (lf 1117024657037197418)) (node (lf 12416491657) (lf 8120967257) (lf 116557561364532) (lf 6124985642184786214924))) (node (node (node (lf 1630343) (lf 8781370837496880168982) (lf 1630343) (lf 1630343)) (lf 12819308721) (lf 66528037642343) (lf 1117012562409111580)) (node (node (lf 10134659219) (lf 909828290939273254) (lf 10134659219) (lf 10134659219)) (lf 110514274869385) (lf 974903) (lf 1117015860944044090)) (node (lf 12819112095) (lf 132505178579145) (lf 3227973) (lf 5682272789415183171592)) (node (lf 26941055131661) (lf 1826911) (lf 131950724382774) (lf 6493929530858903093260))) (node (node (node (lf 24740957921293) (lf 999900282413105174) (lf 24740957921293) (lf 24740957921293)) (lf 14161600707) (lf 62129856929895) (lf 1117018059967332396)) (node (node (lf 116558232961156) (lf 855785096081817648) (lf 116558232961156) (lf 116558232961156)) (lf 1679437) (lf 140204310388959) (lf 8265096220299510841420)) (node (lf 1335331) (lf 14295916691) (lf 3219847) (lf 8781370829800298774536)) (node (lf 12819243183) (lf 1144036915530023070) (lf 1008916276754251848) (lf 792710507210866700))))) (node (node (node (node (node (lf 286731) (lf 8191264172823892541452) (lf 286731) (lf 286731)) (lf 12819226791) (lf 53332622901328) (lf 1008922873824018516)) (node (node (lf 81000834017446539126980612) (lf 7453376400973216923670) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 55531042086981) (lf 69826438324327) (lf 123151745204276)) (node (node (lf 450583) (lf 1071953475720118320) (lf 450583) (lf 450583)) (lf 43985633099844) (lf 140204243271870) (lf 8855464088253328293964)) (node (lf 11476967587) (lf 117112149942421) (lf 9328558108) (lf 6494019600652427411464))) (node (node (node (lf 1597587) (lf 6272631656766815633428) (lf 1597587) (lf 1597587)) (lf 3959873587) (lf 57731139018789) (lf 1117019160754192486)) (node (node (lf 1695879) (lf 1071957876719599642) (lf 1695879) (lf 1695879)) (lf 1630279) (lf 62129454063665) (lf 1144037459110920244)) (node (node (lf 48380659269640) (lf 936857580050448454) (lf 48380659269640) (lf 48380659269640)) (lf 5302214727) (lf 3326221) (lf 9372063002007264231514)) (node (lf 11745419427) (lf 6510288969) (lf 9329000492) (lf 8191246156226359771144))) (node (node (node (lf 11074117765) (lf 7674755343157132083220) (lf 11074117765) (lf 11074117765)) (lf 34088820293674) (lf 131407143526567) (lf 109955995090972)) (node (node (lf 10805715085) (lf 765702103586127908) (lf 10805715085) (lf 10805715085)) (lf 48933703852101) (lf 1859763) (lf 1117015860944044086)) (node (lf 15944663597068) (lf 53331750395977) (lf 3309863) (lf 6051162634893771505672)) (node (lf 101166882275464) (lf 51683154083914) (lf 139647037456436) (lf 7231790286609372577804))) (node (node (node (lf 900799099506311300) (lf 747680007421476886) (lf 900799099506311300) (lf 900799099506311300)) (lf 1450145) (lf 66527500738633) (lf 1117024657037197340)) (node (node (lf 12013723795) (lf 1071957877524906022) (lf 12013723795) (lf 12013723795)) (lf 114362699776136) (lf 66528373178456) (lf 9150503904843137646664)) (node (lf 12819095703) (lf 8265082710607389065360) (lf 3195211) (lf 7305586267904576503816)) (node (lf 1433647) (lf 8523604059) (lf 112159514787898) (lf 6272613637970259607564)))) (node (node (node (node (lf 77978150488493595035746308) (lf 6272568606372032331796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1369121227842879504) (lf 15101313232) (lf 1144030862913814612)) (node (node (lf 385055) (lf 999881586957287446) (lf 385055) (lf 385055)) (lf 117111478853827) (lf 132507192058031) (lf 954873077803057204)) (node (node (lf 10604437638) (lf 108863999901766) (lf 10604437638) (lf 10604437638)) (lf 114912724033677) (lf 3195139) (lf 1117004865827848268)) (node (lf 15235113123) (lf 117112082825364) (lf 116557292929052) (lf 765686710423339016))) (node (node (node (lf 872488965) (lf 6494019607249497178132) (lf 872488965) (lf 872488965)) (lf 3557179428) (lf 125909316706469) (lf 139647305891946)) (node (node (lf 7600842271574581133446) (lf 828759099197227040) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 8486430125394151096454) (lf 132507191877809) (lf 1080990361923141684)) (node (node (lf 120407194820755) (lf 1071965570348154950) (lf 120407194820755) (lf 120407194820755)) (lf 7449862223) (lf 3293455) (lf 8855473108646722584676)) (node (lf 12416508069) (lf 991321) (lf 136348770959404) (lf 999873890375893000))) (node (node (node (lf 13221798021) (lf 828747003898052630) (lf 13221798021) (lf 13221798021)) (lf 69823216705591) (lf 1108016365720846502) (lf 981894675969933340)) (node (node (lf 11879456905) (lf 1071957877390688292) (lf 11879456905) (lf 11879456905)) (lf 48933166948361) (lf 991351) (lf 139646433312822)) (node (lf 4228128799) (lf 101553310987325458780586000) (lf 3244331) (lf 5534689829625983565832)) (node (lf 90067113590792198824411146) (lf 122610245066907) (lf 112159514787894) (lf 666609716570521612))) (node (node (node (lf 352267) (lf 765694405930991638) (lf 352267) (lf 352267)) (lf 4765294659) (lf 13282196226605860044872) (lf 136347495383084)) (node (node (lf 7748434236364146507923) (lf 855785095679164458) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 99739700883462732043010058) (lf 16712122552) (lf 8486529204579442917448)) (node (lf 53328528793629) (lf 8855446076609772716176) (lf 3342673) (lf 8781325793804024987656)) (node (lf 7449485359) (lf 140202833862863) (lf 125353654517818) (lf 828753600296828940)))) (node (node (node (node (lf 1335429) (lf 6051225691885624573972) (lf 1335429) (lf 1335429)) (lf 16174686383) (lf 1859683) (lf 1117012563684425818)) (node (node (lf 1302673) (lf 6272613645666841002010) (lf 1302673) (lf 1302673)) (lf 125907840344261) (lf 1144046262788341934) (lf 1008922871206674484)) (node (node (lf 2214780937) (lf 1071967774337515594) (lf 2214780937) (lf 2214780937)) (lf 114362968260748) (lf 3178761) (lf 1008922871877861460)) (node (lf 10773348923200854310916) (lf 6376071191) (lf 136348502523932) (lf 101164197281800))) (node (node (node (lf 4630618117) (lf 792714904183635988) (lf 4630618117) (lf 4630618117)) (lf 30239992635415) (lf 125909249589412) (lf 1144050654123114616)) (node (node (lf 3288473613) (lf 855771896036704288) (lf 3288473613) (lf 3288473613)) (lf 1646665) (lf 132507124760752) (lf 1144050653250650164)) (node (node (lf 119857170497674) (lf 122052770775128) (lf 119857170497674) (lf 119857170497674)) (lf 16040730831) (lf 3211553) (lf 1117019159479009382)) (node (lf 12416508041) (lf 8120901717) (lf 109960223064116) (lf 5682263784414951669772))) (node (node (node (lf 1122439) (lf 828750302432985110) (lf 1122439) (lf 1122439)) (lf 1564857) (lf 62129454243941) (lf 1008922871206674460)) (node (node (lf 14027202705) (lf 855785095410728998) (lf 14027202705) (lf 14027202705)) (lf 57729796874249) (lf 8523800631) (lf 1117004865827602490)) (node (lf 6375596055) (lf 132505178595529) (lf 3309873) (lf 7305577260705321746440)) (node (lf 11678343306) (lf 122060489179290) (lf 123154631229494) (lf 5682272791614206427148))) (node (node (node (lf 1400971) (lf 792716003695263766) (lf 1400971) (lf 1400971)) (lf 13624713411) (lf 60480320978986) (lf 1117009263874179116)) (node (node (lf 5704687637) (lf 7453340383171314171946) (lf 5704687637) (lf 5704687637)) (lf 981897982156300426) (lf 69826908110942) (lf 9150620998433449492552)) (node (lf 15100813471) (lf 745555) (lf 3285391) (lf 7305631303900850290696)) (node (lf 4228243495) (lf 1008928926708908190) (lf 136347495383051) (lf 765688909446594572)))) (node (node (node (node (lf 1597575) (lf 8191048004439824875540) (lf 1597575) (lf 1597575)) (lf 16174686353) (lf 15504023779) (lf 1144037459983581280)) (node (node (lf 1433739) (lf 828755800259641370) (lf 1433739) (lf 1433739)) (lf 117111747289221) (lf 1974385) (lf 1117012562409111604)) (node (node (lf 5972959253) (lf 936856480538820676) (lf 5972959253) (lf 5972959253)) (lf 5436465227) (lf 3326217) (lf 9150611997831264501844)) (node (lf 125355399856260) (lf 531476438982475798) (lf 9328607276) (lf 882780299661443080))) (node (node (node (lf 10000343173) (lf 1071957876316946452) (lf 10000343173) (lf 10000343173)) (lf 531458844581576726) (lf 61029942616103) (lf 131948911951900)) (node (node (lf 3288604689) (lf 1071944679627096096) (lf 3288604689) (lf 3288604689)) (lf 44535120453641) (lf 2023651) (lf 1117004865827602486)) (node (lf 15944730714125) (lf 14966972615) (lf 3195173) (lf 1144050653250650218)) (node (lf 12416589961) (lf 8120901705) (lf 119856096297012) (lf 6272559594774731063308))) (node (node (node (lf 1122313) (lf 6272631657866327261206) (lf 1122313) (lf 1122313)) (lf 12819308705) (lf 62129454243913) (lf 1117015860944044060)) (node (node (lf 10403094675) (lf 936849888703545382) (lf 10403094675) (lf 10403094675)) (lf 114912455614601) (lf 17114800375) (lf 1117018059967332410)) (node (lf 14966595743) (lf 132506252353741) (lf 3342661) (lf 5903633718300100444168)) (node (lf 24741897609229) (lf 6510338139) (lf 136348502523958) (lf 675616915825278988))) (node (node (node (lf 24740957888517) (lf 101165136936982) (lf 24740957888517) (lf 24740957888517)) (lf 14161633475) (lf 69826572574827) (lf 1117019159478976556)) (node (node (lf 14228299922) (lf 936849889374634032) (lf 14228299922) (lf 14228299922)) (lf 44535388921925) (lf 140204310388927) (lf 9150539935839179931724)) (node (lf 2617548835) (lf 1744981) (lf 9328574471) (lf 6272631650169745866760)) (node (lf 16040468655) (lf 1843297) (lf 1117002667811340360) (lf 855785093665898508))))))
set_option maxRecDepth 524288 in
private def p14089 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1dc40c87e7027a04fc41047e7903201cc03b87bf02761f9a503ca070b29283e1758474941701e403a8a0a8b7b283c07a80f30b79283e2c380f70b2123de1b983a507090e7e26e8107074a0e7a469c1cb05d623dc436823911a528360e5862c94170de41ec48978396092a40cc07300ee01d43f1889702822062504c619049e174a503c1290c252816268823e940708941244a0180420274085418f8396091a0c6c18d031e13224ffc3fb012e0daa3a2c0b7017e1d124fec15d015d27ee06989f982be02ba4fbc04100cd1bd623384630de91bc622e846108b21bc24fac41b085927ce3e7811b0f6927c61e282ee910b0b5416588848a9b012c08041cf83d2083c2a681ce865b0cb421e82aa93df129410940e582c2039408548f9839611fc47c49ed883210aa4f5c24309e5041606f813081ff041400a80fe93d30a5c21849e7898a10c24f2c37912d5278e1bc838893c3032c04549df844608ba4eec3790715276e1bc838e93b3087425949d785320e42151c361082909e626284330862013c13c82a293ab0a7421b49d386f20f4a4e8c493015d273e1d184ea939b089412549cb840a27260c381d4938f0ea44e2c4cb09d5270e19a8363015d0f2e1ba83ca800f014c2b189850a8e143400381a2932b0bdc17d8277063524560af80d51329244e48983971229250601e808a879f0f3c4a049c18136026424d49bf81be26f60ac813081db04c409a80ed07a526ee056836893730cd41fd4445804e038407182b5088a112426449b7892214124dac3230a51266602c8998936710642164997815a0d9a0fec1fd02d6265a4aac16b12a926c6202834e92ab082c4aa433f867e0aca4d7c33f055926b619989a693570c1404249a986660ab24d3c2750559269601482a49347146c030498d86c212e24bdc35d09711ea62b4834e8afb031c044430f81960c3c045454b80de076c0c0854a82ab05542944579816e00d40f085788af703541b3452d81ba14b22a5c1e90a9515e6035897a8a5f014c297400383d6000a2bbc1ed042515d6035898c8ae70b543d4406180a20182095c06d0255021e035808683a301bc0e8412d80da04b2155c05505550bbe03882ee810b01ac042400f8af2003a2b8c5790ae115062bc85408a5315ec294456f8af615d22b2c57b0ac9156e2ad85728abf156c2b7453f8ab6157a29dc5770a75143e2be850e8a2315f429f400f8a22003a287c50f001d080603b820083a701dc0e942f380f20bca046c07301190bd603c82f485f301e417c41ab80b606aa0eac07703a9076603b81d8855f0174157406780ae019a045c07301150226039808882170164085494180ea2502099c075026504c603a8130826f01d409b42b180ba0ac2159c05d0565268627084ec92b309ec4ac454b8a9607424cfc4db097926760ad897580b225d24bcc0dd021b0164086410980b20422087c05902b6043a2a6c9790a9921262068848856b017415a45318af614c2041c06b016e078401a80829337089425e410982b604224ccc15b015d251603b89449293010c4a441a380a6068a048c053047202424cbc0d7132b0cd40574215842a02ba4c9c4a506a1069623984bc8123069404845678afa159a17bc07905ed2646069817a85f701e417d498f866a0ff24c6c02f010d000e05d832b0882000a11dc4031299000e1628051000508d611d8235097914a629480908a5f14bc0d1452d809603ea0d2c52d0349262e06e898980b205a4085455d8af215722b0c0dd0ac114ae2958090929b02441a9894d0a51261e1bb83df0791073e03781ce930715bc2ad852692c30894118454b8a96258410744fb89aa0f8c27d496f818e25ba33cc3e70cf1256e19b80ae8a270314289456180b2059c0844557844a08ba28dc5790a35151601f895a8a4315f4290452d8aae151228bc0531305144e039803d01111436296809080070244294852d0a1a144c28b8561000601824c2c5790ac1260e0c181a29303059c4bfc059021d25f60578021021525ee041820f0a4225e62be85528aaf15e429645158a2a155a001c003055525be039896e92ef081c12a45338afa14ca09ac075026925d606e810883af01dc0eb495780f2255a2a3c5150a8d25ce20d84748a5f151c04885150a5d075e10181d6827301d4072813892e3083c04885510af614a24b7c045011125b6245850692d70a541c44969869a101a4b3c4df09df090c27741438252050a4b2c4d905520e7226bc4d709f508661108219015d1c3626e83ab020e0e7a0e9c20303a5080610081d486df0a74188436586ca026c1b7470b86e60e0a384c015004e0a8a383c079067209ec17d47058e0a1c1c22b84630e191c1e38884590e151c16384870708ba1c124b1c9630f560af43d249638f521eb416087a292c315ec2a8495f812e026c1fb495d813602ac0bd47a985a60aec3d442ad80ba0ab24adc057019a019a4acc05d06720ab24abc33b05f525561a180ae90930cd44a94843909220541cc884292a7057c1fb495181ba03f24a7c4df09e125362bd856887f30ccc02e82db04ea0aba1fac3f901560fd24a5c05706660b7c157494980ae03441708066928f13441dec3bd09d50f1e17583c6928b08140eb447985d611e24a1c4cf075e13aa4a0c0ed02651c661d483a30e3124fe1bd837d005524f61ef8377078d0d261a4834d0e05) (q (ReplayFast.packedGroup 6 0x170c0ca862085db088c176436b80b2015c1b543bf822e22e21dec05d00ae0b921cfc3ab075a17f21bac24306e90e7602e805900ae1ebc3b583990f4d0e4e269848509ed0dd605380a300b20dd41ce811b072621f21cec0a70146246c1c9c4f109be0fea1bac0a70146015c27884df07f61e621b8c79702321d921b5c35d06d61d5402c805706db04443b2436b80b20d7402b877486bb0d7408b811d10210d76411811310ad0c56051809502f50abe02e805b09161152125c41f08a509260f5852e83f305fc0fc81a2847f0d3c4d1856c807b00f406280668047006400f8023005224fc1c641f586820aba0e8c27705e5003e01a81f50302077c007854f03a108f6150804b086d08e60948896846f08dc2c280f70b1d08de07a80f30b7508d602c897c835b122c2718504834b0de420683d5137e277207ec41f0861028622d84190851027e040830880fb11f420e847480e701240464069813e01a403e85f901fa17d42cd85cb09a2167c05084e909d611a422e84630bca17c42f781ad00f201dc2f9841f049a134403983a90bda162c11f823d034a1fc404085e706b60a5c18941ad844616d20d2c4e300f2068411b844f0a060e4c0d289128143027c034807d0bf203f42fa85cb09a202842f8845d09d1028626884e30a1217cc05083bd0bd902861ee807907d617ac1bb83c70bce13a4275846908c60e8c2f285ef0bd20d6c1b7409f80d201f42fc80fd0b36172c50085fb0bea1344050809f00f201dc03a85f3093611fc44088f5122e229c27c84f708e608d41ee83c306e20f6c2f540fd8b3601a403e85f90b9613442cf8a01012601cc010801301fa17942c585b5035a17b441085e700ce03ec04083bf01e627cc3cb41ad877213aa07ec069102e01f42fc85cb06c2251c2f6407d8b3613ca034c59b00fa03f403481ad09e2169c050809f013a138426f85a5093a09542d88487049e24320d6c59b140206b42ca81cb00ee041c43541ad8b36028404e8075035a0f0409484f109be0ff4451823903960f9c317423980ee01d444f41ad8b3608e40d681cb00f201d43098a0b07ae0f6412586088473093c124823900f201d440c83d707b2183c125c3dd06e20e7a124ca0b0473253c50441ad813e027403b88ef129e09520a3c0f511ed01a607e807d00d2166c050809f013a01dc2d78599028e208431981ad0c2e206412a8637093623e431641ad8b5e16641138129112e18b20a3c6050102283403980770fe103f603e822700d203f40a3862d0b5e072c5058617049604a42cc414780d203f42d7807d044e166c30681ad0472092431681cb0452063c31b824d05da189c271850708f611dc20b841b0c4618cc30e80a10126051c4f4836c828f01e40398077062a051c14b834d0c010bb626d841d0979092603480fd035a187403c8073062e18341ae82490c010a9e271896c84930ec411c807900e60e0c1418318847301e403a837106ea0f6430b4229844e093c0c741ad80d203f42d781ad0142024c1b5862d0c0a08a40e581e501021662114c0690c5a01a42d7859b039627640398077095e08a4115c1e10fe108a603b88e8835b166c03480fd0b5e18740d688170c6506b63028077069618b40a3c1cb11e1051620c84bc81fb166c0a283dd028e253c07e414780f201d41eb41458b3601f44a7859b1402028404f809d04aa0fec03b807511462424122810710e103f607e861107c6186207ec3df07ce187a03fc34b080d01f603485e10b3601f42c48129035a167203ec59b00f201d42e983d9098213c2034c59b140201e403a85830b4603f42c485d70472174403485d310320f5c1ec85e307ba0dc426084c5099e0e8c1ce84f709ce0a9c21e847b089a1762034c5d100e601d4094837507960f2403485cf01021f5c0a38111028901a619481290afe01cc034807700ea20842ee85db03960bb43f1884d049601f403f8157097608ac11484770a1e120c29542399416174c09481ad80ee01d43f3889e81fb28042cd858301fa155c0d68a0b0b7e16f44b041ad80e601dc03a8129044e227c3f2884f03ba077c450889b049208e40d6889c8aaf161c11385570462273c0c980f10b260e2c26284328b231f940ef889a81fb160c2cd8591112a072c11380730042004c03b824b0fe204fc07e8830912b22543044591912a164247cc24f11f1168e2d189470b11273e0ca8556902f087425c45a38b46251c2e88a0b0ba6202609489868fc30fdc28545a38766168626784ea8b0716742c188950b41160e2ce859b1402282c2d180750b0604a4083884e8b3728043f088170b3a166c11388090b42226607b82309013282c2d1859b00ea160c40d80f30252041c404489589a2273a407c223101d214e11182309037008400980fa8fc31f8440bc5cb0b6a088c2c5880f81e608c23f0c2650fc11f9e0e585da8b7b16f450580f30b7d1f8650087e10b121f9c0e585948fcf008400980fb00ee1f9c083880e8fcf01dc3f3810710a51f9e088811f10dd1f86010801301f6280403980750fce225440b881b0fae04443f048958042004c07d87e70396225403c807507b20f5c505837107ba18241cf85da912b008400980fb0fce072c503481b83ba077c0a088990372225240bc07300ea1edc0ee81df103606e440b482180f201cc1af83168857106c215481980f201d41f583d68fcf) (ReplayFast.packedGroup 6 0x153a12fc26f05720e0414440a3822e218a001c39d12ce17041d5825f020e0e7412f805910f6016c43380570ed2017444483750446171c2e0889101461424447824d04ba0f9443b8a050b02000a051c25f06ea029c05183f7086e250c27c4437886e27721bac39d12ce250c2e1425f84be0f741ba425f873a0dd42e485b30b820eac2ea85c700b2015c284825f0e6225821bac3750b6a177a145c55d051507160c981c4873b170402c8057086e0e741d5860c873b17041d585a1086e029c05183fb0b82017402c83e3073a223c08988428b4317041d582430b4218d22eac05d00b2243c1cd887a8b6b16d42e045c78b82271c2e085d50b860dd426f83e30b8d13e627c860b00b2006c0088101020e03dc40945d593d6177c08385c10146025402c801b0022165c07d817b02e203cc40545c18b82250c30d45c18b821754121805b00ae179c0e2482180ba016c1e547ff853203f227cc4f90c160e8430d45a383de168a278c0b709e11fee01f80668d9b259c4a186cc8fe703544ad47f182f21f923f5c49113a11f9e0ff89fa8fcb094c12880ae87c30f8426b407580ea01e41ec47af926e24ac16287ae8fc7130426180ee8faf13141c443a5875e0e923d3c44b09911e8e02681008f33072c4e6436d875619ea1aec35d0eea0db43aa40238526008a115c8e90456230a3b3c0790ecd1de63bc88eb0ff6077c46447798ef2076c0f087f28ef31fac0ee88c483f707ec0ea4619812e18623bbc8fd0ffe07844664577806e15da3b5c18703b11d9e13b802a8eb71cc43a2c8250eb2045c409473182221da408e88588223044408987788e4b1b9433546f787ce0f8c3924423812e108a268c8bd09a21ec2187c30f0d091bd61dc83d88de70ddc1b987148ddf12e437784b28dbb0f8c36e40e981d21322372c68d03961aca187c73f03961b92024c049061d1bc604c809b09391bbe19b83668dd30cd41b346af866a12da350c0e101c61322348c22504461ae2178c317132a0bc44ab43a5874a0eb4374468f874a19da22cc45908c61aba31bc275056118ce0e389f7038118be22d873885cb0d84172444388fa110a316c683032a1ad2211c09b07f90ed621183b48917277c36141fd93060d3a0d6c48b035a12cc0fe84b08c4f0e8414346238696102a30fc41b08ed18760ca822e860f0bac183461981560d9a30bc0e902190bde19d82f68c270ddc1ef870c8c23088c44c43b986760bd21dac1a908a50ec602181c2850b0a1434986a507621a6a142c3b5050a0ee434743b58d220ed434b460f855a0f2a306c87b0f2e044c41d4609883a11f423b446988d2117c358460787c60f7c350431b8686254a18cc31b0631181614e860184ee0bd22c7c3e30b1d113e229844f0bff0d0415645fd853a03f22fdc4c5089d17e620f84348baf0cc42eb45f5893a12da2f9c421033610ca2f8c29d071117be0ca89df0c8917b61f18406832306a42118190879302fc1e445eb81e20e2a1c2c0f7070917a60ca842a8bcf064c4ef45e590a61b222f1c21d12f517860ca89b28bbb06544ef45db86c212c22d3c5a703a9079604081e48bb3011c04544b5896a0bd22ebc28105e912d619884b48ba70cc417a438386e60e12143c373050e0e0a204c3e30811174613d833905e9173e185833107120dec1bc82fa8b970cc4207431b85f60cc418d45bf82e2102a2dec3150bfd16de1af840e85030a042db45a783f6169a2ddc29701f916de13b843088a3088c4cf42bf857e114225ac33d096916d61d485a088870aa422145b181f20e122d7c3150b6d169e10284b28b4b137c284410381be040a1d9c2830e150a161d883b30d2508fe05e823e801f01ac00740a1850a02822d1c0c313dd167e19a89fe888b0d0422244f1806a13c22cec4590de915de05c89aa840302fc2bb4085863e0802019c0330109166e0b38976817702ec3a2459588ae27b22bac0b30ae90f3e0b283ce8b2703dc47b458f89aa13da2c5c4c109d9131e26384528b13119422f84690e6115ce20f844c857f0afc4b14451857e1eb42b987b0857f0afc228458788ae119423186f68b0b1bcc37886ee8b0703144a0457f807e25422abc37907a9154e0b28104840309c417f82ee83130624100454f80760b24213828a892f06140d54495892a02b424b452b83da030c253894c8a2f0124044450f874a0eac1d7871a89f30e8c1d48606873f088c25e431580b20e7c18a84f905860b1444844f980b2015c3b482c10ed9120e2918541032d0f6e1e88132862b0c5408983da862b0c541cc839e862b0e7c1ed805702221de42418057062a1034274c39b0f5d0e7e1ed839f0226017402c84e8810b050405a8084873f015c02e839f0f4615cc3d2439f873e015c02e80590ece0f6c27c805700ba01643b3840d0f4e0e5c3d24503898a0e3a1cfc05700ba0adc1cf87a489f304443bb44f183c2021a274c88905b2222a273c265082113863ac82c10eb5120e02e8057057e120a268c11711210afe16182c5057e24ca267c1f10a2d120e4b187b100ba015c4b182bb0f5911ce288855287b710dc1ed445188a20b5416b892c88a3249c16c892887b7114402b805d07b61d5a228c45108ab0b14161884a88a3015c02c874f07321d6221bc01b002203ea214c41f08650f6e42282d910810f2e22a84bf08a10f260bf8248855f138c15743c38b56))) (q (ReplayFast.packedGroup 6 0x149400b8019005a1eec0bf82110346150c288819703b607543df4211887611044a587c8840b0ad43e5420193e61d0a03bc1f500ed079e3dc80090e8506fe0f781e6829f1f3c0fa8743029202ac05480090f7204643da87c302c206dc0df81bd0f6e1ef43e087bb00da014c0fb817f017e053c29785510876080424f849883f3056c3dc87c302461d0c0b087b700da05a43e88149065e1f4c0db81bf037a1ef43e087bb087e0f220fac7cf13e6048c0ad87b880ef01dc3a141e78946084a0c1c0d3133100260048077836e1f0a004c0090f9d00ee25385b2801301dc3e481e700121f3403480cd00ae00ec0548399057901de00487cd05be07d201dc337122a26640c1400983f2079c3e98069019a015c00487c9068201dc3df803b015e26640af81838f6a0e5c3e8403b83ce1ef43e981ff0f82030c253832d030607c43e387bb0a4a00ec0ed821108e6065a0fac7bd03ce01dc3df81830fa607e406689f700ce1eec2928019005a07d421d84cf0a8614443e18197037e14ca0f3c1e703f31f3c02187d3019a019c4a482dd0f9a00243e441e78fa61ef43ea87c703f21f3c166832d03cd07e63e984a30c9d079e3dd852503f101de1a080cd00ae01dc10280af1332057c074c7b50fa20e5c3e740e78216039c074415d864608ea0a7c14f03da14a2037c06f03e614320a9c0bd00c1002603480cd0912015c190805503ce002400682730f9609b419e815308821ef410480af0292057c0ae87d10f8a1004295864e82a7033402b832107320e543da87d102b6039411a837112aa1edc10487c10f8a054c3de80c30491079e0f3826d8faa09b432741e7819a122419081e7055611041cc83950f7a1ed43e8820902b60d0c11a41e780d2033424480570642158c4c285470ada19442d187c103ce15ba328c9850ada122419083430fa210042b7864f8f82168e0df87c28adf030c253835283cf10043e8815f015e079c10282090f7e1ef40c184410345122615d87ce8423076c108427f867609fa196c1bd0f850af64bf87b484db168c21e82bd03de129406183210aaa15442ac89850ade157c196848906ea0d4c136827307c60bf43e583b90fa1193605787eb0d5e26da10fc21f097203440e44647844e063a321c8b30eea046c42b463982360484091880a86070c0c0ef81db0fb90c0e3ec81dd10c10bfe17f884706061f3217fc30505fe1f2a2d9c2ff0b65186e06887fa8b93010c0334579883a283a2a9c3df080d14f60ef81dd1051114620e837708a1147628e853d0e8e076c3a5453d83ba077c3c0453b838610a40d544c78986131a29bc107101914ce0ed87c08a4b1eec21387c68a3b1d243bf81e10f0d140e14e850313a914561ec85c907a5117606689f688b31164354845d0d55140625d822e891f0c0411f44838cb603dc320446d892612ca22ac66308ae199a1e6c3710961097e24787f2807300e412f427f84fe0f3417d444387b2154c1e943c7802e26921b8c3430fcd098e22f844284bb011c4f041cf86ee0f1a0a6c0df01c60f52059c0b300c104ae10281d481bb0ccc15940b5881e0354208408f806a078424184f0810711b422a80a3010604ac04740a38e9e0dc2041c3ff016a11b406e8455010600d4051814d022e04641318796829b05341318764829b048c43d825d00c2220c28e814f0a75020e22a80dd08da0ffc0fd808302da11b40a68411009a04ac135816b01f600940e781c70d42081c280412b8146053422a8387009a037407d802501be16840d7829d0532190c32686570c721dac1ec864704ae193c4698650814705b4236814d08aa105420880dd07fe0adc09589ad014507ee0fd8123022e21da0fdc7570ec504ae02680b504c6096407d8553004a036430d814b02ea14dc299812b0e9e07ec3c482450f25028e347816d08220ffc28a40838106023e3a881230145020e05a80830af21494047853b8a7605d228ac04d016a154c07d861b004a052c0ba853d0a2a076410787308d1f1a3c08b875782321e42398c7310246045c43747518f0604643b0474f8246045c43d47318f1a1e2c160878e8de3009407d468f90ee1d8c16188748caf05b420a85d58616175229cc6a101f511560b6814d131610420a6c46d02da053408f84110c6a1d6a0a6c16d029a10520e8c33b03a1053623686570d1e11540a58151029a039440f4455816a11b406e84550cae00bc1ff8175134614e2347c1170c6a048c409465782da104431a875909c304643a74455856e26b423684550eae048c420445588da1154270463582d20e2c1be810a829b05440a68814841f07740f4820e879f0b6c4d640dd82da0f3c208804d08da154c09e80fb01ba186e30d812302321d7230dc771022e21421e7c3cf0715179e04b80ab06d10f3e0b6846d028204f420883cf0ea2048c40e45d586621802152c015054917260b281308b8f05a44bf4549809e00ac14985a0839f10bc2d041818302076c0e742a5804e0a92280c50104a911b60b6894908290ce601f8100856b0ce413d82b483f310fc0fc85490ab611b2003c00705560024006852e8b830aec4d845b587d60f522d9c31f06a11686027819e85e70cec1794581875e1a3a27cc0cd02f510de49f838887ef087421484b9096610e419b849d0de208240e1804305c2019a1f2c3a30cad0e764a1865e86eb030c4c942b985fe) (q (ReplayFast.packedGroup 6 0x4d2074c15101d10c8619085c08037136400d433b8bce25fa19cc3a907c9041619c82f50156041419d44bb8a1e24721bac51106e9122619a83370911126e03484c1076a03b224cc2990871125e10e81c9038e125c10484b288a70f2c2e883d3098217ea221c04b0055086630c821884eb0ce44ee424b883e092c13a844e882f0e2420b837b06fa10de0ce819b005510d607187a2882f1f5c21a43fb853a279c2f8433b8aae0cec19c436786ce15ec06b826a86730de422142e78f460ce417343e186f213221ebc3fb02ca0f621d8c04f07610f0e17489d2870b0dcc1c243bd849e0f821b8c35f08290dae12783e709ad0ca60e5861e824b05c41d581248637203c35e431781da0e2a18ac14d06510c0e04c89ba848701a412142f187e2126428542e58a120c6c283421b87be01fa10ac9430df5054e10d82148007000c0a9423b800608ea171c0030605077e00181de8013000c00442698006193210ac0030429098e001854884bf000c21b42478006097a121c0030fc908de00187f08433000c3f9420380061faa0fbc00306e107560018766826f000c4e1412b80060862057c003015d00ae001802a81db000c49f40a781e62582052c1cb08ed025607683d6811b075409582030a0d022e1af85b7082a0bc4063857d062e00644ab4073844e225a02ec2eb00f9016e0468073008a0e3a02cc3eb0821015e27181f70a0a093423d8247097611da00ec2910711004604580fb01fe038c4b540038006090c008401b883a098a008c4f30007015c0018011003603ec1d7801c80af004400d80fb012a022402c85ab0b2e170c07980070102180c02b85bd026e177c1e1853680af000c0dc826706d5007e1378288803b016402b816704d21d6a001c05b00ae071c00e85df0006017402b831500b6070c0c982e3046e182c14c8621077a029c05282e50c62105c410801f093508de30885c2803b0c5400e82370022006c080805900ae09941d78744803b017402b82e300b6070c00e82990b410ef61de8314882f16543124315862a16bc2e68315101e163200fc01f014e0d6c17a86030c52138c02e805b0796114c23d84c5082e14941e98a0f0c2914be3b98855023622c2295c51d0ef2046c03d452587ba0fac0e786148a2f064c21642e580ba015c17244218dda119439541858842061421945118942129c48344f98dc6119436a43f38c0e0fcc34e44cf899e200c06187f8899f02dc05c88fe855b0b740218275055a019a244c50504a9121613a82dd055b026c156448383960792239c66907ce1972236c31f06020d3c4c1808686a70c94252835288cf1c6439583a10e45118608d88be887f0cf417a403b81860b2401d415580da05521f9c3e70d4d0f36003883303ba20da1e4c58110750dde29e800686eb24d4251890286830e6446d4249875e0eac37642418492090218bc3170a2e0c42198c38907220cbe1be80fa865b0e9c1bb83df12c90cae24180f501e61a6a157c69104610a9e37b872682a703540a9420f816e083a0d6c32506e905860d682a6816700bc059413982c204e20d6c2af0359044608a8110805b09d4016432981f603fc02689e28607012c015854d033e0a4c21b40918662024214bc35b052e0c4217fc58b12d50af61f989b68573093c27d426d928609b2155c9e30baa274a0a9c33702a509b64f586b28493092439c84870e79092623f84850e6d090639d874108fa1cfa11dc3cd097101ee03d83030fb508d60838240824b041c0924217915a219408b8784840f081c0d54213849e19ba108c11702321d3209bc297087104c6098813702ca0f4a03dc07b0606217c0f0886883ef138c28441f383e607dc4554205865227c2100c1cb0c1104ce06f81328117031c022808a824b03cc09241ff8dee1cb205ec0bd0b1207fc23384610e5d07fe2c48735084a162431741f9842e11b20fac90b11e6091445241f1804e006407d41eb83d603d407b863e83d71964079869883cf1a0c33d834b0ce5077e03c833b13f1053e0a787fd0fda076c3fb41a38cce03cc35a417f82b213e20b3c60d02ce2044090876482cf046c08a87548147028c321415f852a0e420aec0cb0111054e10589fc829f053c47681df1195053e0f081dd118d03a606089b4817b16142ce85870df500c601882cb02a502461858368805b09f41c7400981ae00b2003c0070f6a0804004817f0f71001e003897e80ef111c3d3405382a20572016c1ff12b5001e0fa8743000e0adc01680770f91001e3e780070f9a014c19187d102d21ed40af81190f71014e02987c502ce05ac07440778156025c0a74053800e1f3405e805300ee02443da414f855a02fe00c8066812302fc3e7407780ee1ef400387cd017a053c0a481f7012105fe08c87ce829f01b43db816102ca03a205ec0bd0182079a029c43b005a1f2400387cd03ea1d0c00487b902fe0b743e987c70f9e10140a7802d0f920ad400387cd00ee1ef4029814901521f2c17f8271069e15b42b4855d0a520ae40f887bb13921efa0bfc02d0f9202ac159414f80e20812016c02d0f6a05a43e883950f9d02fe0a781f90fa900b61cc87ce800f001c3e081f50b461d0a003c7d303ea1d0c00487b900ee1ef40a481eb017e00b415b82df0f9e1f24220800706561f440b483990f6900b604b80770f7a07ac3e981f50e8602a44a4806713ee) (ReplayFast.packedGroup 6 0x238400082c70aca237c0588097018a03343f788ad080a007c46c83050066050409e882d113a0f6c09988dd07820c7c0608084806703143f7856511be007c46c830511c203344568405019e235416380b10aee149c2af80c706a9007e00f848511b5007e06287ef019a22b447080010aca237c058801f11b200cc17e830111ba09dc0e880dd0782227409e814b007204b406c80db1312219201cc4050a6214d40ba40338aca237c06688ad018a1fbc4708097064215ac2908033105a0e644ba8864803f033445680c50fde0b1c2b288df060a00dc190856d0aba0e6400f803910ca0dfc2bf882c805f0c9429240018002159446f88e3080622b406680d3038d0006471800111b6024c3f78053115a0334017806511b900be0668785005e159446f8323058e08fc2b288df01360bf4182860111b1014e03580550aca237c163806100a603243c280cf018e2352030c0c30aca237c19180c90f0a033c46a81e911a201842b585670a4203a446e827306020814177839b113a0f0409c886481d3159446f809901d213c44e488c081d30bf418288d904ee10fa064c05f02da025c2b140c391ce030c46a80d3115a033c3c280970736134c43240c380d601542b288df06460b1c05881ef018615a4294815502ae1602063c4a711c9024e06480c5038d00062b288df11c60c8c00080c711ba09ec04987ef018a03243c288d503de0184473856d087e146c18681828127238c2b288df0646024c293855f00c2235406980cf115a03a43c2409391c6000406388dd04f6024c08e8785019e033446a88ad03de07a447388d1087e0bf438384f100662304416814d030e110a08ec56511be0c8c0f088d501a622b4074c0e9023a20b20f0c2c700c215b40a8c51b016503a602f809702a1031e2b288df0646025c074856d0ad6146c2b38521018e235406480d3019e1fbc456830100660f920a8c975042d031e163856511be07b446b80c70fde054446c80b3090a1e120a8c08507820f140a8889c818f03140638785115a047410b85611059060e01888d881d30b1c2b288df01620d3c18087ef019203a446a40018aca237c4718323058e00043f780c50192031c46a80e90f0a01442b288df064602c42b48155042e039444e4061858e159407488de8003238c0008865072e2382000c56511be238c19182c70162026c04c8093000222b406681830f0a235401780610a3e157c074c56f11c901963c2802f0aca237c19182c7091d0006035856511be238c19182c701321614074805100021e1406788d500ca237423681e103ba23044e488d080cb01443c2806512b11616163856511be02c42b4834f060a0c0446c88dd12b2238416e81230f090b1e2b288df01360adc47082c7057623644d388da8b032274072886487b704f444e80df07b515f64e588d08acb034406b81c687cb0f9410b4563842e134e08e83e592ea20b20d3c1a707c90f463588663101e1b2a179c94306550b4626d84d30da503761e882f2817f0adc05f863705620374013810d05a1155e243858e8a23057435642d785ae0dde1bb85108aa3005c378446f928611ba292c4a106a114764a186d08a1b0f041fa450b817a20f210ac8cf12020784402417193d608520a1c0f302e2050a19ec0130a390ce619c85248427084c336432785020bd41dc833d0a1501c602a8071064e143208dc11902361dea2a5c187033d13860ca868882231d6c31c84e10222047c3af44e18c7213843a9447992be1ba2159c099132d02fe15982b1013602fa016c02d056109163bb822b048a164219fc025002a067a187c4f7061d0ad634f866b0d2a09b4372847884fb0cfc15a82b104fa0f4a2a4c48709ed0c3e39f830f0e76151e20e8476879b0cac07f83cc86ef001c1bb81e1105d00b60f8802c8a8703cc31d453d82521a7a166c2cd0d050ea638d81710cb50c6633d81710c7507fe1fa81ff06ca0b3c124893082bb1ad422b86b0808f011c0ae42cf859e1cac18c86fa87470e8c1d44537815202ac24e432f92d60cbc0af437b8d9a1b3a060c5650f5100761bd801c80a703040294011808a004218ac31513b914ce06886ee88db02e4236427586e6266a082c27513ba278c13b810486db1044135816b07f906361d7836c811b063404643878e060e8437f4089870e0222292c65f0742196a178c0a90156094c178451d8126019a1f2c1ab040e0f920ebc94503ae141a0a2c227028914461bb88268a071be437382eb0dd50d260d481c285af01ec089851c85a7247445a811910fd0b3e1a48502859b115c33f42a787ea246c0ffc1ff07be0a9a165c2cf05960b6416682d30f390b3e16582d7059e0b1c3d642d78f420b5449042d1911a22143b442118fbe08443f442cb85ae0b4416482cb0f610b463d582d11265140e37d86e706961bb2274c1cb0a95135e38983e70e01132633c868484930eb412444a591c2046c43244358f4a13a43b442d79246247c16b879e882f0264054817a86eb0a741b2436f86ea24ec48284a512650d1e4c085c70a110c661a3871085f7041c4408879094a21ca065c299082d0226281829d00460c6402380890136032c17d836e87cb082428343a987521bf21c3c29d13b50d4e1bc86f50aad09fe14a827e8623072c243861e84ff0d6c1c4831104fe103a061c0c306a50c86060832082c70e1c21a415182c6)))) (q (q (ReplayFast.packedGroup 6 0x6d40d88067000a10cc4a184bf0656069c120883e800b144c01a82f3000a00340058007106a20c441f882b001e02dc0e68180802f00f40c48011036a06dc0d889eb002e00940be8185006a019c04b80cd043e042c05e82d2806b144c03d800706ee20ac41a8831107a00d410785550a82250c0cb82cd084e12e4170883880f7144c17983911292250c25c80b3029e01de2a1866a807b06a40088069007e06240da81b7036200f201fc39100860c5a01ec51313d60bcc1bb89eb079100460da81b7007e0314008826b007a03fc198855102c625241038077096100f60da81b7002209ac2b080c5007e06c44f580ff0662154401e81d302c625241038077082a03243bc807b1286021408c84cf045622a427488ae802300fc00880e301f500460da81b70a8a00444ce80c5036227ac07f825b071215440608943137e062424c8949055a12e40588077010a091433682fb0d0502c60c4894303560824058866f0cfa0b340fa40b192860f440a7821501621c1421e80811001033e4a182a6819327ac0c6836f018f250c34140c58316038411640c38eda048c42d40c181fe00fc19740bf857e18dc16540b985520eb405f888912f2210205ac0f30cc102ce4a1803901e602c622a8660813b118c1e840958efa118442e40938a0210b2047c9430cd90116501813b12c100f62c1804501fe0cbc01e40838156020a043c9430d69020e056848880b30164351894313421a9202cc9430d4a020c4b3868709b609b420e86a7090e01641f98548810700dc0a3863c80b313dc1ee83c308e9009e34586b9101e192200fc3eb081e020c1f5805902ee025440c823702f2142426085b5137a009c17a8015137e169400f81a506b6139c1d280670c190216337807b020e1aea041c0ab07d6172c04a407992860f4203ac69f0cba203c362405380a619b2038c0f30cbd01ae23f826c80c30a644eb8031809600c202fc05f054601ac030810500d6018403c807500e20f4c1f683e9025612e409b84b304120d8c1ec80e500be020c4a489f70871020e0e1819d02060442038c28100e101e61bc827880e3018402f83b90ba6104a035c05f00d61042037c4730992020426b406b80d6017c151406b80d60fbc1f8806f00d204aa037c06b03f20fc425c8069026d01ae21185f300c20bdc02f8425093e205c4f5821d07ee27641ac898f032617640ce847b06da02740a4816502d605a429b80670b4e06bc21d80fd079e092c26384c100d61c2407780f100de0ebc11982b480df08442688083128611ac45888b7117622e40f98571017601c2035c2630a9a0442032c26d090e1ada030c37100bf017c20680690475017e132840f06c202d402f89f702ee099c2598069048e125a02fc21d04ca10e425c8949039101560c385a680a713843644051843a09ac25c84b304a6082c27f80d104d100ee154865280531314217838e803300a400c819e8073116428840378cea1b6438b86c1006e1c7412786970446063a01bc96712861c6a00fc0e50b8e007a019c225047100be26682d080430f5c1fa401f8c2e0f52009c4b9037610ca000c039115a000400f87848003004c46f8039115a008420688e311c200cc470801311be00e445680010c36019c4168015022a00ba019c2df072a236a010c01311be2524010882d0c360b7c46d803311c213cc2874033807222b4470801311be278c424839511c500c607f80fb01c60e22010c039115a238408a88650002056c0bd4013802600e44568031007a2384008882d022a0082018c013007222b4018896f105900c601c88ad0f0a044c010c10f10c9004e01888650026236401c88ad11c2129408a8785105a00842a240318072043c456402185ba0d0200fc8e1094a04844ce882c8027004c16488e480271fbc182803705060d1400f803b006600c403c88dd062609c4144837f0042004c2dc810101ee20b2018c20d0f0a01441828037017200e44568053006208fc28c851b07fe14842ba899104c2052446b806f038a078a019c01f0f0a1fbc29f80328077007c3c288d50fde054418285230ada15d427881ad03ba23042be88e6803f1fbc1828037003e004c020803f118220b4472842700762354278808f0a460034145403b860a00dc01c88ad00a600ec2ae828d0702238201dc305017200e445685230ada15dc1a7813f07fe05fc44e402f8212219200fc7ef060a00dc05c88e5007606ec4608427003e239c250802f0ada15742b8828d08e20edc470401f807222b447280690002019c01d80530fde06ec460801f113a109c02f8305006e0d140fb88e300aa15042ae854f051a0034137837f0332236c07b882d088a0b9a02ac3050172148c2b68577069e04fc200812680a70c9419188e703ee238a00fc069007222b40ac801f063a054a00fc039115a05644728427060a00dc05c8053003e0ffc4c84053807222b40ac8283000205ec1ff8331069e040c2b6882d0aba03d4146403b91ca1fbc141834511aa0704253803b113a0cc408184b903d620b201dc4a7060a02e401c88ad0002014c01d835506a223741ff832311c6105c0ef4053860a00dc05c856d0ad615742908577010e04fc0ee882d11a203fc2a5837f084a0a3201cc03910ca0464470403992f220b408f88e08067147c059401f860a07f42bb400180021e1447084a5024220b404b89748003) (q (ReplayFast.packedGroup 6 0x1bc4e78074808f087400f88170a1e048c02380490871036e2c980da828b089411180b080eb01d405841438a0a11ec23b4103813a214c047408b93120d7200fc103003e022a081c9670286040c080805f00de17740844143803e01444b3805f00de050c23d80bf05d625ca0a1c9670282176c03c805f00de0284014414180d2058209fc101032a040a074c125015902fe13680bf014e03a209ec2ab00a100664a1801880df250c03740639286018a01fc943007d01064a18040806b250c01a40179286005a09dc9430db901de4a180768273250c187408592860212029c94300a501964a180648077250c01d41379286084a099c9430e4904be4a1815c825b250c316412b9286150a093c9430751048e4a183cc8243250c167411f9286108208ec94309f1046e4a181a28233250c12041159286079a089c9430b31043e4a185a88217250c37f410992861afa081c9430ce504064a1869481f7250c38840f792861c0a07ac9430ca903be4a1866681d7250c31d40e992861992072c9430d19038e4a1868881c3250c34d40dd92861b0a06dc9430ced03664a1867a81a7250c34240cf92861caa066c9430d8d03264a18740818b250c38940c392861cb2060c9430da502fe4a186e08173250c36b40b7928619ba05ac9430dc502c64a186ba815f250c35b40ad9286192a054c9430cd102764a1866a8133250c320409792861912041c9430cb501f64a1872280f7116c01440759286088c30e806e80d7250c35b806b010d01ce1bc805080e30f4c028401984da19ac02c868d0e4a190434a8017010e07941a5830903260a0c100801880df1ab405a85e480db007c028406185fe0182033c4dd046901864a18061052a0e240af8331098a08f2030c9e500a209fc036806700c201dc07985ee80c30184119406d80b21904404868c80cf1ab43648729024a1982031c3190cf61024342406190a6014a02ec45f0051016e1dd802880a3250c4f58074807b0adc237403388ae0272014c9eb12861a4c18d865280371074014400d80a2164c26f8943001a138c1e8803d003e018437984cb097a137c4a18689044e1a32006c03d00be007c26f84e307a21bcc006873d010e0bb4368400d801a00cc02d803d09be138c1e8807d05d20a5c00d867080b7137c3404033801a137c34084df007a007c37984e307a2132c00f803300b61b1402e86be80b710741cf403388fa007c02d869e801b00f426f80330d120034136405b8af21a52006c01f0c820034039868c806700f400f84df09ea016c1bd86c509be191401986ba80b71844028c03d003e137c271894307a21c5434d86c308a21c8201ec03d00a2271201ec05b09be12fc031803d0e3e1b6c4e7867680c7016c0288384807b00f4219406188321074399405b89be1a6c02884bf00b61ab41d9843080b7137c27184cb07a21a6c1b98689028a1a32028c4df0a1d012e1d18386808301c402c403f8dbe0654346402989b209d2008c011053a0a6401484bf007e004e219805f037614cc009403f8052004425f843309be138c2608497000a0e2a014c01100960a74149829900be01a401f8353057a0104098812f025600a401284b30dde12e4217849301a214ea01fc05104a6017c01f806902c2016c11084b901a2095c24b405b815e080c04184b080a3004414c805f053a142423c881680970a4c262837d086601a421b4041896a09641934029853a0a4c1a983e1057a03ac30281308023278c4ec8491008203f40148243102e034421c8431098a0e342778011092d00a6020805f05ca276440b84af04d610e421884ed002200a2020c4bf086100fe05480ad04a2124c3f0403d8326122c34d4003800625c201ac70f0ce6072c36b403183f614ba004c009079500662fc83d0802f1a5432080810cd5004640d804b000a03fc2a8825e8017025408c81230edd001607f8299037a10bc2a8829d000a012c07d80df0a5a206c0f880f10d42132c124800b06ca06e40d7801109c6005c15f8449135e114c27581fe802f0a6414e801680230a64124829d06ca02fc0b8836f09ca13f418a801080170a6414e8249037a06e400c84e3005a12cc132835309fa250c1e8800b055210d41df80b8803303b402d824906a60fd44ec8817066e17fc2bd8211128601bc3d7800a802f0d4c008c94300150016018804b01f603fc02f8061037a0a74008852d03260012008c04b083e03fc0f8805f00c217f40d780fb0d42138c00889a907960cdc4e083688023099420a400581fe037c0f880f106a6250c1e880050022117c1328006802308cc043400582e20f4437c850300f9000e4a189eb0b5a18ac03685c50f3217da000c069043a12cc0008161043a000c279848d0972252406880fd000a070431980410032178c1b082df033e12d41da84c100420e241e9850f019d00160028003800208740e481c7035201a40b089d90972112c223800304d6091c0ad81670d420b8a001c59b0006028a000c497043a004410e84f3002e01e403181b1000212e44c682df05c20cc425d850f0882243a00bc21d067a005c4fb845d0132026c06880510be9005e10e8011800a0702007c2af00b1003629e868c80171bac34986d50dda050c329400789a2046c0614005802206dc0d889eb00d2062401e8017035600fc10489d9000a010c031843905e6142a002c2090132) (ReplayFast.packedGroup 6 0x56080803f014e03d2007c0090082003a005c0fb0016005201fc009004e00fc30980b0807f02e405b80e5002201b405a8027069605141178193007e02fc021842900f1010e23e860903b612aa01ec10b01f203d201dc0c70296036201cc011032a015a015c02b012d00d605f809d01ca01940524033939e031a018c09d0012015a016c39d07ba0ce4203402180420162012c2eb00690086012808680170bac05f4009801627ac004400b801627ac01089eb008d008603680bf013a0084071402b811e0204084400b93d6002a014c06b09ed00260048023828a08c2005c0090132214c04b4009801227ac17940098012008c4ec400981e20024014800b02f205dc1c8838b0b92130426280e702cd00a6132800b81e20e4420a8411129218d40884009805203c41c58073098a13044f58391005605dc073811b02ce252416e840f00160f74004813307260d0c226807880570e2c1be839108221054170808a805303c41c5837d07220994208841513120b840884023805203cc011402993d602fc23d805f00de027419480e4804727ac04c89eb01d6017c03789cf0159002e4f5806d0016026407180bf00ee0086010823901c900864f5822701c9002e4f580f101e6025c083800b00de01dc01189eb0226032c03680bf011203d409182eb0042138c0eb8347015a072c436402193d601e4050802d007625fc443400b93d603cc04b85dd00ed002605780f301510016019800500160a6c14f82a10bce01bc1e78135010e00240d0851d0446019a004c06900120ec2005c021053a0014019804905320c0c2f3841f052601a400580d701aa034401580ed005209542718347011a14e4227835d035e00e2014c03301ae035400280288057066c1a4402981360a4c14c826b085206bc30789c109c6092a005c00500420a7414c85e700660124149800b00d202441b4833506660cdc24d83cb0ae601c40d481890056051c4a481050fc603c401481b3035e02142958961013900860378021026a0b6c019828300de04d424d838b01e201841a28031068a024a018c06f027e014c429805c804300140378283025a27d405f400b801600140188365053e0c2c148811700de047c0198345079e126c02d8553004100c616d829b0066126c018402180420e2a018c2830066002c14d828f05b600c41c585d5004301a403880510042037c27183b5005500c61a280bf00c20c1c07b898701ea04a405c4015927a033a005c3330156001408b806f129200544ba800b026a050c28e400b815600544ba894900660ccc19b83cb013610ec024817b0016028c0d98031094602ec0df803d0ab6156200ac949015625fc4ae8110800b00cc00283cf02560134021804f002a0124081810d00c606cc0144063831200e616b8038800b018c0818033068a0a0c1e7849b000a017c03782a5078e075405f8131013e0142002c033079e126c031810300220d1414186191372001403782a5078e07540778070800b004408182b30c320954019841f0852186403489d900260cdc05e897f06ce0014088406380660f3c14e806f017e106c1488069050627644a2806300560ed426185170321018e4ec8945043a0a74008835f0092040c19f82490ef2018a095c3cb095e0ec2081c29900c200cc14d82db093601bc1ab836100220d1414180ef0baa04ba077c0bf013f106c2168307027d024e049810100bb027404f8098807302740958102806727ac0a4805d022e01bc01c8033019e03bc092851c829305244f58011015e02a440780c0829b0a0c14c85e100dd05264f5805d029a01ec14e8117056613d40a489d8829b27ac1a28283053201e4030806f029a01840378419061210b400b81950256214c029414d883204fc2164149866e1272097c02100e1045e14c8374816703c404ac0730715002e00580951126045c3d9405d80ba0d8414c814913d601bc0978223016608c20a4c05d05320d844f5806f0066147202ec9eb00b9050e0a181071112053c3b4405d87f201e403d805d00be0fec07d8293054201a42f980ed00560c5c06f8143028202fc2ea892505d6014203dc07900f601ba0a3c05f053a0cea014c9490052051c3cb814f079e243a0a3c9490052051c0a683cf0f2900a601489490f3624740a883cf122100a648c8149122200a448e4149934e026c48c891d029217243cd415587ce0f7c0614047808e02720a9c07300e100a615d802882a30b0c014414f858a00a20a6c2c10051052e1a6802882930b54014414785b200a20a1c3ad005105061548028826b1194014413387820ff2091c3c105f104161e0813480a30f6402840bd85660862050c01105e101d600883f680af021c07280bf00ae11ec23e806b00f2138c28380e3049a191a02bc133017e021c072804700b2187c03780750a8e01e402b85bb07ba00a4142896880eb187c037806100520d3425485fd08d1011e05780bf01ca08a407140258696040200fc119092a02f4497401192ce02fc0a08079003e1074023805901c604cc008800d01c2050c1ee83730e190046008806f008e04cc00f8059028201e403a8029065a028415483a700a204041bc827d11f625140ec84b1004a173c28a4075808e038c00f80590bc6184c0828050808f011c04780eb003e049406c4047808e004403a40db832a05141174047801a075c06d804700eb))) (q (q (ReplayFast.packedGroup 4 0x1e405f841d006a17a406980d9026e13ea00ac00900f2000400f800b00c2092400e83fb0562005200fc009003e125408c802900f200840c6802b07560162015c079005e00b40aa8138804300ac49a8021022a00b40aa850d127100b60008073029a0e22015c0010b3e24e40aa813c80530d9409082491269009601d84a8803f01e40008061003a0fec1588141003d006e0578019818602a409280c0802f02bc02c80e30572039200ac07b028224b2007c0bf0fea0094403400d802e11440154001801a000424f800f0062002a007c009001a02bc26a8001093e01641f18028801b0024006400181fe0bcc004800104ca143c4128383024d0006000807d0b26021a006c593006e020c09280dc8017003c1ff8015001a143c005400d801e0ffc00a801102020384313801900dd002e00a802d0106003c005803f07fe006c006807f0c460f74284824d008900b6007800b007e0ffc00a801b0696089400683a106e616c40168509049a02fc0c780ea8037042c025803d0705005600783ff00220eac00a80210b7e026200ac015001e0eac008801b01e2046c10d80948037258401f400b801e0ffc01f801101f6021c112822f0326002c03e8467050e1c2c03782830bf202fc00d80788017002c0088087007e089405982308017003c1ff80110015) (ReplayFast.packedGroup 3 0x4e0008073002e17ac011400f80b6101a002c005001a276400085fd00de11ec00780db015e163c02c4005817e0014037800f000e005c0ca80130162120c04b4013802e003c00c80bf045203a40134007818a03dc08482b901710016000800d0ffe107c07e801313b2205c24686190af600144bf8006801f034c06c858f08f6036410e84b7068a06342f6400d80f202fc004801500220034069855701b1003600d801d002a00040088009017e01e403a89d9102e175c02a825d0a6e26e40a98155001a003a00dc009002a004403c801b017e01bc008802f090e13dc188813a803b00542f1800107f601ec03780110012)) (q (ReplayFast.packedGroup 2 0x14005806101b2016c008803b021e02fc075840b004a12b40b9816f090207bc001400780de10ac05f40058012001c0098155000a003c06180150191003e00b800700260014007836b0199003e0aa800f02960ef428e4017800e004c0aa8005016a009c00ac14b001d001e0008061002602fc0aa81cf000d) (ReplayFast.packedGroup 1 0x4f58001001a001400585fd000a0044005800100c201bc001811d026a00cc018400380de00140058011000e04b400480390002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14089 : (runProg 6 (evenMask 217) (s14089,get4 s14089 0) p14089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h96 h107 h108 h110 h116 h117 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s14089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6994 u28 28),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u71 Z1167 71),Z2459,Z4508⟩,⟨⟨Z267,(R Z7256 u28 28),Z267,Z267⟩,(R u65 Z1704 65),Z2828,(R (R Z5308 u86 86) u117 117)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z7696 u28 28),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1928,Z3256,Z5730⟩,⟨(R u1 Z817 1),Z2151,Z3967,Z6795⟩⟩,⟨⟨⟨(R u65 Z28 65),Z7070,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u96 Z1228 96),(R u121 Z2542 121),Z4686⟩,⟨⟨(R u71 Z326 71),(R Z7343 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1758,Z2884,(R Z5396 u90 90)⟩,⟨⟨(R u12 Z561 12),(R Z7810 u116 116),(R u12 Z561 12),(R u12 Z561 12)⟩,(R u7 Z1984 7),Z3373,(R Z5784 u117 117)⟩,⟨Z917,(R u43 Z2243 43),(R Z4216 u86 86),(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7154 u108 108),(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1365 u28 28) u155 155),Z2623,(R (R Z4950 u78 78) u90 90)⟩,⟨⟨(R u7 Z343 7),(R Z7491 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1826,(R u121 Z2956 121),(R Z5466 u91 91)⟩,⟨Z663,(R u71 Z2022 71),Z3491,Z5872⟩,⟨(R (R u84 Z1018 84) u116 116),Z2295,(R Z4286 u90 90),Z6890⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7204,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u96 Z1640 96),Z2674,(R Z5045 u78 78)⟩,⟨⟨(R u65 Z421 65),(R (R Z7593 u28 28) u108 108),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1857,(R u121 Z3046 121),(R (R Z5582 u93 93) u117 117)⟩,⟨(R u71 Z742 71),Z2073,Z3645,Z6750⟩,⟨Z1088,Z2404,(R Z4364 u91 91),Z6917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7037,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u71 Z1174 71),(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4576 u117 117)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z7274 u108 108),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,Z1734,Z2850,(R (R Z5325 u90 90) u91 91)⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z7738 u28 28),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z3260 u125 125) u128 128),Z5741⟩,⟨(R u65 Z849 65),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R Z4064 u78 78) u91 91),(R Z6819 u28 28)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7084,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1253 57),(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4714 u117 117)⟩,⟨⟨(R u71 Z330 71),(R Z7401 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R u43 Z1773 43),(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z5403 u90 90)⟩,⟨⟨Z609,(R Z7825 u116 116),Z609,Z609⟩,(R u7 Z1992 7),Z3382,Z5841⟩,⟨(R u84 Z947 84),(R u43 Z2248 43),(R Z4245 u86 86),(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7167 u108 108),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2656,(R (R Z4972 u78 78) u93 93)⟩,⟨⟨(R u71 Z363 71),(R Z7518 u108 108),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1830,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5497 u91 91)⟩,⟨Z705,Z2042,Z3506,Z6719⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4314 u91 91) u93 93),Z6894⟩⟩,⟨⟨⟨Z194,Z7227,Z194,Z194⟩,(R u96 Z1649 96),Z2683,(R Z5056 u78 78)⟩,⟨⟨(R u65 Z428 65),(R Z7633 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1871,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5670⟩,⟨(R u71 Z749 71),Z2079,Z3689,(R Z6760 u108 108)⟩,⟨(R u7 Z1132 7),Z2429,(R Z4384 u93 93),(R Z6942 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z7043 u28 28),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1205 u20 20),(R (R (R Z2503 u108 108) u110 110) u128 128),Z4624⟩,⟨⟨(R u7 Z317 7),(R (R Z7288 u108 108) u116 116),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1743,Z2859,(R Z5356 u90 90)⟩,⟨⟨(R u12 Z547 12),(R (R Z7752 u28 28) u116 116),(R u12 Z547 12),(R u12 Z547 12)⟩,(R (R Z1971 u110 110) u118 118),Z3321,Z5750⟩,⟨Z859,(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z4084 u78 78),(R Z6835 u108 108)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7108 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2607 u116 116) u118 118) u122 122),Z4722⟩,⟨⟨Z334,(R Z7440 u108 108),Z334,Z334⟩,(R Z1815 u107 107),(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z5410 u90 90)⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R Z7843 u108 108),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R u71 Z2007 71),Z3441,Z5855⟩,⟨(R u84 Z999 84),Z2253,(R Z4252 u86 86),(R (R Z6879 u108 108) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7184 u108 108),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u96 Z1588 96),(R Z2662 u116 116),(R (R Z4998 u78 78) u117 117)⟩,⟨⟨(R u71 Z367 71),(R Z7568 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1834,(R u57 Z3022 57),(R Z5506 u91 91)⟩,⟨(R u7 Z714 7),Z2053,Z3545,Z6732⟩,⟨Z1046,Z2336,(R Z4332 u91 91),Z6898⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z7235,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u1 Z1666 1),(R Z2692 u20 20),(R Z5256 u86 86)⟩,⟨⟨Z440,(R Z7647 u28 28),Z440,Z440⟩,Z1898,(R (R (R Z3120 u108 108) u122 122) u128 128),Z5695⟩,⟨(R u12 Z771 12),Z2083,Z3795,(R Z6775 u108 108)⟩,⟨(R u7 Z1141 7),Z2437,(R Z4404 u93 93),(R Z6972 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7056,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u96 Z1217 96),(R u57 Z2509 57),Z4648⟩,⟨⟨(R u71 Z321 71),Z7296,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1752,(R Z2874 u117 117),(R Z5379 u90 90)⟩,⟨⟨(R u12 Z553 12),(R (R Z7761 u28 28) u116 116),(R u12 Z553 12),(R u12 Z553 12)⟩,(R (R Z1975 u110 110) u118 118),Z3352,Z5771⟩,⟨(R Z888 u20 20),(R u43 Z2198 43),(R Z4116 u78 78),(R Z6845 u28 28)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7129 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1358,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R Z4925 u78 78) u86 86)⟩,⟨⟨(R u7 Z338 7),(R Z7470 u108 108),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1820,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z5424 u91 91) u93 93)⟩,⟨⟨(R Z651 u93 93),(R Z7850 u108 108),(R Z651 u93 93),(R Z651 u93 93)⟩,(R u71 Z2016 71),Z3471,Z5866⟩,⟨(R u84 Z1007 84),Z2259,(R Z4272 u90 90),Z6886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7198 u108 108),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u96 (R u94 Z1634 94) 96),Z2668,(R Z5018 u78 78)⟩,⟨⟨Z387,(R Z7589 u28 28),Z387,Z387⟩,Z1838,(R u57 (R u43 Z3032 43) 57),(R Z5544 u93 93)⟩,⟨(R u71 Z733 71),Z2064,Z3551,(R Z6744 u108 108)⟩,⟨(R (R (R Z1074 u86 86) u93 93) u117 117),(R (R Z2346 u110 110) u125 125),(R Z4352 u91 91),Z6903⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7252 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u65 Z1694 65),(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z5290 u86 86)⟩,⟨⟨Z459,Z7659,Z459,Z459⟩,(R Z1922 u117 117),(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z5703 u117 117)⟩,⟨(R u96 Z804 96),(R u121 Z2115 121),Z3854,(R Z6789 u108 108)⟩,⟨(R u7 Z1148 7),(R Z2450 u107 107),(R Z4416 u93 93),(R Z6982 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6996 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u71 Z1169 71),Z2463,Z4546⟩,⟨⟨Z268,(R Z7261 u108 108),Z268,Z268⟩,Z1712,Z2829,(R Z5310 u86 86)⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z7723 u108 108),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1931,Z3257,Z5736⟩,⟨(R u1 Z823 1),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z4056 u78 78) u86 86),(R Z6802 u108 108)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z7072 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u57 Z1239 57),(R u121 Z2548 121),Z4688⟩,⟨⟨(R u71 Z327 71),(R Z7359 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1760,Z2885,(R Z5398 u90 90)⟩,⟨⟨(R u12 Z564 12),(R (R Z7813 u108 108) u116 116),(R u12 Z564 12),(R u12 Z564 12)⟩,(R u7 Z1986 7),Z3375,Z5786⟩,⟨(R Z940 u20 20),(R u43 Z2245 43),(R Z4224 u86 86),Z6864⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7155,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u96 (R u84 Z1438 84) 96),(R Z2634 u179 179),(R (R Z4954 u78 78) u91 91)⟩,⟨⟨(R u7 Z344 7),(R Z7502 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1827,(R u121 Z2957 121),(R Z5471 u91 91)⟩,⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R u71 Z2023 71),Z3500,Z6713⟩,⟨(R (R u84 Z1019 84) u116 116),Z2308,(R Z4306 u90 90),(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z7211 u108 108),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u96 (R u94 Z1643 94) 96),Z2677,(R Z5049 u78 78)⟩,⟨⟨(R u65 Z422 65),(R Z7594 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1868 u108 108) u116 116),(R u121 Z3055 121),(R Z5584 u93 93)⟩,⟨(R u71 Z745 71),Z2076,Z3649,Z6753⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R u43 Z2407 43),(R Z4368 u91 91),Z6920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7038,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1175 71),(R (R (R Z2480 u46 46) u64 64) u176 176),Z4582⟩,⟨⟨(R Z295 u78 78),(R Z7276 u116 116),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1735,Z2856,(R (R Z5333 u90 90) u93 93)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z7739 u28 28) u116 116),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,Z1951,(R (R Z3261 u125 125) u128 128),Z5744⟩,⟨(R u65 Z851 65),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z4068 u78 78) u93 93),Z6822⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7085 u28 28),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u57 Z1254 57),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4715 u117 117)⟩,⟨⟨(R u71 Z331 71),Z7411,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1788,(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z5405 u90 90)⟩,⟨⟨Z620,(R Z7827 u108 108),Z620,Z620⟩,(R u7 Z1995 7),Z3384,Z5850⟩,⟨(R Z969 u91 91),(R u43 (R u12 Z2249 12) 43),(R Z4246 u86 86),(R Z6874 u108 108)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7168 u108 108) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2657,(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R u71 Z364 71),(R Z7520 u116 116),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1831,Z3018,(R Z5501 u91 91)⟩,⟨(R u7 Z707 7),Z2044,Z3517,Z6720⟩,⟨Z1032,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4316 u91 91) u93 93),Z6895⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7228 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R u96 Z1657 96) u128 128),(R Z2688 u20 20),(R (R Z5206 u86 86) u90 90)⟩,⟨⟨(R u65 Z430 65),(R Z7639 u108 108),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1879,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5685⟩,⟨(R u71 Z751 71),Z2080,Z3690,Z6761⟩,⟨(R u7 Z1135 7),Z2430,(R Z4392 u93 93),(R Z6955 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7049 u108 108),(R u65 Z20 65),(R u65 Z20 65)⟩,(R (R Z1207 u20 20) u32 32),(R (R Z2504 u110 110) u128 128),(R Z4636 u117 117)⟩,⟨⟨(R u71 Z318 71),(R Z7289 u108 108),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1746,Z2860,(R Z5361 u90 90)⟩,⟨⟨(R u12 Z548 12),(R (R Z7755 u28 28) u108 108),(R u12 Z548 12),(R u12 Z548 12)⟩,(R Z1972 u110 110),Z3322,Z5752⟩,⟨Z864,(R u43 Z2193 43),(R Z4100 u78 78),(R Z6839 u28 28)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z7114 u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2608 u116 116) u118 118) u122 122),Z4724⟩,⟨⟨(R u7 Z335 7),(R (R Z7449 u28 28) u108 108),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1816 u107 107),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R Z5413 u90 90) u117 117)⟩,⟨⟨(R Z647 u78 78),(R (R Z7844 u108 108) u116 116),(R Z647 u78 78),(R Z647 u78 78)⟩,(R u71 Z2010 71),Z3443,(R Z5858 u117 117)⟩,⟨(R u84 Z1001 84),Z2254,(R (R Z4254 u90 90) u91 91),(R Z6880 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7190,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 Z1589 96),(R Z2663 u116 116),(R Z5000 u78 78)⟩,⟨⟨(R u71 Z368 71),Z7572,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1835,(R u57 Z3029 57),(R Z5508 u91 91)⟩,⟨(R u7 Z719 7),Z2055,Z3546,Z6733⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z2342 u110 110) u125 125),(R Z4340 u91 91),(R Z6899 u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z7238 u28 28),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u1 Z1672 1),Z2738,(R Z5266 u86 86)⟩,⟨⟨(R u12 Z452 12),(R (R Z7650 u28 28) u116 116),(R u12 Z452 12),(R u12 Z452 12)⟩,Z1919,(R (R (R (R Z3123 u108 108) u116 116) u122 122) u128 128),Z5696⟩,⟨Z773,(R u57 (R u43 Z2086 43) 57),Z3800,Z6782⟩,⟨(R u7 Z1143 7),Z2441,(R (R Z4408 u93 93) u117 117),(R Z6978 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7057,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u96 (R u84 Z1225 84) 96),(R u57 Z2512 57),Z4666⟩,⟨⟨(R u71 Z322 71),(R Z7310 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1753,(R Z2875 u117 117),(R Z5380 u90 90)⟩,⟨⟨(R u12 Z555 12),(R (R Z7763 u28 28) u108 108),(R u12 Z555 12),(R u12 Z555 12)⟩,(R (R Z1976 u110 110) u118 118),Z3353,Z5772⟩,⟨(R u84 Z894 84),(R u43 Z2207 43),(R (R Z4192 u86 86) u90 90),(R (R Z6846 u28 28) u116 116)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7133 u28 28) u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1360,Z2613,(R (R Z4935 u78 78) u86 86)⟩,⟨⟨(R u7 Z340 7),(R Z7475 u108 108),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1823,(R u57 Z2946 57),(R (R Z5429 u91 91) u93 93)⟩,⟨⟨Z653,(R (R Z7851 u108 108) u116 116),Z653,Z653⟩,(R u71 Z2018 71),Z3472,Z5868⟩,⟨(R u84 Z1008 84),(R u12 Z2260 12),(R Z4274 u90 90),Z6887⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z7200 u116 116),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 (R u94 Z1635 94) 96),Z2669,(R Z5019 u78 78)⟩,⟨⟨(R u1 Z398 1),(R Z7590 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1845,(R u57 Z3033 57),(R Z5549 u93 93)⟩,⟨(R u71 Z736 71),Z2067,Z3613,(R Z6746 u116 116)⟩,⟨Z1077,(R Z2347 u125 125),(R (R Z4356 u91 91) u117 117),Z6905⟩⟩,⟨⟨⟨Z247,(R (R Z7253 u28 28) u108 108),Z247,Z247⟩,(R u65 Z1698 65),Z2825,(R Z5296 u86 86)⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z7669 u108 108),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,(R Z1923 u117 117),(R (R (R Z3234 u61 61) u64 64) u191 191),Z5705⟩,⟨(R (R Z806 u76 76) u78 78),(R u121 Z2117 121),Z3866,(R Z6791 u116 116)⟩,⟨(R u71 Z1158 71),(R Z2452 u107 107),(R Z4420 u93 93),(R Z6988 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z7000 u28 28),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u71 Z1171 71),Z2472,Z4548⟩,⟨⟨Z269,(R Z7268 u108 108),Z269,Z269⟩,Z1724,Z2830,(R Z5312 u86 86)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z7728 u108 108) u116 116),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,Z1937,(R (R Z3258 u125 125) u128 128),Z5738⟩,⟨(R u65 Z840 65),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R Z4058 u78 78) u90 90),(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7078 u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u57 Z1242 57),Z2560,Z4702⟩,⟨⟨(R u71 Z328 71),(R (R Z7360 u28 28) u116 116),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1761,Z2888,(R Z5401 u90 90)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R Z7819 u108 108),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,(R u7 Z1987 7),Z3376,Z5821⟩,⟨(R Z942 u20 20),(R u43 (R u12 Z2246 12) 43),(R Z4236 u86 86),(R Z6865 u108 108)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7156 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1461,Z2651,(R (R Z4964 u78 78) u91 91)⟩,⟨⟨(R u71 Z361 71),(R Z7508 u108 108),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1828,(R u121 Z2961 121),(R Z5486 u91 91)⟩,⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z2030,Z3501,Z6716⟩,⟨(R (R u84 Z1020 84) u116 116),Z2310,(R Z4307 u90 90),Z6892⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z7217 u28 28),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u96 (R u94 Z1644 94) 96),Z2678,(R (R Z5052 u78 78) u117 117)⟩,⟨⟨(R u65 Z424 65),(R (R Z7595 u28 28) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1869 u108 108) u116 116),(R (R Z3069 u91 91) u107 107),(R Z5586 u93 93)⟩,⟨(R u71 Z746 71),Z2077,Z3661,(R Z6754 u28 28)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R u43 Z2408 43),(R Z4376 u93 93),(R Z6922 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7039,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1182,Z2489,Z4584⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z7283 u108 108),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,Z1738,Z2857,(R (R Z5338 u90 90) u93 93)⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z7740 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,Z1957,Z3318,Z5745⟩,⟨(R u65 Z854 65),(R (R Z2186 u108 108) u122 122),(R Z4074 u78 78),(R Z6825 u108 108)⟩⟩,⟨⟨⟨Z35,(R Z7097 u28 28),Z35,Z35⟩,(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4716 u117 117)⟩,⟨⟨(R u71 Z332 71),(R Z7413 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1813 u107 107),(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z5406 u90 90)⟩,⟨⟨Z621,(R (R Z7828 u108 108) u116 116),Z621,Z621⟩,(R u7 Z1996 7),Z3385,Z5852⟩,⟨(R u84 Z997 84),(R u43 (R u12 Z2251 12) 43),(R Z4247 u86 86),(R Z6876 u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7176,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1553,(R Z2660 u116 116),(R Z4991 u78 78)⟩,⟨⟨(R u71 Z365 71),(R Z7522 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1832,(R u57 Z3020 57),(R (R Z5504 u91 91) u117 117)⟩,⟨(R u7 Z710 7),Z2047,Z3519,(R Z6727 u108 108)⟩,⟨Z1041,Z2332,(R Z4322 u91 91),Z6896⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7232,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1659,(R Z2689 u20 20),(R (R Z5220 u86 86) u91 91)⟩,⟨⟨(R u65 Z431 65),(R Z7641 u116 116),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1888,(R (R (R (R Z3118 u108 108) u116 116) u122 122) u128 128),Z5691⟩,⟨Z758,Z2081,Z3691,(R Z6762 u116 116)⟩,⟨(R u7 Z1137 7),Z2431,(R Z4396 u93 93),(R Z6957 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7050,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 (R u84 Z1213 84) 96),(R (R (R Z2506 u108 108) u110 110) u128 128),Z4642⟩,⟨⟨(R u71 Z319 71),Z7293,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1749,(R Z2872 u117 117),(R Z5371 u90 90)⟩,⟨⟨(R u12 Z550 12),(R Z7756 u28 28),(R u12 Z550 12),(R u12 Z550 12)⟩,(R Z1973 u118 118),Z3326,Z5766⟩,⟨Z882,(R u43 Z2194 43),(R (R Z4108 u78 78) u117 117),(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z7118 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1353,(R (R Z2610 u116 116) u122 122),Z4730⟩,⟨⟨(R u7 Z336 7),(R (R Z7451 u28 28) u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1817 u107 107),(R (R Z2928 u118 118) u128 128),(R Z5415 u90 90)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z7845 u108 108),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,(R u71 Z2012 71),Z3469,Z5860⟩,⟨(R u84 Z1002 84),Z2256,(R (R Z4260 u90 90) u93 93),Z6884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7191,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1605 u91 91) u93 93),(R Z2664 u116 116),(R Z5010 u78 78)⟩,⟨⟨(R u71 Z369 71),(R Z7578 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1836,(R u57 (R u43 Z3030 43) 57),(R Z5530 u93 93)⟩,⟨(R u7 Z720 7),Z2056,Z3547,(R Z6738 u28 28)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z2344 u110 110) u125 125),(R Z4342 u91 91),Z6900⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7241,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1689 65),(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z5270 u86 86)⟩,⟨⟨(R u12 Z453 12),(R Z7651 u28 28),(R u12 Z453 12),(R u12 Z453 12)⟩,(R Z1920 u117 117),Z3211,Z5699⟩,⟨(R Z782 u32 32),(R u57 Z2089 57),Z3818,(R Z6783 u28 28)⟩,⟨(R u7 Z1145 7),(R Z2448 u107 107),(R Z4412 u93 93),Z6979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z7064 u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u96 (R u84 Z1226 84) 96),(R u57 Z2518 57),Z4668⟩,⟨⟨(R u71 Z324 71),(R Z7322 u28 28),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1755,(R Z2877 u117 117),(R Z5390 u90 90)⟩,⟨⟨(R u12 Z557 12),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u12 Z557 12),(R u12 Z557 12)⟩,Z1977,Z3355,Z5773⟩,⟨(R u84 Z906 84),(R (R u43 Z2210 43) u171 171),(R (R Z4196 u86 86) u91 91),Z6858⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7135 u28 28) u116 116),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1363 u28 28) u155 155),Z2619,(R (R Z4945 u78 78) u90 90)⟩,⟨⟨(R u7 Z341 7),(R (R Z7484 u108 108) u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1824,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5452 u91 91)⟩,⟨Z654,(R u71 Z2019 71),Z3473,(R Z5869 u117 117)⟩,⟨(R u84 Z1010 84),(R u12 Z2261 12),(R Z4276 u90 90),Z6888⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7201,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u96 Z1637 96),Z2671,(R Z5034 u78 78)⟩,⟨⟨(R u65 Z415 65),(R Z7591 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1848,(R u57 (R u43 Z3034 43) 57),(R Z5570 u93 93)⟩,⟨(R u71 Z739 71),Z2068,Z3635,Z6748⟩,⟨Z1079,Z2401,(R Z4360 u91 91),Z6906⟩⟩,⟨⟨⟨Z261,(R Z7254 u28 28),Z261,Z261⟩,(R u65 Z1700 65),Z2826,(R Z5301 u86 86)⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z7688 u28 28),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,Z1924,Z3254,Z5710⟩,⟨Z811,(R u121 Z2119 121),Z3868,Z6792⟩,⟨(R u71 Z1163 71),(R Z2453 u107 107),Z4486,(R Z6990 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z7024,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u71 Z1172 71),(R (R (R Z2475 u46 46) u64 64) u176 176),Z4562⟩,⟨⟨Z270,Z7272,Z270,Z270⟩,Z1729,Z2836,(R (R Z5320 u90 90) u91 91)⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R Z7729 u108 108),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z3259 u125 125) u128 128),Z5740⟩,⟨(R u65 Z843 65),Z2171,(R (R Z4060 u78 78) u90 90),Z6818⟩⟩,⟨⟨⟨(R u65 Z32 65),Z7083,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1248 57),Z2576,Z4704⟩,⟨⟨(R u71 Z329 71),(R Z7361 u28 28),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1765,Z2897,(R Z5402 u90 90)⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z7823 u108 108),(R (R (R u12 Z572 12) u28 28) u140 140),(R (R (R u12 Z572 12) u28 28) u140 140)⟩,(R u7 Z1990 7),Z3380,Z5837⟩,⟨(R u84 Z944 84),(R u43 Z2247 43),(R (R Z4240 u86 86) u117 117),Z6866⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7158,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2652,(R (R Z4967 u78 78) u93 93)⟩,⟨⟨(R u71 Z362 71),(R Z7510 u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1829,(R u121 Z2962 121),(R Z5492 u91 91)⟩,⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z2041,Z3505,Z6717⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4310 u90 90),Z6893⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z7223 u108 108),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u96 (R u94 Z1646 94) 96),Z2680,(R Z5054 u78 78)⟩,⟨⟨(R u65 Z427 65),(R Z7596 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1870 u108 108) u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5661⟩,⟨(R u71 Z748 71),Z2078,Z3663,Z6757⟩,⟨Z1129,(R u43 Z2413 43),(R Z4380 u93 93),Z6934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z7041,(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1203 u20 20) u32 32),(R (R (R Z2501 u108 108) u110 110) u128 128),Z4588⟩,⟨⟨(R u7 Z314 7),(R Z7287 u108 108),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1740,Z2858,(R Z5353 u90 90)⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z7750 u28 28) u108 108),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,Z1963,Z3319,(R Z5748 u117 117)⟩,⟨(R u65 Z856 65),(R (R Z2187 u110 110) u122 122),(R Z4082 u78 78),(R Z6827 u116 116)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7107,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2596,(R Z4720 u117 117)⟩,⟨⟨(R u71 Z333 71),(R Z7434 u28 28),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1814,Z2914,(R Z5409 u90 90)⟩,⟨⟨Z638,(R Z7832 u116 116),Z638,Z638⟩,(R u7 Z1997 7),Z3388,Z5854⟩,⟨(R u84 Z998 84),(R u43 (R u12 Z2252 12) 43),(R Z4248 u86 86),(R Z6878 u108 108)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7178 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1566,(R Z2661 u116 116),(R Z4994 u78 78)⟩,⟨⟨(R u71 Z366 71),(R Z7530 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1833,(R u57 (R u43 Z3021 43) 57),(R (R Z5505 u91 91) u117 117)⟩,⟨(R u7 Z713 7),Z2052,Z3521,Z6731⟩,⟨Z1044,Z2334,(R Z4328 u91 91),(R Z6897 u108 108)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7234 u108 108),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u1 Z1663 1),(R Z2691 u20 20),(R (R Z5233 u86 86) u93 93)⟩,⟨⟨Z436,(R Z7643 u28 28),Z436,Z436⟩,Z1893,(R (R (R Z3119 u116 116) u122 122) u128 128),Z5693⟩,⟨Z762,Z2082,Z3696,Z6763⟩,⟨(R u7 Z1139 7),Z2435,(R Z4400 u93 93),(R Z6961 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7054,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z1215 84),Z2507,Z4644⟩,⟨⟨(R u71 Z320 71),Z7295,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1750,(R Z2873 u117 117),(R Z5375 u90 90)⟩,⟨⟨(R u12 Z551 12),(R Z7758 u28 28),(R u12 Z551 12),(R u12 Z551 12)⟩,(R (R Z1974 u110 110) u118 118),Z3351,(R Z5770 u117 117)⟩,⟨(R Z887 u20 20),(R u43 Z2196 43),(R Z4114 u78 78),(R (R Z6844 u28 28) u108 108)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7124 u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1355,(R (R Z2611 u118 118) u122 122),Z4732⟩,⟨⟨(R u7 Z337 7),(R Z7457 u108 108),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1818,(R (R Z2929 u116 116) u128 128),(R Z5417 u90 90)⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R Z7849 u108 108) u116 116),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,(R u71 Z2013 71),Z3470,(R Z5864 u117 117)⟩,⟨(R u84 Z1004 84),(R u12 Z2258 12),(R Z4266 u90 90),Z6885⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7192 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 (R u94 Z1633 94) 96),Z2667,(R Z5014 u78 78)⟩,⟨⟨(R u71 Z370 71),(R Z7588 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1837,(R u57 Z3031 57),(R Z5540 u93 93)⟩,⟨(R u7 Z723 7),Z2062,Z3550,Z6741⟩,⟨(R (R (R Z1073 u86 86) u93 93) u117 117),(R (R Z2345 u110 110) u125 125),(R Z4344 u91 91),Z6901⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7244 u108 108),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u65 Z1692 65),(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5275 u86 86)⟩,⟨⟨(R u12 Z456 12),Z7654,(R u12 Z456 12),(R u12 Z456 12)⟩,(R Z1921 u117 117),(R (R (R Z3232 u61 61) u64 64) u191 191),Z5700⟩,⟨(R u96 Z794 96),(R u57 (R u43 Z2095 43) 57),Z3823,Z6786⟩,⟨(R u7 Z1146 7),(R Z2449 u107 107),(R Z4415 u93 93),(R Z6980 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z7065,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u84 Z1227 84),(R u121 Z2535 121),Z4672⟩,⟨⟨(R u71 Z325 71),(R Z7333 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1756,Z2878,(R Z5395 u90 90)⟩,⟨⟨(R u12 Z559 12),(R Z7808 u108 108),(R u12 Z559 12),(R u12 Z559 12)⟩,(R u7 Z1981 7),Z3359,Z5777⟩,⟨(R (R Z915 u86 86) u90 90),(R (R u43 Z2212 43) u171 171),(R (R Z4200 u86 86) u93 93),(R Z6859 u108 108)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7136 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1364 u28 28) u155 155),Z2620,(R (R Z4949 u78 78) u90 90)⟩,⟨⟨(R u7 Z342 7),(R Z7485 u108 108),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1825,(R u121 Z2955 121),(R Z5462 u91 91)⟩,⟨Z657,(R u71 Z2021 71),Z3489,(R Z5871 u117 117)⟩,⟨(R u84 Z1013 84),(R u12 Z2262 12),(R Z4284 u90 90),Z6889⟩⟩,⟨⟨⟨Z141,Z7203,Z141,Z141⟩,(R u96 Z1638 96),Z2672,(R Z5040 u78 78)⟩,⟨⟨(R u65 Z418 65),(R Z7592 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1851,(R u121 Z3045 121),(R Z5575 u93 93)⟩,⟨(R u71 Z740 71),Z2070,Z3641,Z6749⟩,⟨Z1082,(R u43 Z2402 43),(R Z4362 u91 91),(R Z6913 u108 108)⟩⟩,⟨⟨⟨Z264,(R (R Z7255 u28 28) u116 116),Z264,Z264⟩,(R u65 Z1703 65),Z2827,(R Z5305 u86 86)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z7692 u28 28),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,Z1925,Z3255,Z5715⟩,⟨(R u1 Z814 1),Z2136,(R Z3914 u91 91),Z6794⟩,⟨(R u71 Z1165 71),Z2454,Z4506,(R Z6992 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14089 ok14089)
