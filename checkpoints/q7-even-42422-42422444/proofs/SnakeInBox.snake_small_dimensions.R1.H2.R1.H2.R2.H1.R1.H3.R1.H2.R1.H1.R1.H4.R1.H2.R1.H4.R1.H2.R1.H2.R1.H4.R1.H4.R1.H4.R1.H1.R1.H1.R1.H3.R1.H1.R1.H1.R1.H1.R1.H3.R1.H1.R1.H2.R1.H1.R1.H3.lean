import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28290 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1106006) (lf 57349) (lf 57349)) (node (lf 10773348923200854310916) (lf 8634031089679745056822) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99739700883462732043010058) (lf 5903624713299868942348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1040503) (lf 8781587021274110623786) (lf 1040503) (lf 1040503))) (node (node (lf 1155211) (lf 1116992771199516696) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 704576) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360086160) (lf 7674737324360576057356) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3178773)) (node (node (lf 5570207763) (lf 1116978477548437532) (lf 5570207763) (lf 5570207763)) (node (lf 135802505339063) (lf 139652204838996) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410684874907) (lf 8191102048734865047574) (lf 120410684874907) (lf 120410684874907)) (lf 3309935)) (node (node (lf 837755303000948874) (lf 139649520484396) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1663171) (lf 6124985639985762959368) (lf 1663171) (lf 1663171)) (node (lf 131407411962059) (lf 891800694129475616) (lf 131407411962059) (lf 131407411962059)) (lf 954862086377865268))) (node (node (node (lf 1597573) (lf 15704342539) (lf 1597573) (lf 1597573)) (node (lf 101166882275464) (lf 9371972910223507357750) (lf 101166882275464) (lf 101166882275464)) (node (lf 1679437) (lf 7010438364923710062604) (lf 1679437) (lf 1679437)) (node (lf 16712130745) (lf 1071961177267748926) (lf 16712130745) (lf 16712130745))) (node (node (lf 112711552966797) (lf 1080973869248479256) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 1117024657037197376) (lf 62126769446957) (lf 62126769446957)) (node (lf 5906276434) (lf 675621314945531924) (lf 5906276434) (lf 5906276434)) (lf 3178785)) (node (node (lf 46731190542357) (lf 1116978477548617756) (lf 46731190542357) (lf 46731190542357)) (node (lf 136901614297269) (lf 17046683734) (lf 136901614297269) (lf 136901614297269)) (node (lf 139652943790286) (lf 7969930271034297679894) (lf 139652943790286) (lf 139652943790286)) (lf 116557561364504)) (node (node (lf 86322065875085) (lf 1080962874132135988) (lf 86322065875085) (lf 86322065875085)) (node (lf 13758963845) (lf 6272586614173472079880) (lf 13758963845) (lf 13758963845)) (node (lf 69826438324303) (lf 104460584468516) (lf 69826438324303) (lf 69826438324303)) (lf 1116992772475125814))) (node (node (node (lf 1409392645) (lf 1144039658134208523) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 112162668904506) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 7305631306099873546252) (lf 6375989323) (lf 6375989323)) (node (lf 140204310257855) (lf 1071975470918910040) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695889) (lf 15704342552) (lf 1695889) (lf 1695889)) (node (lf 3557187603) (lf 139651399532616) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 720657311219318804) (lf 52232641372183) (lf 52232641372183)) (lf 3244337)) (node (node (lf 954862087049461892) (lf 819749694476828716) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 104466155454618) (lf 9150666044325327929434) (lf 104466155454618) (lf 104466155454618)) (node (lf 57181383442468) (lf 909828290133966874) (lf 57181383442468) (lf 57181383442468)) (lf 837755301926486044)) (node (node (lf 6375858207) (lf 1080962874132316212) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 7010510420318724866056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856913489) (lf 999900283486847014) (lf 62129856913489) (lf 62129856913489)) (lf 112159514787904))) (node (node (node (lf 1368199) (lf 900814488306286616) (lf 1368199) (lf 1368199)) (node (lf 24741830492172) (lf 9150611983537613340730) (lf 24741830492172) (lf 24741830492172)) (node (lf 1712209) (lf 828759097855049740) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 972881980096708670) (lf 3227913) (lf 3227913))) (node (node (lf 5436088337) (lf 7379508363183486566428) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740181) (lf 125358016593996) (lf 101716973740181) (lf 101716973740181)) (node (lf 136354006204616) (lf 972858890352525332) (lf 136354006204616) (lf 136354006204616)) (lf 3211601)) (node (node (lf 48930482233367) (lf 109962706092076) (lf 48930482233367) (lf 48930482233367)) (node (lf 96114251522628260181950494) (lf 9372026978707803340900) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 8121098345) (lf 7305676353091263610912) (lf 8121098345) (lf 8121098345)) (lf 94567328645164)) (node (node (lf 2885984291) (lf 8412553067204515938358) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 1071957875511640072) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 828759099868315690) (lf 811091) (lf 811091)) (lf 13422911560)))) (node (node (node (node (lf 548869) (lf 136348770959446) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 1026920777310191670) (lf 11745419427) (lf 11745419427)) (node (lf 129206509478091) (lf 6493920523659648335884) (lf 129206509478091) (lf 129206509478091)) (node (lf 974903) (lf 972878686393663536) (lf 974903) (lf 974903))) (node (node (lf 1155085) (lf 1116994970222805016) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 14630469696) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 7969903243938975268876) (lf 6107603027) (lf 6107603027)) (lf 3162391)) (node (node (lf 12013707411) (lf 8855337961075482624028) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 8855491114249139077204) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410617757850) (lf 891813891356016662) (lf 120410617757850) (lf 120410617757850)) (lf 136348770959367)) (node (node (lf 981886983751221386) (lf 9372062976718496792620) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 14161600707) (lf 8191020976244990836744) (lf 14161600707) (lf 14161600707)) (node (lf 130857656139978) (lf 972865487422292000) (lf 130857656139978) (lf 130857656139978)) (lf 1026919677798285323))) (node (node (node (lf 1597575) (lf 16107266160) (lf 1597575) (lf 1597575)) (node (lf 58826892337187) (lf 900822184887844922) (lf 58826892337187) (lf 58826892337187)) (node (lf 5369339916) (lf 5903651734897633214476) (lf 5369339916) (lf 5369339916)) (node (lf 69826975227999) (lf 999907981276201030) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 7527046286980775231620) (lf 1026937269984591896) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124835161333678096) (lf 9150539933640156676168) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5906276372) (lf 7010456383720266088468) (lf 5906276372) (lf 5906276372)) (lf 3326241)) (node (node (lf 83417800140907063963435012) (lf 131951865233436) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 1117024657037197398) (lf 1531963) (lf 1531963)) (node (lf 876643) (lf 1071939182069088278) (lf 876643) (lf 876643)) (lf 196619)) (node (node (lf 87971467575436) (lf 8855337974269622157364) (lf 87971467575436) (lf 87971467575436)) (node (lf 15369674957) (lf 828750301493461000) (lf 15369674957) (lf 15369674957)) (node (lf 140203907735787) (lf 118754235842596) (lf 140203907735787) (lf 140203907735787)) (lf 918836587893719098))) (node (node (node (lf 10000343173) (lf 1144042956669141003) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 9371900854828492554298) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 972854491231846412) (lf 7449862223) (lf 7449862223)) (node (lf 2089201) (lf 7453376422963449479230) (lf 2089201) (lf 2089201))) (node (node (lf 1695879) (lf 1053967664244621336) (lf 1695879) (lf 1695879)) (node (lf 12148170915) (lf 9150639012831959007304) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882133) (lf 828755799856988180) (lf 66526426882133) (lf 66526426882133)) (lf 3277119)) (node (node (lf 47830836387863) (lf 9371765739143089799212) (lf 47830836387863) (lf 47830836387863)) (node (lf 1564735) (lf 136354743648356) (lf 1564735) (lf 1564735)) (node (lf 7047241799) (lf 7969849208440028119066) (lf 7047241799) (lf 7047241799)) (lf 954848892238331932)) (node (node (lf 35736342732817) (lf 125356405981236) (lf 35736342732817) (lf 35736342732817)) (node (lf 113263121064070) (lf 7305676339897124077576) (lf 113263121064070) (lf 113263121064070)) (node (lf 62129789796432) (lf 7453340380972290916390) (lf 62129789796432) (lf 62129789796432)) (lf 524299))) (node (node (node (lf 79791760533807327459983364) (lf 819754091852234776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96768634470540) (lf 9372062984415078187066) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396716465226540220432) (lf 8781442889593360089100) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3178765) (lf 7969930297422576746566) (lf 3178765) (lf 3178765))) (node (node (lf 11879456909) (lf 6863008536317934354460) (lf 11879456909) (lf 11879456909)) (node (lf 12148162708) (lf 139651667968076) (lf 12148162708) (lf 12148162708)) (node (lf 16644776136) (lf 8191048005539336503318) (lf 16644776136) (lf 16644776136)) (lf 3178841)) (node (node (lf 48929945329673) (lf 9150503889449974857772) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015844192430) (lf 9372063014101892137072) (lf 105015844192430) (lf 105015844192430)) (node (lf 62129454227529) (lf 8781442900588476366880) (lf 62129454227529) (lf 62129454227529)) (lf 11543830572)) (node (node (lf 11476983971) (lf 100061330014262) (lf 11476983971) (lf 11476983971)) (node (lf 13490512009) (lf 855758702970912776) (lf 13490512009) (lf 13490512009)) (node (lf 2023651) (lf 8781442906086034505770) (lf 2023651) (lf 2023651)) (lf 1144024265575612488)))) (node (node (node (node (lf 286739) (lf 14630871130) (lf 286739) (lf 286739)) (node (lf 12416589991) (lf 125356540198966) (lf 12416589991) (lf 12416589991)) (node (lf 129206509461699) (lf 7453151215494289850380) (lf 129206509461699) (lf 129206509461699)) (node (lf 17114783927) (lf 8781541988576371720240) (lf 17114783927) (lf 17114783927))) (node (node (lf 81000834017446539126980612) (lf 524312) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 16107044928) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 972854492306014220) (lf 14698586323) (lf 14698586323)) (lf 3293463)) (node (node (lf 14161207443) (lf 116558702215196) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9372026969911710318676) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913148743045081579550) (lf 101165136936982) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 100064618266648)) (node (node (lf 15944730714125) (lf 102266661453876) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758963907) (lf 828744803935240200) (lf 13758963907) (lf 13758963907)) (node (lf 1957999) (lf 101166478606372) (lf 1957999) (lf 1957999)) (lf 1116991672963498036))) (node (node (node (lf 1335443) (lf 16644137080) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 1026922976333267002) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432077) (lf 7305604284502109274124) (lf 14027432077) (lf 14027432077)) (node (lf 69826907979838) (lf 972888582535184458) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 253963) (lf 704536) (lf 253963) (lf 253963)) (node (lf 11879686289) (lf 1080973869248593992) (lf 11879686289) (lf 11879686289)) (node (lf 14564368533) (lf 6125039689778361270292) (lf 14564368533) (lf 14564368533)) (lf 3227943)) (node (node (lf 117110136283283) (lf 9150638988642703196188) (lf 117110136283283) (lf 117110136283283)) (node (lf 34088820293658) (lf 131956025983066) (lf 34088820293658) (lf 34088820293658)) (node (lf 15369789635) (lf 7305631313796454940698) (lf 15369789635) (lf 15369789635)) (lf 136348502523928)) (node (node (lf 2214846487) (lf 8633995059783214399540) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964864194) (lf 8191075019440519381000) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 140203773485231) (lf 8781415882289246978086) (lf 140203773485231) (lf 140203773485231)) (lf 12483387450))) (node (node (node (lf 1220741) (lf 1144050654123114616) (lf 1220741) (lf 1220741)) (node (lf 8633913991695749628042) (lf 1144016568389910586) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 8191102043237306908684) (lf 16040730831) (lf 16040730831)) (node (lf 3187075) (lf 891817186803892286) (lf 3187075) (lf 3187075))) (node (node (lf 1140957193) (lf 1080992560946429976) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 9372062992111659581512) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 936849887495585812) (lf 66526426882073) (lf 66526426882073)) (lf 3227975)) (node (node (lf 84023517546408279781031942) (lf 9371783753541599313964) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 139653681234026) (lf 69823350956091) (lf 69823350956091)) (node (lf 7047012391) (lf 8191327230915257237530) (lf 7047012391) (lf 7047012391)) (lf 10469212171)) (node (node (lf 10625612834976808763408) (lf 139650057355316) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57729796874311) (lf 8781415865796572561416) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175194321) (lf 7969885243834116915238) (lf 16175194321) (lf 16175194321)) (lf 131950724382784))) (node (node (node (lf 13490004101) (lf 1080962874132037656) (lf 13490004101) (lf 13490004101)) (node (lf 1433647) (lf 1117002666804314176) (lf 1433647) (lf 1433647)) (node (lf 132505178595529) (lf 101164465848332) (lf 132505178595529) (lf 132505178595529)) (node (lf 3293453) (lf 972886378143219782) (lf 3293453) (lf 3293453))) (node (node (lf 14026940553) (lf 9371765730346996776988) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 14227783764) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033349713947) (lf 7305631311597431685142) (lf 50033349713947) (lf 50033349713947)) (lf 3162463)) (node (node (lf 85231410240267290920763402) (lf 11543429164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1144019321196298414) (lf 5903588682303826657288) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1925227) (lf 972878685319921696) (lf 1925227) (lf 1925227)) (lf 1080958477897957420)) (node (node (lf 15235113123) (lf 900819986804178998) (lf 15235113123) (lf 15235113123)) (node (lf 14027399305) (lf 891787499989942280) (lf 14027399305) (lf 14027399305)) (node (lf 1859763) (lf 7305766430581369323562) (lf 1859763) (lf 1859763)) (lf 13691347020)))) (node (node (node (node (lf 1106053) (lf 15301640199) (lf 1106053) (lf 1106053)) (node (lf 101166882275464) (lf 139650191573046) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634004080183119200394) (lf 666609717644263436) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121139304) (lf 936853188446388286) (lf 8121139304) (lf 8121139304))) (node (node (lf 112711552868493) (lf 954873077803057176) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1080989262411497536) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 828744804740546580) (lf 14698569875) (lf 14698569875)) (lf 3244315)) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 15301640278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967062734) (lf 855766399552307222) (lf 14967062734) (lf 14967062734)) (lf 9328656408)) (node (node (lf 15944663597068) (lf 900818886352961588) (lf 15944663597068) (lf 15944663597068)) (node (lf 15369609411) (lf 7969669054559328321544) (lf 15369609411) (lf 15369609411)) (node (lf 62129856929839) (lf 855780690384781348) (lf 62129856929839) (lf 62129856929839)) (lf 954863185621057590))) (node (node (node (lf 1089541) (lf 17046790270) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 109963645616186) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436465223) (lf 8781343810401557757964) (lf 5436465223) (lf 5436465223)) (node (lf 17114718399) (lf 114361558171728) (lf 17114718399) (lf 17114718399))) (node (node (lf 81605370723245044590002182) (lf 139646433148952) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1080961229026328720) (lf 125357748158536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775720983) (lf 7305631310497920057364) (lf 52232775720983) (lf 52232775720983)) (lf 3244331)) (node (node (lf 117110136283269) (lf 7379508371979579588652) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 9150612001129799385178) (lf 105015911276699) (lf 105015911276699)) (node (lf 1053967672365564066) (lf 7010510430214329516058) (lf 1053967672365564066) (lf 1053967672365564066)) (lf 139647305891864)) (node (node (lf 4228112411) (lf 8855392017465150701620) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964814980) (lf 792708304429416456) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 9372026984762365821102) (lf 891813892429758502) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1116994971498381370))) (node (node (node (lf 319495) (lf 10469212184) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 131953878499386) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 7453250294686092181516) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 8781560010671462629438) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 1144046255204073496) (lf 2214731785) (lf 2214731785)) (node (lf 29140480991253) (lf 13690912844) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426767385) (lf 1071957876316946452) (lf 66526426767385) (lf 66526426767385)) (lf 3244363)) (node (node (lf 18143619768341) (lf 1026915279751872556) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956063) (lf 8855491123045232099428) (lf 69823350956063) (lf 69823350956063)) (node (lf 531485236149370918) (lf 7305658338692754096160) (lf 531485236149370918) (lf 531485236149370918)) (lf 1080949681804935196)) (node (node (lf 10805805200) (lf 9372062981116543303732) (lf 10805805200) (lf 10805805200)) (node (lf 57729259986953) (lf 936849886690279432) (lf 57729259986953) (lf 57729259986953)) (node (lf 132507124760752) (lf 8191327237512327004198) (lf 132507124760752) (lf 132507124760752)) (lf 109960491614280))) (node (node (node (lf 106507) (lf 954863182198259736) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 14227767360) (lf 7449485359) (lf 7449485359)) (node (lf 132505178546321) (lf 7969849200743446724620) (lf 132505178546321) (lf 132505178546321)) (node (lf 3244303) (lf 999913473465630800) (lf 3244303) (lf 3244303))) (node (node (lf 7674638256168252833928) (lf 9371783744745506291740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 531454995955236886) (lf 125358553464916) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 50033282596890) (lf 720658410730946582) (lf 50033282596890) (lf 50033282596890)) (lf 3342687)) (node (node (lf 102814874558611) (lf 125355869110316) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362584096) (lf 6493884492663606050824) (lf 4362584096) (lf 4362584096)) (node (lf 60480320978986) (lf 7969849211738563002400) (lf 60480320978986) (lf 60480320978986)) (lf 98965375156276)) (node (node (lf 29140078338053) (lf 112162400469046) (lf 29140078338053) (lf 29140078338053)) (node (lf 50033081294923) (lf 972852293282758664) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523817079) (lf 7674737340853250474026) (lf 8523817079) (lf 8523817079)) (lf 14228185172))))) (node (node (node (node (node (lf 90117) (lf 704523) (lf 90117) (lf 90117)) (node (lf 1368103) (lf 9150539923744552026166) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385788735498) (lf 666609713080860684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8523800663) (lf 8191327239711350259754) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 1144014369366392856) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 125351037157440) (lf 7449468967) (lf 7449468967)) (node (lf 1080978823225868432) (lf 8191246158425383026700) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 3195157)) (node (node (lf 1812127763) (lf 1144000075715313692) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 8634103163766457532500) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244874) (lf 747680008495218710) (lf 122060489244874) (lf 122060489244874)) (lf 3252619)) (node (node (lf 981870491076804746) (lf 8855464070661142249516) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1728707) (lf 828743704423596040) (lf 1728707) (lf 1728707)) (node (lf 131407411962027) (lf 936836690403262496) (lf 131407411962027) (lf 131407411962027)) (lf 981883684142137396))) (node (node (node (lf 1138823) (lf 15704612970) (lf 1138823) (lf 1138823)) (node (lf 12349472904) (lf 9150639002936354357302) (lf 12349472904) (lf 12349472904)) (node (lf 44535388921869) (lf 7305586270103599759372) (lf 44535388921869) (lf 44535388921869)) (node (lf 16711884985) (lf 909835988728627270) (lf 16711884985) (lf 16711884985))) (node (node (lf 6346382602072256233604) (lf 1117002666804314136) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446929) (lf 1144050653250650176) (lf 62126769446929) (lf 62126769446929)) (node (lf 48384216547348) (lf 5903651739295679725588) (lf 48384216547348) (lf 48384216547348)) (lf 3211553)) (node (node (lf 46732801155093) (lf 119857237147676) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 1080989262411497558) (lf 16711622839) (lf 16711622839)) (node (lf 1859683) (lf 936831192845123606) (lf 1859683) (lf 1859683)) (lf 9060401176)) (node (node (lf 88521223348365) (lf 1116991671687970868) (lf 88521223348365) (lf 88521223348365)) (node (lf 15369674953) (lf 828747002958528520) (lf 15369674953) (lf 15369674953)) (node (lf 8523735119) (lf 936857579513495588) (lf 8523735119) (lf 8523735119)) (lf 1144014370239397942))) (node (node (node (lf 2483134469) (lf 1144039659006836836) (lf 2483134469) (lf 2483134469)) (node (lf 129204361715875) (lf 9150503897146556252218) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731147) (lf 7453205258689818394636) (lf 7449731147) (lf 7449731147)) (node (lf 140203773386943) (lf 122058139566174) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1433739) (lf 16107044888) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 8855464086054305038408) (lf 3959873587) (lf 3959873587)) (node (lf 4353854988144777773078) (lf 101165002162196) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3260721)) (node (node (lf 7822230220957683957892) (lf 100067101294636) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 104466155389082) (lf 9372063002007264231514) (lf 104466155389082) (lf 104466155389082)) (node (lf 6778798116) (lf 936849887898239002) (lf 6778798116) (lf 6778798116)) (lf 85771235622940)) (node (node (lf 1318945) (lf 1116991671688151092) (lf 1318945) (lf 1318945)) (node (lf 927851487757353094) (lf 8191102041038283653128) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856913457) (lf 101166210678822) (lf 62129856913457) (lf 62129856913457)) (lf 5771886603))) (node (node (node (lf 1630343) (lf 11543085080) (lf 1630343) (lf 1630343)) (node (lf 26391299260428) (lf 9371972912422530613306) (lf 26391299260428) (lf 26391299260428)) (node (lf 62127843418185) (lf 7010555458514021908492) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260681) (lf 8781623061066245931070) (lf 3260681) (lf 3260681))) (node (node (lf 5436219409) (lf 8855247889082935050268) (lf 5436219409) (lf 5436219409)) (node (lf 12349513906) (lf 128656551526476) (lf 12349513906) (lf 12349513906)) (node (lf 14564360392) (lf 1071938082557460500) (lf 14564360392) (lf 14564360392)) (lf 3244369)) (node (node (lf 48929945346057) (lf 9150485875051465343020) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911309487) (lf 9372063007504822370404) (lf 105015911309487) (lf 105015911309487)) (node (lf 7584161865) (lf 828759099197227040) (lf 7584161865) (lf 7584161865)) (lf 900814488306286599)) (node (node (lf 2886000675) (lf 9150422830154240180278) (lf 2886000675) (lf 2886000675)) (node (lf 468422745127460934) (lf 7305766411889671651336) (lf 468422745127460934) (lf 468422745127460934)) (node (lf 811059) (lf 7010555475006696325162) (lf 811059) (lf 811059)) (lf 1026930675263766600)))) (node (node (node (node (lf 155659) (lf 139646433148939) (lf 155659) (lf 155659)) (node (lf 12282290339) (lf 1116992771199778870) (lf 12282290339) (lf 12282290339)) (node (lf 120410282221763) (lf 828743704692031500) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986667575) (lf 101166881767472) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217805837) (lf 1144016568389681176) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 1117012562409111616) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 8191264172823892541452) (lf 5704933443) (lf 5704933443)) (lf 3211543)) (node (node (lf 14161191059) (lf 9150485866255372320796) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 9150639019429028773972) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 936849887629803542) (lf 1826911) (lf 1826911)) (lf 85771235328024)) (node (node (lf 1286173) (lf 7822239241346715402292) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 666607518621007880) (lf 15235342531) (lf 15235342531)) (node (lf 130857656139946) (lf 1071944679627227168) (lf 130857656139946) (lf 130857656139946)) (lf 1026919680415924276))) (node (node (node (lf 1204363) (lf 16643981319) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 954865381221597242) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432139) (lf 6272586616372495335436) (lf 14027432139) (lf 14027432139)) (node (lf 69826438225983) (lf 108864000032838) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 139275) (lf 1080980466318344216) (lf 139275) (lf 139275)) (node (lf 11879702701) (lf 13422477384) (lf 11879702701) (lf 11879702701)) (node (lf 14564368595) (lf 7305604288900155785236) (lf 14564368595) (lf 14564368595)) (lf 3195173)) (node (node (lf 83418980732527781374738436) (lf 136349911810076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638576050203) (lf 1144050653250650198) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459523) (lf 6272613645666841002010) (lf 7181459523) (lf 7181459523)) (lf 1138712)) (node (node (lf 86321998758028) (lf 9150485879449511854132) (lf 86321998758028) (lf 86321998758028)) (node (lf 14295867525) (lf 7010483398720960593928) (lf 14295867525) (lf 14295867525)) (node (lf 132507192090831) (lf 828755801064947750) (lf 132507192090831) (lf 132507192090831)) (lf 954865384912748602))) (node (node (node (lf 1122437) (lf 1144042957541720170) (lf 1122437) (lf 1122437)) (node (lf 8633859947400709554314) (lf 12482953274) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 828753600296828940) (lf 14027448523) (lf 14027448523)) (node (lf 2040049) (lf 7674737351848366751806) (lf 2040049) (lf 2040049))) (node (node (lf 1695919) (lf 1080989262411497496) (lf 1695919) (lf 1695919)) (node (lf 12148170899) (lf 9371999941716876279880) (lf 12148170899) (lf 12148170899)) (node (lf 48934106603545) (lf 828759098391920660) (lf 48934106603545) (lf 48934106603545)) (lf 3309887)) (node (node (lf 47832447000599) (lf 837764092986343468) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 139653278580836) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449944135) (lf 8191210137324945391642) (lf 7449944135) (lf 7449944135)) (lf 85771235803164)) (node (node (lf 87045020344130017658339344) (lf 128654940913716) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 113263053914246) (lf 7453250292487068925960) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129789796400) (lf 855775195645329446) (lf 62129789796400) (lf 62129789796400)) (lf 1138752))) (node (node (node (lf 9740205138888510980100) (lf 900818886352863256) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768634470540) (lf 109956934729792) (lf 96768634470540) (lf 96768634470540)) (node (lf 12396716465226540187664) (lf 936849886958714892) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3195149) (lf 8191291226307494019142) (lf 3195149) (lf 3195149))) (node (node (lf 14026940557) (lf 819740898383806492) (lf 14026940557) (lf 14026940557)) (node (lf 12349513876) (lf 9150639015030982262860) (lf 12349513876) (lf 12349513876)) (node (lf 136354006204616) (lf 6125039690877872898070) (lf 136354006204616) (lf 136354006204616)) (lf 3227993)) (node (node (lf 48930482233353) (lf 116559775957036) (lf 48930482233353) (lf 48930482233353)) (node (lf 139650796044470) (lf 5460866824533992112136) (lf 139650796044470) (lf 139650796044470)) (node (lf 66527500738633) (lf 855785095008075808) (lf 66527500738633) (lf 66527500738633)) (lf 11543085067)) (node (node (lf 12013854883) (lf 12214337590) (lf 12013854883) (lf 12013854883)) (node (lf 119311039013063) (lf 7674737322161552801800) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023635) (lf 891813892698193962) (lf 2023635) (lf 2023635)) (lf 981896878281670732)))) (node (node (node (node (lf 548883) (lf 1026940571136852058) (lf 548883) (lf 548883)) (node (lf 11879637129) (lf 128655075131446) (lf 11879637129) (lf 11879637129)) (node (lf 129207314800843) (lf 7674512144379207122956) (lf 129207314800843) (lf 129207314800843)) (node (lf 139654621749430) (lf 8781560002974881234992) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 112709673787525) (lf 131948912050200) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 16643981376) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 8781650055176219508748) (lf 14295916739) (lf 14295916739)) (lf 3326231)) (node (node (lf 12013756563) (lf 8412670146501176623132) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 9372062998708729348180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12913288357382577569822) (lf 7305766419586253045782) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 100064886702104)) (node (node (lf 18143888187405) (lf 8412553066105004310580) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295834819) (lf 7010438362724686807048) (lf 14295834819) (lf 14295834819)) (node (lf 7584211051) (lf 855777391849848868) (lf 7584211051) (lf 7584211051)) (lf 837769595577647158))) (node (node (node (lf 1597587) (lf 17046683655) (lf 1597587) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 1116994970222854202) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114362968260748) (lf 7453178237092054122508) (lf 114362968260748) (lf 114362968260748)) (node (lf 572022031244836926) (lf 111063023288394) (lf 572022031244836926) (lf 572022031244836926))) (node (node (lf 385055) (lf 125351037157400) (lf 385055) (lf 385055)) (node (lf 16174686381) (lf 1117002666804428872) (lf 16174686381) (lf 16174686381)) (node (lf 118761551708308) (lf 6272613642368306118676) (lf 118761551708308) (lf 118761551708308)) (lf 3309863)) (node (node (lf 99516339626117) (lf 9371999917527620468764) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088820228122) (lf 136354072559706) (lf 34088820228122) (lf 34088820228122)) (node (lf 15369789603) (lf 7453205266386399789082) (lf 15369789603) (lf 15369789603)) (lf 136348770959384)) (node (node (lf 4228128799) (lf 116560312827956) (lf 4228128799) (lf 4228128799)) (node (lf 954875284611940484) (lf 720650714149552136) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 1144046262788374734) (lf 828759099599880230) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 1026922978950807610))) (node (node (node (lf 1105927) (lf 819740897712504856) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8855419042361449857082) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 828755799320117260) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 8781541996272953114686) (lf 3195139) (lf 3195139))) (node (node (lf 2214731789) (lf 1117021358502264856) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 116561923440716) (lf 12550824099) (lf 12550824099)) (node (lf 66526426865737) (lf 972878684514615316) (lf 66526426865737) (lf 66526426865737)) (lf 3260743)) (node (node (lf 100065692762246) (lf 900814488306450476) (lf 100065692762246) (lf 100065692762246)) (node (lf 35738356211759) (lf 136355548954736) (lf 35738356211759) (lf 35738356211759)) (node (lf 7986864199) (lf 101165807468576) (lf 7986864199) (lf 7986864199)) (lf 10470121500)) (node (node (lf 10805805200) (lf 8634103146174271488052) (lf 10805805200) (lf 10805805200)) (node (lf 44535120453641) (lf 855785093397463048) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194289) (lf 8191246172719034187814) (lf 16175194289) (lf 16175194289)) (lf 136348770959424))) (node (node (node (lf 13490069641) (lf 1116991671687872536) (lf 13490069641) (lf 13490069641)) (node (lf 3288719403) (lf 1144024264971190336) (lf 3288719403) (lf 3288719403)) (node (lf 132505178579145) (lf 1071957875780075532) (lf 132505178579145) (lf 132505178579145)) (node (lf 3326221) (lf 999907975907491910) (lf 3326221) (lf 3326221))) (node (node (lf 11879587985) (lf 837755296893321244) (lf 11879587985) (lf 11879587985)) (node (lf 65425170161703) (lf 1117009263874195540) (lf 65425170161703) (lf 65425170161703)) (node (lf 51683154083914) (lf 7453205264187376533526) (lf 51683154083914) (lf 51683154083914)) (lf 3211615)) (node (node (lf 85232590831888008332066826) (lf 1116987273641639980) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 630578717038575624) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 999900283084193824) (lf 61030076604459) (lf 61030076604459)) (lf 1116987274916986924)) (node (node (lf 1017911383730471075) (lf 109963377180726) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 14564270217) (lf 7969930263337716285448) (lf 14564270217) (lf 14564270217)) (node (lf 1728691) (lf 855777394668585002) (lf 1728691) (lf 1728691)) (lf 1053954472319729740)))) (node (node (node (node (lf 1138821) (lf 15301927012) (lf 1138821) (lf 1138821)) (node (lf 12349472934) (lf 8634103147273783115830) (lf 12349472934) (lf 12349472934)) (node (lf 8634058124478226456714) (lf 8781316788803793485836) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121139288) (lf 972881985465417790) (lf 8121139288) (lf 8121139288))) (node (node (lf 95118293049477) (lf 13422362648) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1117018059967332416) (lf 1450033) (lf 1450033)) (node (lf 981901281160872082) (lf 7010438369321756573716) (lf 981901281160872082) (lf 981901281160872082)) (lf 3277083)) (node (node (lf 29139004465171) (lf 9371900838335818137628) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651826838) (lf 15704342614) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17047478490) (lf 7674737329858134196246) (lf 17047478490) (lf 17047478490)) (lf 109960223064088)) (node (node (lf 17594132365324) (lf 954862082686713908) (lf 17594132365324) (lf 17594132365324)) (node (lf 15369674947) (lf 8191029983444245594120) (lf 15369674947) (lf 15369674947)) (node (lf 8523751535) (lf 972874282441244708) (lf 8523751535) (lf 8523751535)) (lf 954863185889493046))) (node (node (node (lf 872488965) (lf 1053967666459263076) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 8633977048683239768122) (lf 129204361732267) (lf 129204361732267)) (node (lf 6376005711) (lf 6272613637970259607564) (lf 6376005711) (lf 6376005711)) (node (lf 17114587327) (lf 1071971072872398928) (lf 17114587327) (lf 17114587327))) (node (node (lf 1187979) (lf 14630469656) (lf 1187979) (lf 1187979)) (node (lf 1466419) (lf 128656283091016) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 7453205263087864905748) (lf 48934106488855) (lf 48934106488855)) (lf 3309867)) (node (node (lf 810733704834072708) (lf 98967589650476) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015911211163) (lf 9371972930014716657754) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876069) (lf 8781415875692177211418) (lf 1876069) (lf 1876069)) (lf 774704907143184412)) (node (node (lf 6375596059) (lf 9150539922645040398388) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276964864132) (lf 891787497707962376) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 1144046262788145326) (lf 909828290939273254) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 1144016569262653498))) (node (node (node (lf 581639) (lf 1080949679992307736) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 136351925076026) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714439) (lf 7969759128750899150860) (lf 16040714439) (lf 16040714439)) (node (lf 3350935) (lf 7969930293024530235454) (lf 3350935) (lf 3350935))) (node (node (lf 3288473609) (lf 9150359765465805717532) (lf 3288473609) (lf 3288473609)) (node (lf 3557179428) (lf 1117004865827684428) (lf 3557179428) (lf 3557179428)) (node (lf 12691760790363645214744) (lf 7674737328758622568468) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260747)) (node (node (lf 13745439023113) (lf 1116987273641459756) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216705591) (lf 9150639028225121796196) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584161893) (lf 8191102054232423186464) (lf 7584161893) (lf 7584161893)) (lf 1116978478823964700)) (node (node (lf 1319056) (lf 7379535399074901999670) (lf 1319056) (lf 1319056)) (node (lf 57730333810761) (lf 972878683709308936) (lf 57730333810761) (lf 57730333810761)) (node (lf 974947) (lf 972868785957175334) (lf 974947) (lf 974947)) (lf 981894678989979720))) (node (node (node (lf 221195) (lf 12214255640) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1026937269984591936) (lf 3154468903) (lf 3154468903)) (node (lf 1080978823360118984) (lf 8191210129628363997196) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3260687) (lf 999917871512141912) (lf 3260687) (lf 3260687))) (node (node (lf 1204243) (lf 900805692213428252) (lf 1204243) (lf 1204243)) (node (lf 105015777091763) (lf 128657088397396) (lf 105015777091763) (lf 105015777091763)) (node (lf 423388398255423514) (lf 828753600967917590) (lf 423388398255423514) (lf 423388398255423514)) (lf 3228009)) (node (node (lf 120407060603027) (lf 128654404042796) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362469408) (lf 7305541231908302716936) (lf 4362469408) (lf 4362469408)) (node (lf 60480320782378) (lf 855771897110446112) (lf 60480320782378) (lf 60480320782378)) (lf 900818890580885556)) (node (node (lf 55528894341157) (lf 9150503894947532996662) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 999873891047030792) (lf 50032947060803) (lf 50032947060803)) (node (lf 991351) (lf 891806191687614506) (lf 991351) (lf 991351)) (lf 14227767307))))) (node (node (node (node (node (lf 155653) (lf 1138774) (lf 155653) (lf 155653)) (node (lf 3691372583) (lf 9371900852629469298742) (lf 3691372583) (lf 3691372583)) (node (lf 113813212455107) (lf 6124985642184786214924) (lf 113813212455107) (lf 113813212455107)) (node (lf 8523800631) (lf 891813893100847152) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400971) (lf 102258876825624) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 136347495612480) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 891789699013197836) (lf 1728595) (lf 1728595)) (lf 3227925)) (node (node (lf 10134659219) (lf 7822320292945868685340) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841255) (lf 9150611997831264501844) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489244826) (lf 8781442895090918227990) (lf 122060489244826) (lf 122060489244826)) (lf 3187075)) (node (node (lf 981886983818403978) (lf 9150611975841031946284) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 1859779) (lf 7305577260705321746440) (lf 1859779) (lf 1859779)) (node (lf 131407411765419) (lf 8781587015776552484896) (lf 131407411765419) (lf 131407411765419)) (lf 12080701492))) (node (node (node (lf 1204359) (lf 16107233392) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9150666024534118629430) (lf 1400875) (lf 1400875)) (node (lf 5369339978) (lf 7453160222693544607756) (lf 5369339978) (lf 5369339978)) (node (lf 136905708208312) (lf 936857586492899398) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7526974222789667537028) (lf 13690830872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 112163608428616) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48384216547348) (lf 6272586620770541846548) (lf 48384216547348) (lf 48384216547348)) (lf 3244321)) (node (node (lf 46732801187861) (lf 125354795368476) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622837) (lf 1117018059967332438) (lf 16711622837) (lf 16711622837)) (node (lf 827491) (lf 8191327228716233981974) (lf 827491) (lf 827491)) (lf 119856096296984)) (node (node (lf 720662262378037388) (lf 7822320306140008218676) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295834757) (lf 7305604282303086018568) (lf 14295834757) (lf 14295834757)) (node (lf 8523735087) (lf 108858631045156) (lf 8523735087) (lf 8523735087)) (lf 102263910039610))) (node (node (node (lf 2483200005) (lf 1080992562758418538) (lf 2483200005) (lf 2483200005)) (node (lf 129205167055019) (lf 116560715481146) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 7969714092754625363980) (lf 6375989319) (lf 6375989319)) (node (lf 1148553160883421374) (lf 1071978769453793374) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1695883) (lf 16643981336) (lf 1695883) (lf 1695883)) (node (lf 12282405043) (lf 9150611991234194735176) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 828753600833699860) (lf 1777753) (lf 1777753)) (lf 3309873)) (node (node (lf 954862087519248516) (lf 8855256905078282829868) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 102816283967642) (lf 128658162139236) (lf 102816283967642) (lf 102816283967642)) (node (lf 6980149284) (lf 972878684917268506) (lf 6980149284) (lf 6980149284)) (lf 900805696709787676)) (node (node (lf 35736342749213) (lf 1144013269855027252) (lf 35736342749213) (lf 35736342749213)) (node (lf 927851487757353094) (lf 6494019600652427411464) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856716849) (lf 1071957877524906022) (lf 62129856716849) (lf 62129856716849)) (lf 119856096297024))) (node (node (node (lf 1122313) (lf 1116987273641295896) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 9150639005135377612858) (lf 97318390292621) (lf 97318390292621)) (node (lf 12396576851988690042896) (lf 7305703363693911605260) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3293449) (lf 1071961172301643838) (lf 3293449) (lf 3293449))) (node (node (lf 9731940489) (lf 9150395794262824747036) (lf 9731940489) (lf 9731940489)) (node (lf 101167217918100) (lf 131955086458956) (lf 101167217918100) (lf 101167217918100)) (node (lf 16644776148) (lf 5903651740395191353366) (lf 16644776148) (lf 16644776148)) (lf 3260753)) (node (node (lf 18143619751945) (lf 9371846803936382615596) (lf 18143619751945) (lf 18143619751945)) (node (lf 140200551866551) (lf 9150666053121420951658) (lf 140200551866551) (lf 140200551866551)) (node (lf 8121032777) (lf 7674638256163890004000) (lf 8121032777) (lf 8121032777)) (lf 981879286095626284)) (node (node (lf 3422871587) (lf 900819985864589366) (lf 3422871587) (lf 3422871587)) (node (lf 14027399367) (lf 7969849198544423469064) (lf 14027399367) (lf 14027399367)) (node (lf 679987) (lf 7305703380186586021930) (lf 679987) (lf 679987)) (lf 1053952273028038728)))) (node (node (node (node (lf 286731) (lf 14630838362) (lf 286731) (lf 286731)) (node (lf 12282355879) (lf 1144014369366655030) (lf 12282355879) (lf 12282355879)) (node (lf 129206375243971) (lf 7010429357724455305228) (lf 129206375243971) (lf 129206375243971)) (node (lf 17114800375) (lf 7305766433879904206896) (lf 17114800375) (lf 17114800375))) (node (node (lf 80999653353768227677749252) (lf 116553870213144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 15301640256) (lf 16040468655) (lf 16040468655)) (node (lf 6107619411) (lf 8781559983183671934988) (lf 6107619411) (lf 6107619411)) (lf 3227927)) (node (node (lf 10403111059) (lf 9371846795140289593372) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322663) (lf 9371999948313946046548) (lf 135802505322663) (lf 135802505322663)) (node (lf 69825364451415) (lf 972878684648833046) (lf 69825364451415) (lf 69825364451415)) (lf 94567328481304)) (node (node (lf 18143888236565) (lf 100067638165556) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 5903633718300100444168) (lf 14161633475) (lf 14161633475)) (node (lf 130857655943338) (lf 101166210138148) (lf 130857655943338) (lf 130857655943338)) (lf 1053941278180196404))) (node (node (node (lf 1335435) (lf 16644104312) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 102260353269818) (lf 58827831861283) (lf 58827831861283)) (node (lf 114912724082829) (lf 828747003226963980) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826908110942) (lf 1071965575314260038) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 385041) (lf 1117009263874179096) (lf 385041) (lf 385041)) (node (lf 132503030849709) (lf 1026930672914841672) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 7453178241490100633620) (lf 119311307530389) (lf 119311307530389)) (lf 3309861)) (node (node (lf 99516339626131) (lf 139648446742556) (lf 99516339626131) (lf 99516339626131)) (node (lf 32439015923739) (lf 125358956118106) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181459491) (lf 828750302701420570) (lf 7181459491) (lf 7181459491)) (lf 125353654517784)) (node (node (lf 87971467526284) (lf 9371846808334429126708) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369609349) (lf 7305631303900850290696) (lf 15369609349) (lf 15369609349)) (node (lf 132507192090799) (lf 7010528451209908797478) (lf 132507192090799) (lf 132507192090799)) (lf 102260353220619))) (node (node (node (lf 10000375941) (lf 1117024658312331376) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810634) (lf 1053944574500323386) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 7010510422517748121612) (lf 14027448519) (lf 14027448519)) (node (lf 17047683312) (lf 7969885257028256448574) (lf 17047683312) (lf 17047683312))) (node (node (lf 927837190414745734) (lf 1117018059967332376) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 12550856883) (lf 9150666034429723279432) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 855785094202769428) (lf 66526426882121) (lf 66526426882121)) (lf 3350935)) (node (node (lf 84022336846697872777953286) (lf 102266124582956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244527) (lf 131957099724906) (lf 35738356244527) (lf 35738356244527)) (node (lf 7449944103) (lf 7674737332057157451802) (lf 7449944103) (lf 7449944103)) (lf 981870490002604060)) (node (node (lf 10625473221738958618640) (lf 131953475846196) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1646665) (lf 7674611221371986198536) (lf 1646665) (lf 1646665)) (node (lf 62129789599792) (lf 8781505954281794551846) (lf 62129789599792) (lf 62129789599792)) (lf 125353654517824))) (node (node (node (lf 9740205143286557491204) (lf 12080021528) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11611226252) (lf 13422362688) (lf 11611226252) (lf 11611226252)) (node (lf 114912858317001) (lf 972878683977744396) (lf 114912858317001) (lf 114912858317001)) (node (lf 3244301) (lf 936857581124190278) (lf 3244301) (lf 3244301))) (node (node (lf 10805715081) (lf 7822239228152575868956) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 9150666036628746534988) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 828750302432985110) (lf 1794139) (lf 1794139)) (lf 3277145)) (node (node (lf 1269787) (lf 8634031084182186917932) (lf 1269787) (lf 1269787)) (node (lf 139650796044462) (lf 5534653800828964536328) (lf 139650796044462) (lf 139650796044462)) (node (lf 66528037642313) (lf 891813892027105312) (lf 66528037642313) (lf 66528037642313)) (lf 11543863340)) (node (node (lf 15235080355) (lf 1026920777310011446) (lf 15235080355) (lf 15235080355)) (node (lf 119310502125705) (lf 7969885227341442498568) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023603) (lf 101166479114282) (lf 2023603) (lf 2023603)) (lf 13691314252)))) (node (node (node (node (lf 548899) (lf 1053962168901124186) (lf 548899) (lf 548899)) (node (lf 12416508041) (lf 131953610063926) (lf 12416508041) (lf 12416508041)) (node (lf 129207314768067) (lf 7969660049559096819724) (lf 129207314768067) (lf 129207314768067)) (node (lf 2039929) (lf 8191327243009885143088) (lf 2039929) (lf 2039929))) (node (node (lf 95118293082253) (lf 136347495432216) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 17046683712) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 5682272796012252938260) (lf 14295916691) (lf 14295916691)) (lf 3162395)) (node (node (lf 14161240211) (lf 8634031075386093895708) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 14630469718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658223678075989245982) (lf 7969849206241004863510) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 102263909990424)) (node (node (lf 17594132414484) (lf 8633913994989921583156) (lf 17594132414484) (lf 17594132414484)) (node (lf 15369576643) (lf 7305586267904576503816) (lf 15369576643) (lf 15369576643)) (node (lf 69826572574827) (lf 891806189405683748) (lf 69826572574827) (lf 69826572574827)) (lf 100064886784054))) (node (node (node (lf 1597603) (lf 17046757502) (lf 1597603) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 900822185827434554) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695823) (lf 7969687071156861091852) (lf 1695823) (lf 1695823)) (node (lf 17114783935) (lf 972891881070067792) (lf 17114783935) (lf 17114783935))) (node (node (lf 647199) (lf 131948912230424) (lf 647199) (lf 647199)) (node (lf 132503030833297) (lf 1144024264971305032) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232775721031) (lf 828750302298767380) (lf 52232775721031) (lf 52232775721031)) (lf 3162411)) (node (node (lf 117108525670533) (lf 9150666010240467468316) (lf 117108525670533) (lf 117108525670533)) (node (lf 32438948806682) (lf 139652607492186) (lf 32438948806682) (lf 32438948806682)) (node (lf 15772442819) (lf 7969714100451206758426) (lf 15772442819) (lf 15772442819)) (lf 139646432641031)) (node (node (lf 6375612447) (lf 8412670159695316156468) (lf 6375612447) (lf 6375612447)) (node (lf 1026932878649868420) (lf 747672307484622856) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 1144046262788374702) (lf 8781442903887011250214) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 1053944576715079738))) (node (node (node (lf 73735) (lf 85766202163224) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 125356808634426) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 7010528436916257636364) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 7969903271426765963326) (lf 3260675) (lf 3260675))) (node (node (lf 3288473613) (lf 1144042956669141016) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 8634031101774372962380) (lf 12550824083) (lf 12550824083)) (node (lf 48933972287513) (lf 999900282278887444) (lf 48933972287513) (lf 48933972287513)) (lf 3342663)) (node (node (lf 10134634630) (lf 954857684640202796) (lf 10134634630) (lf 10134634630)) (node (lf 69823350956087) (lf 139654083887216) (lf 69823350956087) (lf 69823350956087)) (node (lf 7449665575) (lf 891800691847495712) (lf 7449665575) (lf 7449665575)) (lf 1026906486276390940)) (node (node (lf 10805805200) (lf 9371999930721760002100) (lf 10805805200) (lf 10805805200)) (node (lf 57730333745223) (lf 891813890416492552) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507191877809) (lf 891803992664358950) (lf 132507191877809) (lf 132507191877809)) (lf 139647305891904))) (node (node (node (lf 900799099506311300) (lf 837769590141796376) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719399) (lf 13690830912) (lf 3288719399) (lf 3288719399)) (node (lf 114912724066449) (lf 7305766414088694906892) (lf 114912724066449) (lf 114912724066449)) (node (lf 3162383) (lf 8781650087062056714310) (lf 3162383) (lf 3162383))) (node (node (lf 14027071633) (lf 102265050841116) (lf 14027071633) (lf 14027071633)) (node (lf 531458844581576742) (lf 119860995244116) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 51683154083866) (lf 7969714098252183502870) (lf 51683154083866) (lf 51683154083866)) (lf 3244383)) (node (node (lf 85232590957989897477251082) (lf 119858310889516) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738289045536) (lf 6124949611188743929864) (lf 35738289045536) (lf 35738289045536)) (node (lf 58830516477995) (lf 101165808025632) (lf 58830516477995) (lf 58830516477995)) (lf 1144008872681259052)) (node (node (lf 29140078338083) (lf 8633977046484216512566) (lf 29140078338083) (lf 29140078338083)) (node (lf 972891882211819656) (lf 936823496263729160) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 135255098540210) (lf 8781505956480817807402) (lf 135255098540210) (lf 135255098540210)) (lf 1117004867103031372)))) (node (node (node (node (lf 1204357) (lf 15301959780) (lf 1204357) (lf 1204357)) (node (lf 11812520072) (lf 8855464076158700388406) (lf 11812520072) (lf 11812520072)) (node (lf 8634058123378647646346) (lf 5682272791614206427148) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121024600) (lf 999903583229689918) (lf 8121024600) (lf 8121024600))) (node (node (lf 112710479093893) (lf 1026930672914726936) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622125) (lf 1144039658134208576) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 7969669061156398088212) (lf 1744981) (lf 1744981)) (lf 3293467)) (node (node (lf 46732801122323) (lf 10469687324) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653868811560468630) (lf 16107044950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139652943790286) (lf 8191246163922941165590) (lf 139652943790286) (lf 139652943790286)) (lf 109960491499544)) (node (node (lf 88521223397525) (lf 12080119860) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295867593) (lf 675614717875765256) (lf 14295867593) (lf 14295867593)) (node (lf 7584210991) (lf 118759604551716) (lf 7584210991) (lf 7584210991)) (lf 12214919222))) (node (node (node (lf 1409359877) (lf 1080989262411497483) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 9150485882748046737466) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449747535) (lf 828750301761896460) (lf 7449747535) (lf 7449747535)) (node (lf 140204310388959) (lf 999917876880851032) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1187975) (lf 1117012562409111576) (lf 1187975) (lf 1187975)) (node (lf 3691421747) (lf 131954818023496) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470487) (lf 7969714097152671875092) (lf 52232641470487) (lf 52232641470487)) (lf 3178801)) (node (node (lf 954848892909928580) (lf 8633886968994110799916) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 8855491117547673960538) (lf 102816351084699) (lf 102816351084699)) (node (lf 57731139264549) (lf 8781442897289941483546) (lf 57731139264549) (lf 57731139264549)) (lf 810733704162213916)) (node (node (lf 4228112407) (lf 12080300084) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 6272640657369000624136) (lf 1630279) (lf 1630279)) (node (lf 1144045712696787118) (lf 936849888703545382) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 109960223064128))) (node (node (node (lf 1122439) (lf 1116978477548142616) (lf 1122439) (lf 1122439)) (node (lf 26391299309604) (lf 139650460008506) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040845519) (lf 8191120057635816423436) (lf 16040845519) (lf 16040845519)) (node (lf 3178761) (lf 8191291221909447508030) (lf 3178761) (lf 3178761))) (node (node (lf 5435957257) (lf 9371720694350722990108) (lf 5435957257) (lf 5435957257)) (node (lf 3557179412) (lf 119860458373196) (lf 3557179412) (lf 3557179412)) (node (lf 12691900403601495359512) (lf 891794097059708948) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3342667)) (node (node (lf 48929945346069) (lf 1144008871808335916) (lf 48929945346069) (lf 48929945346069)) (node (lf 96111964126363120197550110) (lf 9371999957110039068772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8121032805) (lf 828755800662294560) (lf 8121032805) (lf 8121032805)) (lf 819749699509993516)) (node (node (lf 1335331) (lf 837769592020877366) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 999900281473581064) (lf 48933703852041) (lf 48933703852041)) (node (lf 974931) (lf 999890383721447462) (lf 974931) (lf 974931)) (lf 981894679258415176))) (node (node (node (lf 352267) (lf 1026920777309929496) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 1117009263874179136) (lf 4228243499) (lf 4228243499)) (node (lf 941365585509941392) (lf 855760901994168332) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293455) (lf 1071978764487688286) (lf 3293455) (lf 3293455))) (node (node (lf 1543675923) (lf 954848888547180572) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 131955623329876) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 7010510428015306260502) (lf 122610245066955) (lf 122610245066955)) (lf 3162479)) (node (node (lf 120409073885339) (lf 131952938975276) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033746499) (lf 7453115184498247565320) (lf 5033746499) (lf 5033746499)) (node (lf 58830449360938) (lf 7674737335355692335136) (lf 58830449360938) (lf 58830449360938)) (lf 900818890849321012)) (node (node (lf 55528357404677) (lf 954863182332723254) (lf 55528357404677) (lf 55528357404677)) (node (lf 58829040083011) (lf 5534689831825006821388) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121147479) (lf 8781541985277836836906) (lf 8121147479) (lf 8121147479)) (lf 14228217940))))) (node (node (node (node (node (lf 286725) (lf 125353654517846) (lf 286725) (lf 286725)) (node (lf 10846928735012479320070) (lf 12214517814) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 6272559594774731063308) (lf 120410416455883) (lf 120410416455883)) (node (lf 974935) (lf 936849889374634032) (lf 974935) (lf 974935))) (node (node (lf 1663115) (lf 12482723864) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 139646433148992) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 8781541968785162420236) (lf 5839167571) (lf 5839167571)) (lf 3326229)) (node (node (lf 10403094675) (lf 109961632350236) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841239) (lf 9371972926716181774420) (lf 105015642841239) (lf 105015642841239)) (node (lf 122060489179290) (lf 855785094336987158) (lf 122060489179290) (lf 122060489179290)) (lf 3219847)) (node (node (lf 8043618171440365453450) (lf 9150638997438796218412) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13624729795) (lf 7969660047360073564168) (lf 13624729795) (lf 13624729795)) (node (lf 129207851638955) (lf 8191327234213792120864) (lf 129207851638955) (lf 129207851638955)) (lf 12080734260))) (node (node (node (lf 1335431) (lf 16107044875) (lf 1335431) (lf 1335431)) (node (lf 58827026571307) (lf 9372062982216054931510) (lf 58827026571307) (lf 58827026571307)) (node (lf 5167988748) (lf 8781325796003048243212) (lf 5167988748) (lf 5167988748)) (node (lf 2089087) (lf 972886383511928902) (lf 2089087) (lf 2089087))) (node (node (lf 7527046280383705464964) (lf 14227767320) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795126800) (lf 116561655005256) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704925204) (lf 828747003763834900) (lf 5704925204) (lf 5704925204)) (lf 3277089)) (node (node (lf 46732801122309) (lf 128653330300956) (lf 46732801122309) (lf 46732801122309)) (node (lf 136351858475188) (lf 1117021358502264918) (lf 136351858475188) (lf 136351858475188)) (node (lf 7181475939) (lf 972859989864153110) (lf 7181475939) (lf 7181475939)) (lf 1105944)) (node (node (lf 87971467575444) (lf 109963242962996) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369576581) (lf 6125039683181291503624) (lf 15369576581) (lf 15369576581)) (node (lf 110621361578709332567638062) (lf 999917870841004068) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 900822189115768890))) (node (node (node (lf 9463472261) (lf 1117021359777448042) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 9150539925943575281722) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 855760899175383052) (lf 7449731143) (lf 7449731143)) (node (lf 2089209) (lf 130854232637544) (lf 2089209) (lf 2089209))) (node (node (lf 1433735) (lf 17046683672) (lf 1433735) (lf 1433735)) (node (lf 12550840499) (lf 8855491107652069310536) (lf 12550840499) (lf 12550840499)) (node (lf 48934106603593) (lf 747678908983590932) (lf 48934106603593) (lf 48934106603593)) (lf 3244351)) (node (node (lf 30238650343447) (lf 9150404810258172526636) (lf 30238650343447) (lf 30238650343447)) (node (lf 855786745484361882) (lf 131956697071716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876194) (lf 101165405372442) (lf 1876194) (lf 1876194)) (lf 918820095219302428)) (node (node (lf 35736342732825) (lf 119858847760436) (lf 35736342732825) (lf 35736342732825)) (node (lf 109964519030918) (lf 7010528434717234380808) (lf 109964519030918) (lf 109964519030918)) (node (lf 62129454063665) (lf 7305766428382346068006) (lf 62129454063665) (lf 62129454063665)) (lf 1105984))) (node (node (node (lf 9739988966106397196292) (lf 1144008871808172056) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11812577450) (lf 9150666026733141884986) (lf 11812577450) (lf 11812577450)) (node (lf 101553901283135817486237712) (lf 7969786150348663422988) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326217) (lf 909835983359918150) (lf 3326217) (lf 3326217))) (node (node (lf 10805715085) (lf 9371756723147742019612) (lf 10805715085) (lf 10805715085)) (node (lf 101167217918100) (lf 136353133035596) (lf 101167217918100) (lf 101167217918100)) (node (lf 136354006204616) (lf 7010456384819777716246) (lf 136354006204616) (lf 136354006204616)) (lf 3342673)) (node (node (lf 48930482233365) (lf 112161729380396) (lf 48930482233365) (lf 48930482233365)) (node (lf 140200551866543) (lf 9372063010803357253738) (lf 140200551866543) (lf 140200551866543)) (node (lf 66528037642341) (lf 792721502327144480) (lf 66528037642341) (lf 66528037642341)) (lf 11543085063)) (node (node (lf 6644097059) (lf 954863182198341686) (lf 6644097059) (lf 6644097059)) (node (lf 14564270279) (lf 8191210127429340741640) (lf 14564270279) (lf 14564270279)) (node (lf 64877763379250) (lf 7969786166841337839658) (lf 64877763379250) (lf 64877763379250)) (lf 1117002667811340360)))) (node (node (node (node (lf 548875) (lf 14630469643) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 119858981978166) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 7305577262904345001996) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712130743) (lf 7674737344151785357360) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000833945388945089052676) (lf 5771886616) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 15704342592) (lf 11745452199) (lf 11745452199)) (node (lf 5839151123) (lf 8191327223218675843084) (lf 5839151123) (lf 5839151123)) (lf 3277079)) (node (node (lf 12013723795) (lf 9150503880653881835548) (lf 12013723795) (lf 12013723795)) (node (lf 135802505322647) (lf 9150666041026793046100) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451407) (lf 999900282413105174) (lf 69825364451407) (lf 69825364451407)) (lf 98965375057944)) (node (node (lf 18143888236557) (lf 7379535397975390371892) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235375299) (lf 6272568599774962565128) (lf 15235375299) (lf 15235375299)) (node (lf 129207784521898) (lf 855775192826560548) (lf 129207784521898) (lf 129207784521898)) (lf 1080962875944468532))) (node (node (node (lf 1597579) (lf 16643981323) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 12482773050) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980237) (lf 7010456379322219577356) (lf 13758980237) (lf 13758980237)) (node (lf 69826908110910) (lf 936859785516154954) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 647185) (lf 1144030862041055256) (lf 647185) (lf 647185)) (node (lf 16174686383) (lf 1053952271081717832) (lf 16174686383) (lf 16174686383)) (node (lf 14295916693) (lf 7969687075554907602964) (lf 14295916693) (lf 14295916693)) (lf 3162407)) (node (node (lf 117108525670547) (lf 9150611967044938924060) (lf 117108525670547) (lf 117108525670547)) (node (lf 34088820293674) (lf 128657491050586) (lf 34088820293674) (lf 34088820293674)) (node (lf 15772459235) (lf 7010483408616565243930) (lf 15772459235) (lf 15772459235)) (lf 128652189450264)) (node (node (lf 2214846491) (lf 112162266251316) (lf 2214846491) (lf 2214846491)) (node (lf 15369674885) (lf 7969714090555602108424) (lf 15369674885) (lf 15369674885)) (node (lf 140203773485263) (lf 7453250308979743342630) (lf 140203773485263) (lf 140203773485263)) (lf 981886982677020730))) (node (node (node (lf 1155205) (lf 1144046256076603504) (lf 1155205) (lf 1155205)) (node (lf 8633913990596238000266) (lf 1116994970223034426) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 7305658327697637818380) (lf 14966989007) (lf 14966989007)) (node (lf 3162371) (lf 8191246185913173721150) (lf 3162371) (lf 3162371))) (node (node (lf 1187857) (lf 1144039658134208536) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 9372026963314640552008) (lf 12282388643) (lf 12282388643)) (node (lf 48934106505241) (lf 891813891221798932) (lf 48934106505241) (lf 48934106505241)) (lf 3162439)) (node (node (lf 84023517438318590189256710) (lf 9150422824656682041388) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244511) (lf 136355146301546) (lf 35738356244511) (lf 35738356244511)) (node (lf 7986815047) (lf 891797395594592282) (lf 7986815047) (lf 7986815047)) (lf 10470088732)) (node (node (lf 10625612834976808796176) (lf 136351522422836) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933703852103) (lf 8191120055436793167880) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129386946608) (lf 7674737338654227218470) (lf 62129386946608) (lf 62129386946608)) (lf 128652189450304))) (node (node (node (lf 9740205143287027277830) (lf 1026919677798285336) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11812577420) (lf 1053952271081603136) (lf 11812577420) (lf 11812577420)) (node (lf 132505178595533) (lf 999900281742016524) (lf 132505178595533) (lf 132505178595533)) (node (lf 3260685) (lf 8191327255104513048646) (lf 3260685) (lf 3260685))) (node (node (lf 11879456905) (lf 9150404801462079504412) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 9372062994310682837068) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 7010483406417541988374) (lf 52232909840411) (lf 52232909840411)) (lf 3342681)) (node (node (lf 50031738724379) (lf 9150539918246993887276) (lf 50031738724379) (lf 50031738724379)) (node (lf 139650796011694) (lf 5682227753418909384712) (lf 139650796011694) (lf 139650796011694)) (node (lf 13282196226605860028488) (lf 936849888300892192) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 1053936880133685292)) (node (node (lf 12013887651) (lf 1116992771199598646) (lf 12013887651) (lf 12013887651)) (node (lf 14564335817) (lf 8191246156226359771144) (lf 14564335817) (lf 14564335817)) (node (lf 1859795) (lf 1071957877793341482) (lf 1859795) (lf 1859795)) (lf 13690830859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080983766665396314) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416589961) (lf 136351656640566) (lf 12416589961) (lf 12416589961)) (node (lf 8043708269824413548682) (lf 8191020978444014092300) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528373178456) (lf 891817192172601406) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 112710479126669) (lf 139646432968728) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 1053967664244621376) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 6272568606372032331796) (lf 14698569923) (lf 14698569923)) (lf 3195163)) (node (node (lf 7748434236364146507923) (lf 8855392004271011168284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1117012562409111638) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612367) (lf 8191210135125922136086) (lf 140202699612367) (lf 140202699612367)) (lf 9060220952)) (node (node (lf 17594132414476) (lf 9150422829054728552500) (lf 17594132414476) (lf 17594132414476)) (node (lf 14295867587) (lf 7674521149379438624776) (lf 14295867587) (lf 14295867587)) (node (lf 62129856929871) (lf 972870983906312228) (lf 62129856929871) (lf 62129856929871)) (lf 900819990092513334))) (node (node (node (lf 7158066364012550996100) (lf 17046683659) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664867) (lf 8043681238323460374586) (lf 96218878664867) (lf 96218878664867)) (node (lf 5436465227) (lf 8191048000041778364428) (lf 5436465227) (lf 5436465227)) (node (lf 17114718431) (lf 999913478834339920) (lf 17114718431) (lf 17114718431))) (node (node (lf 647215) (lf 136347495612440) (lf 647215) (lf 647215)) (node (lf 16174686353) (lf 119860189937736) (lf 16174686353) (lf 16174686353)) (node (lf 65427317923927) (lf 7010483405318030360596) (lf 65427317923927) (lf 65427317923927)) (lf 3195179)) (node (node (lf 117110136348821) (lf 9372062967922403770396) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911276715) (lf 8855464095949909688410) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772442787) (lf 828753601236353050) (lf 15772442787) (lf 15772442787)) (lf 139647037456408)) (node (node (lf 2080595991) (lf 8634031088580233429044) (lf 2080595991) (lf 2080595991)) (node (lf 1026937276696379524) (lf 765686706262540296) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1080995317913600174) (lf 855785095410728998) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1080966174479351866))) (node (node (node (lf 188423) (lf 900805692213133336) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 128655343566906) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 7305676342096147333132) (lf 16040714443) (lf 16040714443)) (node (lf 3293443) (lf 909831585313407038) (lf 3293443) (lf 3293443))) (node (node (lf 5435957261) (lf 1117024657037197336) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 9150539935839179931724) (lf 1482805) (lf 1482805)) (node (lf 66526426865689) (lf 101165002719252) (lf 66526426865689) (lf 66526426865689)) (lf 3195211)) (node (node (lf 12215050374) (lf 11543248940) (lf 12215050374) (lf 12215050374)) (node (lf 69823350956079) (lf 139654620758136) (lf 69823350956079) (lf 69823350956079)) (node (lf 531485236149370950) (lf 828753601639006240) (lf 531485236149370950) (lf 531485236149370950)) (lf 1053928084040663068)) (node (node (lf 1319068) (lf 9150666023434607001652) (lf 1319068) (lf 1319068)) (node (lf 48933166964745) (lf 909828288926007304) (lf 48933166964745) (lf 48933166964745)) (node (lf 16174948529) (lf 8191291208715307974694) (lf 16174948529) (lf 16174948529)) (lf 954873081225707592))) (node (node (node (lf 1138699) (lf 100059853537304) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 1117004865827602496) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 7453340366678639755276) (lf 132505178579089) (lf 132505178579089)) (node (lf 3211535) (lf 972891875701358672) (lf 3211535) (lf 3211535))) (node (node (lf 14027202705) (lf 9150422815860589019164) (lf 14027202705) (lf 14027202705)) (node (lf 531458844581576726) (lf 8412697198885266473044) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 51683154018330) (lf 8191075027137100775446) (lf 51683154018330) (lf 51683154018330)) (lf 3318163)) (node (node (lf 85232590957989897410068490) (lf 9150566939844758159404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362584112) (lf 6272523563778688778248) (lf 4362584112) (lf 4362584112)) (node (lf 60480320979018) (lf 7305766425083811184672) (lf 60480320979018) (lf 60480320979018)) (lf 837768496066019380)) (node (node (lf 55528894275619) (lf 9371846809433940754486) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 8191327221019652587528) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 7453376411968333201450) (lf 2023543) (lf 2023543)) (lf 14227767303)))) (node (node (node (node (lf 1335429) (lf 15704580202) (lf 1335429) (lf 1335429)) (node (lf 12349390984) (lf 9150611981338590085174) (lf 12349390984) (lf 12349390984)) (node (lf 8634058124478159274122) (lf 6272568601973985820684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130777) (lf 104465953521726) (lf 16712130777) (lf 16712130777))) (node (node (lf 112711552835717) (lf 1053952271081603096) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446959) (lf 1117021358502264896) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972369429) (lf 8191029990041315360788) (lf 48933972369429) (lf 48933972369429)) (lf 3326235)) (node (node (lf 29139004497941) (lf 1053928081825906716) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639157) (lf 16643981398) (lf 12416639157) (lf 12416639157)) (node (lf 17047478478) (lf 891795196571336726) (lf 17047478478) (lf 17047478478)) (lf 112159514787864)) (node (node (lf 88521223397517) (lf 1053941275965259828) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369609417) (lf 5903651732698609958920) (lf 15369609417) (lf 15369609417)) (node (lf 8523735147) (lf 12348882980) (lf 8523735147) (lf 8523735147)) (lf 12214255627))) (node (node (node (lf 2483101701) (lf 1117018061242564708) (lf 2483101701) (lf 2483101701)) (node (lf 129204227498147) (lf 9371846811632964010042) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 7010483400919983849484) (lf 5302214727) (lf 5302214727)) (node (lf 140204310388927) (lf 118759604682840) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1433745) (lf 15301640216) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 136352864600136) (lf 3959857203) (lf 3959857203)) (node (lf 65427317907527) (lf 8191075026037589147668) (lf 65427317907527) (lf 65427317907527)) (lf 3211569)) (node (node (lf 954862087519248530) (lf 6863008545114027376684) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 104466155454634) (lf 9150639022727563657306) (lf 104466155454634) (lf 104466155454634)) (node (lf 6980149346) (lf 891813891624452122) (lf 6980149346) (lf 6980149346)) (lf 819740903416971292)) (node (node (lf 6375596055) (lf 1026919677798563892) (lf 6375596055) (lf 6375596055)) (node (lf 5839069255) (lf 828753600028393480) (lf 5839069255) (lf 5839069255)) (node (lf 1974385) (lf 972878685722574886) (lf 1974385) (lf 1974385)) (lf 109955995140107))) (node (node (node (lf 1237127) (lf 1144000075715018776) (lf 1237127) (lf 1237127)) (node (lf 26391299309580) (lf 8855464078357723643962) (lf 26391299309580) (lf 26391299309580)) (node (lf 8781650092566125297862) (lf 8781415867995595816972) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3211529) (lf 8191327250706466537534) (lf 3211529) (lf 3211529))) (node (node (lf 3288604689) (lf 6715425576528734748700) (lf 3288604689) (lf 3288604689)) (node (lf 3557064724) (lf 9150566957436944203852) (lf 3557064724) (lf 3557064724)) (node (lf 136903762026697) (lf 936830093333495828) (lf 136903762026697) (lf 136903762026697)) (lf 3178833)) (node (node (lf 18143619768329) (lf 900814489246040108) (lf 18143619768329) (lf 18143619768329)) (node (lf 96114251527134608588390430) (lf 9150666049822886068324) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7047258185) (lf 7010528447911373914144) (lf 7047258185) (lf 7047258185)) (lf 837764098019508268)) (node (node (lf 2617548835) (lf 102266795671606) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 101164197412872) (lf 57729796874249) (lf 57729796874249)) (node (lf 974899) (lf 8781650069469870669862) (lf 974899) (lf 974899)) (lf 13422878792))) (node (node (node (lf 614411) (lf 1080963973643681816) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 1144030862041055296) (lf 7449468971) (lf 7449468971)) (node (lf 1080978823360118928) (lf 7453376395475658784780) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326223)) (node (node (lf 1812111379) (lf 1080949679992602652) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 136353669906516) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 7305658333195195957270) (lf 122610245001371) (lf 122610245001371)) (lf 3285391)) (node (node (lf 120409073868947) (lf 136350985551916) (lf 120409073868947) (lf 120409073868947)) (node (lf 1630403) (lf 5682263782215928414216) (lf 1630403) (lf 1630403)) (node (lf 495454789460115498) (lf 8191246169420499304480) (lf 495454789460115498) (lf 495454789460115498)) (lf 918833289358835764)) (node (node (lf 10773132750418740527108) (lf 116560447045686) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 5682263784414951669772) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147447) (lf 8781559999676346351658) (lf 8121147447) (lf 8121147447)) (lf 1117009265149542484))))))
set_option maxRecDepth 524288 in
private def p28290 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19c7738ef29eef0a6431c836e9ed70af416d4f4d81ea11f27a4c46308493d0e24484a083ab062c0ea4f418962138a18dc15f1de50c4e18985ed06353cf607381da9def06c477b422f80fa08ba79ac43b08d51ace13b86b29dd301fc7a04bf185023d32383c0791e691c160d88f6a8e0706c47a1470183623ba237fc0791e911bf61ee8bf080d70154035406780aa019a036c05500d901a602a806882e301ec0b8420780b2081a048c079012108c603e823082e701ec0b9417780f605da046c07901190f0602d83c082eb01ec0ba415180ae05420a7c057029d053602b814c880301fc200408f80f2023a11ac07d0469100e03f8402846701f411946fb8e061bea375c7030dd51a1638186848df31c1479e464f8e0a193a37bc7050df91b3636686f88ddf1b3437746e78d9a1b9a376c6f70e011ab637b86ac8d571bfc37646a78dfe1a9a329c7070ca5195e38386aa802f195c00b46558caa005a329c653002d193e32780169de7040c02b8ef29d7f021475f4483810a120a75ec0851d79105e04384168153020405440a78102029a20cc08708311076043841c841f01841074251810a0942124c0850491092e042824a849b02141264e8f810a3a3a127c085049d01d602e8074814b020405240a38102028a743c0831d0d060e04181828303020c0c041878106061a1e3c063078d0f2603183c89d530e1c7544ea180963a82740c0611d013dd630485e69ee705ac0e64f718a6a00da7b7c10502a53c2606d8f0882a7017c0a94cbb9976063c0c68c109977310c0c88cba8d7f09dc06f83730549055e02f81568d6f1afc35b46618cc21c0c35281cc9edb062c0eb43cb80c60f2a365c6f70d951b7636686dc8d2b1c1434a4f6b81fa05640a64f6980660ee27b3c107006d3c5e78b82349d2b012c74a4f65852616f27b1c5111dbf180c31740b98172171476f44f189e2179a33dc67b01713d862468e909ebf03dc479c44f019923a6474835511e53d7615780cc9eb70dcc0e54f598d9e19727a0c37d1e813d5e07b8f548daf1c1c36b4f55810a0a1c066441b810e106a15ac2b501993be605c8ef9029d3d4e0748f50883f021c20f4f5180c20a240664f4d837201ec7a648fb86e623ea7a7c2f10d213d3608182f11e1d3d2e30585e69e9300ec04846b99e261ae27a3c6df08cd3d1623b80cc8cff19fc05c4675817219d4382865d00d53d0e02a815f029d3d062b984029e7f3c4c3714f3d8cea02e276fcedf05513bfe02a8efe8d833c4c3604f3b81b201be02a806e9dff00fc0334ee982be036413a86908d670dcc154469180aa1a4437b86b3040e00440038ee88d23015433286911dfd1b2637f86c89ddb02e477681d09e731a3434c4eef802e02e477786528d771bdc35d4f37820a055602f81548dab1b3436a46778cee02e2778c32b01723bc40b84e9b817211ac74d86749e6b0154068808d00d23cce789866c845f0cac1174f3185160db2797c07d045d3cb634686a49e571b9c36686729e531aec37b86708cb7196c3734f2789123c9626b84a28cfb19f405c4f23857e0b72790c55d0c310cc615f83309e3f12242f34f1d88a2033278dc45d0a393c160728f0485ff017c17f81529e330afc16d4f1781723bbc35b46b58e0a1ad2358c7030d613c563528f138e061982784c0591e113c460af81ca9e1f015c05c8ef902a13c3607a81da9e171adc35f82a69d6301247584f09807a019a335c7070cd53b8677082a69e0f1c1c35b4f058102011c051465b8172196c33f46798cf202e2368c7030da13c0e02f82ff02ad3c06066802b02a93bfe033800502993bf633586bf8e0e1afa77dc08708960332362c6c501711a36381868c9df31a3438186788d8b19ec347814c8cb3196436246898e0a1a2277bc057007e03640af8ef580ce3b7605c8edd0cb91a6e37f869a9de706dc0a646af8e0a1aba34bc7070d2d1b3e38286ce9de31a5c777c7070ced1b6e34d86ff0db53bb676e86a0830b020c0c24651817219d43288eeb8d420732774c14d00ce3b9e34487050cb91a0e38386829d4f021c7534ee58cb21aca771c5270aed0626041810d03113b8605c8edf8d7a3b7638286749db718043174ed98106062276bc5f90c3107b60f581ed0be93b562fd85650c2d3b4e0b781949da30a6c1bb4ecf858a0b92766c36d1d97032c28f4ec98c0a18c2763c48d09e93b160a582f69d870d041a182d304953b062fa8031006614e275fc1f10526092a75ec2910491120e147824a88f711ec06084829d77131c75cc48709413ade00e803307653a661c38e989d6b021c2298387083d2fce75a8bf307a22fb275acbf117ea0f545f54eb3818214625f8c3db079e2fc21e1c06307853ac602e80ed00e93abe369868f8dfe1a3a756c2c705c53aae06280c9006d3aa6031845307853a9e22a841e9d4b11740664ea3886e11a20eac0ed03a93a86076805d07e601d2378c7050de13a7e22784809d3b03cc15c4e9b8e0a1b7a74cc08708a6105a74bc44f0a393a4e04383811d250f16226806307ca0dfc1e24e9580ba03c41f880749d2710ac22584169d230ffc2794e8f83d20922746c3ff0af5143e28784fb088618b2745c3ff09f13a262fe84d10c353a1e08a8182892b17fc30d44938926125401b4e858c36177c16d4e8385860d2c1974e8183d20a3c107425d8542097273fc46315cd) (q (ReplayFast.packedGroup 6 0x1c443238737222a1c5a88cc0c700c2017c189860f06320b341b651178c8e1cdc19187170e2244561aa8ec8a22705f40d3511180c2017c1628318a21f198c36983d307820024034510d8bde17cc0f9510b859a0d027ccc4651f321b8a884c04701ca01d2883ceab0785441622d83c2a20703040ed5101818202fc32185bca0eb10bc34ec381082d19be19582570cde05c4002801120e919be34e869b0d7619bc1178007011943fe2778176a0eb09cc83a50fd836e040c0a850fb80ae06fc33e50f9871e17d287bc11102a543d60d08144a1e7115c2c0838f083143c60aa831c9e03017c78050ef8116066a876c5fb0c2d43ae2b38ed6a1d3149c29f50e78bba128a872c56b0a7d438e2fc8616a1c314bc11d858aa07740ec16e4409881210ca86fc2cb02620ba286ec5930a5215da86dc0a104d543661ca83a7006d3da600e8f68a1af0d541bc40a9809e02a286ac29b0b95434e09090b8a1a3182429485e6a19f0b0c1ad9096a19b096c62950cb810e020c28350c98ace1862863c35b20ad329e65a8ca7031e302a862c567218717fc30c43fb857a0fea860c2bd05b93686040808303550fee08f82dc87f30fe41fd8eee9b3331f412c8da098c7096412a8c62988f311c12b8d98a17f149c2a04ca5810a329485f818f032232ca85fcca501020214603818d187542f61ff8576a177021c04190ac8e4342ec85e870f024a1c8285ec121023e1e0285dc70b0e7a048c3a44ec58c163b1285cc4870996128a85bc1ab216b046416e50b38a4e08ac858c3ff0af942be0408083035142b62488508a1570204042826c994b02040428083185634ac0c98ca4a15342a43d183510f2942a61a5835b0fa9429e04380851fa9428604080831a5f34bc84fd09f196e064461f4d2fa14234ba852c48108653cce01d80691e661bfa851c02b02a542866548193185d427e0c6818f181931160c88c44a13b3b9c0a6509b809e029a84cc59f1db5425e115832ea12b07bc0f885f4a12717d40f88344a12301f4139867ca11f03dc23f41ff83be07fa846c0e904ca029a845c33b0301422607980cc958715842b2855d1585421e24484f4a10b149c2a1508385420dda840c6010c613fce7f983c0a0ff30540b18bfca0fb03d40738c12a0f715cc7f350798076108c047507789de100283ac257011a3ca47975073836e040c0b84efd80863bf2838c4891d2141be7c3866ca0db3ccc046506b810a0a44066506981b6019a833c1131db1194e329865e9df3015c77c4f39836e05c479c814e8d731ae4797506583c63cba35bc273054a1adc797506384e6078412a82309dfb108c12d80911dfa0a9a830c10d02a5417e19d829106d13af619d8ebca0bb022c214505b8af241661a48225067d415e11585951be94156166833ea0a702840d650518a4a179a827c5250a81413619282e4828b041c0c0413f828a007409f504b8b2a18ba824c29106dd411e22e85baa08b03ac23f5043814209ba1ddc5e30a850ec61d880210775410607580a6a07f013c2178381076540f624884b2a077178c29f5039858e0d1227dc50d09f50cce1a88332a06f028481ac17d035540ce15e835505ed40c62f78546a05f09041a2502d8992128a815c5950af540a62978588a04f103c281502582fa1412811c2bb05b940862998036a03f17e430d501d85220db280dc4a30bba186a80cc5db0a7d405e2998531006d40562488502856b0ab415a50138bfa186a808c13705d1403e150825ea01b04940cc500b8482162a804c52f0a8d401e120833ea00b0afc19a50038bee186a800c64106813ffe293857c9ffb122427c4ffb80fe110c37c4ff98102039c0664ff786fe0f9c1e14d4b809e02921b0c32b06c133a667481b71fed33a66748ce7037e352a674c1bd037207046744ff7837606e468b4ff581ea23ca365c19301190d7613b83730cfa1b2c1ae4ff39eb201a27f8c04701493fbe14685d508a216da7f6c10d03013eee0468fbb03993fae08982c703013fa6083819d030106160c08185022a140a7f3c25503c23c2a7b8c5371ee13f9627685189fc7113c28f438b87160e242fa4ef180fa09f47784f1780fa09f41958f169fc33dec1d94fdf858a0b8a7eec43b0df13f6e02780a29fb33ccc0474fd7831e0732775c6891dd53f562d4858c9fa7175415c4f9d84f6078c03e80591f393f4617681529f9f017c06646618cc201a27e6c0f303b53f2e29285429f9309fc33c4fc7819611f27e2c32b04fa1a5435a8fc3002208d27e1c32b037205c27e0c36d06de3efe16683449f7b04f40a2810905c516ae2d580cc9f7719ac3514faf88ba3eba7dcc45907953a9614c8ea49f6f14bc2c74fb58d0a19b27d9c06f1e7e11927d8c37f08b20f0a7d7c6431f413dfe12c8f7e9efb3c4c342868d1efa01a27d6c44d07913eae226847c9f5314242904fa7857e0cba7d2c03507693cb625c81cd1e5a053a7d1c4c102a13d1e37c8f469f430a642dd4f9d8cfa3b9435d8f9c9f3f0dfc1e54f9d840e08d41768f8a9f370ca40b84f999e2601aa7cbc45b07913e5614c8f9388b60332785c2731e1608c27c8c2990c720db27c7c6430a3d3e3614c80cc9f170ca41b44f899e2601ba7c3cf1300cd3e160758431014d3e0e35c80669f0319840334f7f808607840468f2904613df609584c7029d3dee1c283830be93de60dd86f89de7) (ReplayFast.packedGroup 6 0x2f4031806100be009400c818b032606340298dcf1a3632046a681b101460604129832918ca09946d18df91dfe077c13d86b898cb00940c0832900be018c68d80611b9e383c6a78f091e9e197472586b5211641946fc4053972a018c02f83df1a3e2e541ef806300c237540f3818b172a0f7c66d819300c632145ca81e7017a006405280a300a609941ef80631cce10bc6e88da51bf601fc6324e67886e10bc6e8c0631ccd014e0d8802503020f7c0b280d900c6353c7be8dd100a610dc7334f7d817a0064706c42f0149374603e807f1bee0cec7a78e489a9f018c0128275050209ec706908b1bc9014e0d8816501b200f40298ef499b706340318d4e98cb09ec77b4c238362336a273c4e703622e540f3805f00c6059406c803d079a032405e847d0842019c218865f184619ac73644e7972a079c1e680c9017a11f424084e7189e319267fc03d1f0d3196210816501b200f403180530bae1744033865d0cbe19ac7368c65190e09d42158ffb18fd313e06480bd079a1e5e218847c89cf032405e83cd08fa2e5403181e700c236e42738431189d139e02f806300c233fc07e80c9017a11f4210816501b200f40c98e6d0f2e19b424e8f7d09ce3742736c19301a6023a5d6c04101a61e5a5cac1e700c6017402f8b951a622eb40ac872699bb0bc43804cdb82be3e02663c25b01211c8e26087228e2f1b3434941e78e2e39b41e6911919b6079c1e68cdd07b2032405e8061198d337602e8061170215445c54cdb83ce01741e983d11715196e32d846883cf018c02e81e72236336c66e8b84a23b077c103511b8e2e39b41e691198962139e31184e6a22f08ac7414fb58b3633ae1aa8eda83cf0f3473681e70a16032405e848108fa10ac27184ab0a062004406850d0c9220d238bc3cd019202f4030805d0e2e337e675848097db2e0c66783d319a11c5e02e8bed0e2e337c5ec471797da0f4c38b4bed80ba018c5ea8bed1c4939b6736806100ba0872736cbeb079a032405e85d709012fae031805d1f6a1bf488b8e6d17d5445e1ea83d717e93ed688b8fb51cd9445e031805d17e62fe2888c1fb05bd442e1eb8fb587b20f4c73b4e6d80c60f82734c17d2215337e1ec8e3897db0f7c71541e783ce0efc40041e78e2220b41e681e70ff2134c2708711105a018c2b28e7083cf079c388882d17da018c25883a9103615ac66f8e7099c7177c16e4cdf8e22338c4164bed879a032405e806300ba00a400c847d076612c45f68cdf07c22faa5f6c3cd019202f423e802900320ecc258806300ba0f845f64cdf80c6017437e43e187c20f741ef8e7087c339a41f08e6c99bb0f7c66e41e783ce337a671c4cd1001337e0318cdd0e22159441641e7879a032405e806103ce0f4c1ec8cc799be331c24085550ba2338a0f3c05d079a1c4439b84e9170d07960f381e50bcd3b5625d87229baf3b543984d5b85023d3a698c0bd03b533ae2eb82208f2f064c3cb4bfb97f634c40c88c4097f7064c0c68c3097cf018c02f8cf102b632e25cfc40f0b112dc61be840096df2dbc5b88191173d2dbe0c9818d16dd1e660fd85448f2f023c7da812a8e2f018c02e8bd507a22f7a388c7171ab61c445fd880102961e6426f879717370c8c32391188f332fec38b880102962e6c0ad80bd03b6356c2628025003212945f3879897f72e6c38880bd0e2e076c6ad84c517f61f7c0b284df0ff22004252c48709492fee031806100be33e4678855119d52e6e064805f00ba2fec6808b9a97f71c5c5fd814b10012fee38880bd0e2e076c6ad802500321f7c3ce84df17cf375c0a0832317cd1c4638880c91a022fea73ec06300be01745ce83d1172939ce292853e97cf017c02e8be697f7018c02e8bfb1ce60f7c5f74bfb87a60f445fd4e7587a638a26adce7d0e2239d46ad806300ba2fdc1e98e6e9ceb1c442308e750fbd081677f865d040a1be273ec71108c21cdc73ac06300ba0fd26ebc60f06424442388cd5b0e21374e064851e8e6f1c9c40084cf0fbd1c4639b80611ba6376402f8d25100239d46eb80c7017a076c6c3815f06461c441788e791cbd374e39b88011ba639d402f80bd03b633dc0b587269ba7200425d87371cea058c6eb832300c601846e980c70e220bc47278e798c8e0dba73ac06300be01745fb8b9b09762fba6ebcd5b1bad39ae300859b0c59375e03180611c5237042a88e429ab70324680c6470a3d32fe5ed816117211cde06486470a3e1cda5f3cbc317ce2e0c02f805d193f05645c84be780be2f0c02e8ba897872f0c0af816519312f0e65a815b19d91cde3118737019202f471b8bb18c9612025c4c15f1ae51cde38b8647019202f426f851f0e6e2e240ed8bb09713032428f802500322e240a0832117852e2602f805d17ce2e6c0ac8b8897cf017c65f8165193d2f0e064851f1786031c02f802500320dbc3ce8be7197e05946808c9e97cf017c02e8b9b05e22f9a5d8c05f00ba2ec465f8cf68e6f356c38b86470192147c5e1806300c2017439b8dd70baa08826efcbdd1a1e056c66a4d5b8c8e032428f8dde997f02f4012801902b6057c0ed8cbf1a030c940a04bc3817a018402f805d178634040af81db1ab5377e06480c700c601842dd8ddd9bae37746e9854b1bbd375e6eb8e730a9a39d26ebc5510aaa39f239bc06300c239e473585511bad1c5e32391172232))) (q (q (ReplayFast.packedGroup 6 0x45762ae8ed6a2b3115c14991589bf737ec2be515b83e2151a8acc251006a107a8abc5f9073e186c2698abaa2ab132458d502d869218ba2bfc57f066a40b28a9c10d0305454607a8480a05b40b48a3c22522870fdc6be502d95f6249c81689ca923f132448f513d891213cc2868b268aff44f419a822507ee191c8a3857f07ee450a8a3c9cb228e2bea8a7c16d06814536279914b8a1a2c6a8a3c927228e2cba8a4c5250ab614fa8a3c1250912129a8a2c59b1611450e89b8b54a27b44fc89e51418a1a445289fc45708de1bf615985d887c30f8437e4855824a048c42a513d866a0e0420f51318ad63b5a816cb2f169e2c6c244902c9eab3ffc4e443359eaa0cd2897cfff0af6164c52f503784de0a1c128801f02813d5681b8407014209bc89082b11ea9448601380c704a140de0508407010e05f481b81a90a0a042c2f98341224200640a051219e7209ba19ac335224214142f7822507ee2bec2a3912ea2430cd48909130a26f164c2bd51218a0a17bc11283f7226e151c890513787ee14142f782250a8e3fc2898c3350a0a44c44e59137151e089489e4ac78b362b1a89ed1352277295c1a88b50a27309440638036a26f272c24286471636249c8168b4ea26b3e9c52b51318a0a126489851338992404a816c125205944c611e8239044a101c205808707ee35f440f8037013e413c066512f9ffe2be2896c125218144ae6668cd90c56335288fc5e305b93eee2f084a09037166c76d433582da08941fb842f10360cd48938fbb200a15f488f8a44a2530a6c137433587ee08944c889cb0afa178c19a5127a00a295a40dc40b010e206c8938053073e1f7a893c23d02fe0eb401b481b880e206a892cfff168e40ac5a55123844a3e661fb8ff09037089404383f71036413c7cc51219ffe15f457c8925223f178c88f481b903e3ffc40d511f824a0b7288dc123024a216288cc5230af9443e09282de8aff167c294857ea2170d441bc477b80a61dea532d00514c91f5e02987d6a1ff07a41478250a0d300740c05065817e09440188180933f041c0a14995824a12a24c9c993132a267a827c2b104dd3fc64e48fff13953eee80288f49f3308e4066474f8f0a1d3c80687f8936f0a448458025019926d64da8fff136d3e1e25185e58bca0b72499d01f1265275614985b8932715f42f18527066a264a4cac995066627527c1c0dd1f3119be13b866e9f03034c7dd4f2d836a3cb2778c1b91de13c5e0dc8f16989f03646274f7d8aba1c42631c0dd221d311e6318c469ee703647b9436184fa0d82663c043198d3d860dd90fe83ff00fc0ff4f398516422279ac1031e711b2e02086ca89f7123427d422f84fa08ba784c0e11e691ace06f86b29dd310fc774470780761c1a5b6c0e916d939b60208e6c9ddf04340aa4eeb8ab6413a382c0570e091bfe06886fe9dab0b1c19f4ebf8b063afa747c28f1d1d373e6e78e33014d39f61c084189ccf106c20c8035071a40941274e4b842e1762719c01f0042383e12580cb083137ee2f084f89baf05f42834dd582fa374628285f30689373e05f80c1049600d420c4da588ba0a4c0664da384960a1c10e4d7d8a5215f26bbc4591fed35860be8d029ab30b3418a4d55824642e26a7c6030c5935362f983189a6b0b1c1a04d3188ae0a4c2c285b6988b38cc72385731bd930d661a8c451a6934a65e18bda97eb14347b04bf38b36164c56543e187c22fca37ec3e117ea1bf45fc43e1a2160f82561cac31589348e0ef8281040d346e0728ff09a0712442824cff868a0dc2241c1e90905140608a85011db1313e0db815f1dd60c6a5d3c45509fe147217fc10d05fd2e5e29a840d0b1116d601e90688b6716cc06585b4971b09041334b6d84ca3f6a398c07b020606dc77747238996134457f47118bf618620f3c2bd0bcd014e02f805d0e22014c0f387231a622e32391c3d900be34c467c41e780be1c4402983cd03ce0f4c1ec8d2300be032405e80610902174468185551a51079e0f3871100be01743918b6d0326070c08c81ad0e9d1c8e02e871100be313c39146db88021b6c0b947239cfa2e5a388c05303ce018402e87230e22056c3988d310aa22e9a398c05d1a622eca388c0530e221cc42628dd68e471cc41e684e903ce056402987118e461c4266dc4ff030532160d880df1df1320679786bb21213196176905e986b064c0c68c348e63079c632815b00a61c8c6408c6503ce056c38887309903014c63283d707b21872632c1e718ca014c0ae8ed498cb1c9c0f3805d02b234c45d74c418cd2023a611c6ad04012fae0df84c1029d2f9e2158e93172b40f41d946b9837e0532029cd3100a5139e150837a80a72e540f3806300a61ae42738d8100c60f3406480bd07be11f46be44e780c6139c6c046b980c6017c67880fd02322f9c01e83cd0052006462080d10d722fac336808f0842355477f865f0d0604ac24e83b297d7018c62080d102322f9c67f46b980c63104068805f19e201846ac811917ce00f40c58bfb0d7235dc0de8d5a8d7300940c0832900c6422c6b086b904b2355235cc06100c635640f1827b01a23e0c79744e787be10c46be405389ce2e541ef805303ce036401e8c2300c6017c68f44e780a6139c5ca81e700be018c68d80fd02ca036401e83cd17d6019c32f868302561274271405389ce2e540f3816501b2) (ReplayFast.packedGroup 6 0x25b456a82611605129e2bd8dcf044a0fdc325893d13a635f4498817d0356141408c8485094d274e2bd89b1231a383c2ee493d8af6448c32589b1231a08941fb893d13a6261c575826116b5274e1129182927b24f47ff89d284c307ec0458260a24715ec4d8918d2246049480d8e0f844a0fdc89c49b1806200cc707493d927a26c48c7c08b084d463671983810832456c755516da2da0dba2bdc57b22c1461e14d8266a30b430450b50ed8aba43b28bdd155203545b605f80cb055a10641358021014945a60928932a24b44942eec61b0bba12828b0c2b304cd0e3e1c785388af719242bd5143871e151a2bdc64b0af608948a18afa8af715ec8b08b4ea2c70d241bb51618af645e281bc44b206d453668d826e8af715ec11283f70afa44fe2918546a26f12640bf8504a26b0224137457b8c9215ea4e9cd7d13a524ce2f284a68af708941fb857b15f23ffc57d457b8c9615ec1129135226e0fdc89f8fff126644e44988b27024a121c25349339ffe26544998930a27f15ec89a913707ee089489f9139169144fe4928b49024a406a2bdd1350af644ee2258e7c8af70fdc11286fd0b2215ec4e550b7889642da89cc4c916363ffc58c513782fa14146e88499071a08f420c80c11d56026c8b05135866a37543a75131891a179a897c34302da13da893c5f90c0a285a892c4c912391d3e19a874f06860d1416690c51eee19241b782ad0bb11d3e3a78183006644fc20f4f5580a61f7a3a7c3351ba205b47aa911901121d3a88cc2b304d5431621685d704d53d560438335080e3d527ccc09f04d53d5615a8266909346144244b098c2617d211bc39d09d208da3f1c1c7117d08de862861f044a0fdc11b91251612272a11bd0c5046e187c8ac822507ee1f8c2f5864506923e647aa8fa7225d3e6689a89ca8fc7191c11283f7096604647cc8a651e4644ba30fc2370c3e45341d5823d01421f8c4dbc087092612cc1c0812f006d1f8e0438381096200dc0bc81aa8c3f0ea430f46358a1a13ca30fc9b70fc608f411b8225218a187c3268087229a0eac24983f7070200dc16a83410c6a446230fc23d010e08dc8a683ab092626dc3f1822507ee449c30f90eb05aa446688c85f4a24f08f4043914d07560e048938036a0cb15b476b4b3f8c06143431849b7936e40ec4db823d010e08dc8a683ab0926187c87582d51d8126de83287e3047a021c11b914d075608941fb839d0702107c01b8457224e26dc326915f167d449e16a83410472191c1b78ff18c1e0c8c3124b3f9fe22cfc890c495142543ae0438381006d431611b842b0702107c85bc4570df941a626c88bea0cb192c32488c8a0770e74274503788ae1762464c39d119126de5a7899394022aea3f1c23d046e453404389b709260ea411b89930fc605b411283f71bf644da7b3c08709660e047b349939326299259fc93115922d6c5b288d30ad2047c81d4a65968a3df45a747e3846e08941d486490fc60fdc7ff816d165a2c6427d8b4a8fc719240b683f70fc526de00e818293270cf40b68237044a0fdc3238183020e12cc30f85f50a4615f43f1cb1b165e13ec5a845f7820e04ea11bc4910a0a1f8c11b816d044a0fdc1d485f7224e3ffc8028a5491932d3c5a28abb22622d422fbc3f7132508de24885050fc644840b684070816089404383f70bee02840bd8649073a26dc11b88c9075209bc06683c301e603bc07b905309620f8459f9005147526de1d5913891930284890823704de03341e180f301de03dc82984b107c2269a2fbc4910a0a1f8c0b684070816089404383f720ca41a44db86470c922324018825105260ea41ce85f70c8923263238225010e0fdc89c839d212a0ea42fbc5f71f3223245328b3fa00a44ba532cabb0c3628062668b1a9193280453247e38816089404383f711920e741d487e28fcf014c3f347bd80a61ef23f1c7e51ffe014c3f147e580a61f92464c17f047a0eac01b457f959e157c5b04335866a15fc05088c916763b6481b81aa967700c401982510196107a584ca57151e44ec7d34af782da4012464c57f066a45ec58488c922da028411283f722c62cfc57b4b099612232411283f722c63ffc2be85db23192c268b188c922da028411283f716122cec59fc57d0bc637ec0b690b6961308941fb8647140343747ff8b5e91932cfc4648a0122c62c0a500cb090ace43ac30c8b0d0bfe34c48af8a009193458c8b68b3f165e43148b49187231243ac464518796ba159c30e84d711a945a68c488d0a18b2cfc698915f168a2d348628a12a2cf11d40665163847a458a8a6c02922cd2cfe8b68b3f165e2bec24483f7229a2d4259fc0a107ee191c6988b3f1616457c51182bd22d20b728bdc3350afe08f411283f722c619248bd9183230e463c57c9191844a3ffa8c7c5f907ee3ffc8c6c61b2317132458c518982463c9a8c3c3f7230b3ffc5a5518387ee3ffc8c0c64b169145fe7ff8b6295ef3ffc57b517b8c9245ec57d517d82da3ff28bdd17722f32d442fc91550c3545de3258b4ea2eb0acc137517386aa18ba8b8c141035545be0198021028145b611e9163224545ae269861aa2d33ff408c816d0355458e050839922c6459e064841ea2cb0e3c20f515f86ca457a8b1c08707320eb420f8037018205e48b0c1db03512cee7ff8b3720562cea89bcfff226e2cda8afc6110c89)) (q (ReplayFast.packedGroup 6 0x338c11b86490a4e0fdc2be8ee3044a16444ab90c50df9255e4cd90b71606255a85bc5f907ee3b8c2c885270afa089421590b712620d24315912ea1f304644d8499b87ee2a544c081fb0856266a85bc6190ad60e7455b4ce3846e338c3b35023885e4462742c5f1067d338e324826107522d2c1ce85f9157241a430d49bfa07a0e0449dc051076908de11b893b075209824d8cce30c3524ee1309137046e239e1c08419075e3aac46ec5330a8d08de11b88dd139e239c48dcb0312fd239e5a488dd846e098447388dd123609846b08f7d1249246e1ce83f7123643a4842856b03f6258248dc4910a0a05b449d811909661314324891a9277066416f82dd12f2178c12c857c9237407c5a548dd84c2358411b88e7226e246c49288dd098a24ea46ed01f1d0a07ec32488dc923708dc4738261226e358448d893b098a192448f493ba07a014409d491fa03e3a140fd898092370fdc570918f12f1239e48d82611ac20fdc489864911cd246e11b8261127621bc1ce891a90df21bc74489be846f247c1308237136140861668363067d26c62038087073a10bc7aa82b504d5247e324891f13613aee112918706ed26c61fb8eba923f247c13089b104c219246b083f7204242dc7ff901f044a13148b6903d067e046481150b79422407c15e84c505ba046481e502184c219242488f7d14422d0e86090b7092926c61fb8649168626c454e8fff044a45825a1c6491ac240842fc91371ac2186c262903d0702014420c8eab018208f45a150b7823213142595021859a0fdc5a58fff044a0cfc1a48377053609ac6a580c11cf9247e324891e9687352c136426184c22d0c57d501b86aa0dda7e5c2cd0c1e17d25a1c649168524c64988376968726c41308b008e9f0dbc19f441d859a0d1a130c64904c10eee2448487162d0b6629381e71285098632582d904c21d3c1dd8381083a0fdc5a88b2f22ae44f21ddcb45139624544bd433587760b6a16cc64b04c20b6419a89b116853b0e0b6822506892d0e1c0841f083a032c04383f71f962d0c294857d044a3ff40b68ec29f973efc269839f15813efe2fd861a9ccf167c300862c866b0b64130833522861072719c0a104d918a62868b1885b31d3c13083f71f7e399c7e5848905b22d242938ee31ffe08942798ffd0c5205b471985e685b312242fc901b0a4e0b64499501ba316407a7e5c3f71f962d242cf8ee29f9717e459685271266407c24f82d98bce0b648424e67938e273c24485f91392149c2be85e7044a0aec7334fbf87ee274459a8fcb16c626248bf81fb044a3dac7fe8a2702da3efa7e5cf7d16953b0e7e08ec28e9f098419a90b708350cd63a783351f9540362648b209f970acc86d4f7582da0d0a768c24b067d3aee4898b569ccf45f41a24e3385760d124dac3f7122627423b3c3810839098632482608b43133430d457b857a3dd2130c57b0b421d9c1309137080e021c488817d1baa14142f983410522092c00f8027136a03326e7c5910bb11d9e3b385a1010e098489b839f0fae102c53d490786f6241c1314a7b8a8e0eb4810499b85b6178c15d857d0aee08942c8833f0bb225561a48ed08ecf192c3b3490783260b7a3b3c3f70af609842d08b010ece241c4aa8afb160629ea483c3f70af609842d08b0113361d9e4d98afb12d61d9c5818b048ecf17e430c876715f215ac553476788e61d9c1bd829b0bb216447718af88ecf071c45345a18c9615ec13085a115aa0e7c3b3892d1b9e407c26989069b9f242c75d892095ab44dc203817d1baa14142f9834105220eb456a824a8ecf373c3b3864b15251d9e719857b1b9e0fdc3b3864b07ee244c5a74767824a2d444c090c114320b343b34e33927a373e6e7812504c216841cf901b1c1f13242698aaa9b9f09842d0839f13a2269c269856521c5168670791771c1e16842bd83f72302399c7198b031b9d3d7609188569c67192c4724e0f8b420984203857b1c6644dc70789269c671684130857b080e0fdc71991251ccf46446ea4e33a26e2494707c17d1baa14142f983410522092c00f8ad5804e41ac4dac09722e116862bd8ad50b4226d47078e3303f6443a719c64b130d383e3258b5a936b04948bd45a18af62b542d09181160626d23b3c12505be0b742f1857d044a096412a900d06ee05b41a483468b430fdc2bd8ad5024a16843b390c12222250a3b3c125218228422d0c1250b7e0b347078fff1dc601f4112827f1ba20cfc888816d069240340ca80d312ae049488881c513021d9c1bb85a11dc1383e092918b20352b5648f89ca92db0adc7ae491f87ee2724771859f13a1246e4d3856b21d109863248260922b07ec7e5426184c2375448f896d123624544d8c3f7122525b62bd891f136225b456a808b07ee109a4d8c91f07ee244c58049318536176248fc2611baa26c4707864b126217ec3258931123e186a707c2611baa26c41fb89131259373e32588da9afb07ec7b54b0383f64212575c38d21f1274e4898988936345a44d849b58c9625fa4d8c57b127524f632589ce927724ec1fb918f135d244e294859f0aed129e4d88e331b9e24f2130c57b13624634253826115f608941fb8fff1b9e021c4898a7b1cce05f40d480cb03860de41a48ec2927b05f48b84261894e15ec4d8918d044a24f48a38260927b0fdc2bd82251362463425389b484c3) (ReplayFast.packedGroup 6 0x1354458517795762b048bb8aaaa2ab0b1c8c680370e6e031c1b78ed4a29704cc1745139858e12a4890c11905d115de4e889cb138e15dc32589cc8bc30b5c2f0505b809e06aa552c17d084e10948ca82cd154a3f2a824c59519d53ff61a2904906813cd615085ca9d17007c01891928bc3109c32385e0954b1264671801f23251e1e1b290f08bc346640be816d084a1e1c2f08aa515c63a2c58a8d5511753a2e2448e8b09ea353e2868ad895c72ba48d08b34954b2bd45698e8b091a2bc22f0cafb165e2d4424485e08f0f05f4213864b0f0e2a945718ffd0b2a3cd482d8d4f1511416e2ca83ad02da020c24484f50a1a2a04675879d13f13ff61d68083106a27e279ac2cd14022a92571c17d02da2cc45aa848909ea143458e4aa5875a020c40f89f9a272151a3c3c4250ff205e4041918e8cab030428f452d8b2a1814316452b8b2a18b2270c455083112de08c81a6884f109c0f244a782fa129c283442782fa46620f2c1e5139e079421289b305f344cc4de41f58f0a1e1c552816d22f60b4c16a90d883cb13840f28b330a5a109417c8427169e12240c5832915ce20bc415897f23223a440b68a65142e3dac15e81f903ea0b7458f84b70a5514b617c8b4f09122b9c5ab90c51d21109e7a182f9884a2bfa0f2c1e5084a2bd48998b1483cb138421381e50fee122432a8e8b02da299489990e312e244cc2448e8b00f6062c19491891e6a281c15e85e705b60b7417c852d03f20164295465589121954532816d09ea142c818905a8fef2b8c3fb915522411fde4bd848914ca274c0b68649044a3ff427a8b4d0a162a3c150915f04be164421185cc83cb45e43fb865509123a2c03d818b06521fec26b84c91e6a27e44198a19057a17fc17c82db03ca0b724fcce8b00f6062c19485f9140e0af417c82db05ba01640f2c1e5008a14aa3fdc495203e286232ac9f90caa12523fbc2cd22f212248be8ae9203e19562648ad88bc3452c27a4427884a062c19487fb0fee25ac57d8ad307fe469c580919b13fe0af42ff82dd05b607e40fa852b0bc215f412c84268a573a442f38e8b037614ac07f8654a33729944e9816d044a466a8d3c42512262bea32ac1710d3619528d2c12311454646573919116663a2c5a751a3a33e338a8bed17d1d1546862448e8aa33f007c01a83b2a33b012c10e519b95a62bd457d8dfb87fe37ea89cc5330a6244e28ccd1950a8d465e15e85ff05e946562f8853319c5464e0a08f3ca3232ccc2448afea14b020404380bb018a42928c5c0830046451a8abd125067d13362668e0f231534a68ad8737a2ae44e2266caf115fe133455344e1884a0e7c27083ad23260c9c8c8802500ba017c05e873700a605040ed8d290e35464689e9190a3270e7c7aa82cd231a46461d68399227200c48c7c39914f54636041802d19c5462e55f84c7163d460e2b08710862705541895181858e40428bfc7870f0a44e28bec16d22f7338c8ad8344a2ef143474851718a5245b62c98578a2d3448c4e75157818e092a8a7c86d09a226f2552c9c7135e3a2c4e549c193823a244384425884a2a942488d6102fa145c5728508954b10943238aa4a28f0d041a18085224940b6041808506852a961d483a3084a19248169065154a450e8979122a27b02ec0ed90aea273449401b817919c54196532817920c944be89784d109b22aaa897c89b099a22c2832c15520c92a965528b32a24b0b4c16a8036a247438c30d502da05a2d3a888c5ff0bfa27a279ec1a71e7a06aa871c5fd0bfe281a832c2cd06ca184485b831ca0b70b348af83650c220cfc75f85f4a05b2aec2d08b1a884b10947bac4911ac205f47a4c5091d1b115428f4ae5875239f2552cb5315ce2afc1ff8f48940314a42cf905b1db5264e8a784f492270ffc489442593262d4459a83a907462ba456083ff084a118c5aa864b16ae2c842d0c5fd0b41264e4c98a01154a2cc42ca83a3156e41945998a8915ca353e6758a0e95cb2c54301902d21e12a961d48a0113262b941d48aa495cb16542bb8ad915ab14346a745778b2a0ffc7468ad50aee08941a485e1068605b47454a758b2a29d41ff91111eea18148928a8094eb29d467589f8954b2b941ff91229403264c5978a01169e2a3c58d86030a1a4454318912f142528065a683a3157615b450090e29327192c4c98b33074644e455b49938752264c325891307fe2b9c1d18aa52273159476b49938c962d3c80f83a3132544be1a490f0a24b14343165111942a283c2ca902b15aa15dc11283490bc20d0c0b684f89eeb40ac56a822506923dd48884635891a18d2891c91316a943c630782cd067e0d04241817921e13b7e2ca8edea2230d5450784fb140d2b562ca85770bb618ba483c2a1120d299616683650681274e1668365067d129e6ea8ad5094d255e12d82de91cf17f430c48c992f62d14130cd7d142508de11b88c90ecd08de324823704c22d443258b4f203e28041ce8aba9193192c11b8261119244dc4738a649193192411b82610752232230fc5bd0bb108de32582370ece255c4e786490c3d26d60fd85428c3f09844ab89b50c3e0fdc84281fb13a5443e02680e9014543162868b1e936b09844ab83a91691255e3248957136942de241833ea04701d41114ce3868a0d04148824a92af08dc4ab87668c3f187c811499b868608942be495784c2)))) (q (q (q (ReplayFast.packedGroup 6 0x264e120852f0b1e162c4bec4570d3925ee22c83f4928700ac2cc491f9aea382c1b98e1e923705f428448c98b8a196a431c0bf06dd1fb610583188ed30dfc1e3463387fe2b6a145c28b06dd166600d81411b410b66060852084c30d5484141fd8ab6164c2cc402984c200a416c81fd16920be658c84d1117d0b66130802903fa2d248098b1884c30be416382d9139625ec166826085b30be416a82d30be60b643f68633098a12cc09a88c916061da43b68863006e13641c9896091930b6417c85f30c66131425981350fda0b1c169886d22fe13641c989a68c6718cc3f6852705f20b344da88c88c670be416387ed059a18ca3f6c1fd05f20b1c48d89ce85b325f43f682f9059a247c581896b128625d42ff848905b125f63f6852705f20b3416382bb131a26cc2ff891f1e3e271a48fc97d05f123264b88a7512851906871861885f3284c4c982f90c822cbc0148b1b119241945a8850d123d264e4c98c4112e23a244314c419606284a53ac49509a2218a4c9ca1303fa24544bf491f891a2cfc1a4899285f30be462087ec85f30be43f6891f14273204509914f14e932068088c809a5305f41a04c81942629d4620c57d15e213444534a7594ea407c5094ae390c63c9c4b54ad989a2231a53aca7514262b64808914e95b329d450982f9201a2c0253aca75202227440fe906522d129d650982f920262c82509c1fd139e40443f649af8dce1aa2320c17d068212446b0881f0c8226ba3f6c02903fa2d240fe897f0fda273c0fd9085169d25f617c85f3103d1fb60fe8b4f05f22d5c1638a0085f30be401487ed15f244cc58c48338bfa17fc50447f9892a404c50447ed85f200a40fe8b488f0f3cac2324599a17e172c12a87f68a5709cc64044cb844a16442bc42f9899607f4295859905f2419489989711afa281a17cc4cb03fa14ac17c85988c6712544c6459983fa2d3c58f89cf0b32419450b4599890e149c792452b95fe2bc42fe90c90a5512de0b684b68a5b0adc23c85d88997132c2969065224615f626b84c9116114b626581fd163e0b1c46291212171132e265852b8c922bf2265c1fd15fe159c57881fd09ca41944538d2913fe1c8c0a58d2683fb00a40fe864b168e1fb459684cb142207f40148b450f0e2d2c2ca8b1921e2143430183490c65132e0fe8029151a192c5a38b450c8e41245a541fd83fa25ec56c89cb03f61fb45978f6b14261e1c5a88b1b21e20d2459f4321859a42dc6ac41fd83fa191c3f6832121e20d24325852d099614ac59f8b1d210625c2295c52b130114b654a8a89167e2a02190c64b0a5a166482683210afa16546758ad5140d15f650c8d7d13a114b654a8a8915022a444f5850d0a5914ae58189d089972c545988edf16690c864e38d7d141d07f616387f9058e1fb4265832103f9132e4ba84cb12d507f63f681fd0a56191c32590932106097453a8ae3160114ae7c98a7883fb192c32387ed0a5615f40fe85999302250c824897c8afb0b1c190c32105c507f63f686470c9614ac8aa8ed5044a07f212eca0f06aa2cd20fec4210a4e062c856857d0fee424c27385950b32097480781b3106607f40698ffb188145563258349215b420c849cb55142a2cc48a08b1c8a572a545448a811522180c286852a899725c443184cb1e853e4e5408f9309962242826ca151afa27327c9cf4315113d2e2cf859316a93c9615e8f4a8c63142c3184e8b87fe3ffa694d06102a600c45fac2d519c52b4e1a49082954b048c16f49f9864a18924d7d09319c520961fb8ffe8fdb191c40f85f309221fb240fc17d1e9240923f6c17d0fda3ab41908ffc901b101c28f47f9826e41323fbc5270af11fb67458ce288db11b48b3473780c63e4a26ac17d2159129e09190c0884f0af42468f4a884b0e2c1e541f5834e06a4026814083cb135455584cb113500a60f284270052191c0be8425094e2a947fe85f31e910796014817d058e45ea014c1f50c8e00a40f24577890e2c52014c0290ed227e2014c1f50aee191c0f282c7231a19241d687f7004e00a441287c70e6e0a843f647f783ea191c4fc81e48aef07d432485768fdb0ddc1a48ed48aef07d42bb8647084d1f7e84780f701960ae22bbc577084a07d43ef8b2f0fee2bea3efc4250fbe2bd45698afd07fe43723efc5770fbe3ab418f8a0f1176135c24a47df8aee0b1c24487df05d2046479288a48fbf15dc3ef82c705d204643fc87ed1e4e218a3fccf2711211fb61508bf48fbf0b1c17481191e4e230a2bbc2c7084a1f7c2bb45e188ba14622bbcb5312fe2a4c15085e1232107d62bb839f03ea18540f282c7084a27e48bd87f90fda20344d7881e95c726045a882a115c617860b691631a6907d62f081f5138e2b6459941f58aee0e7c0fa915503c907d621285770bc22b644d9848903e92fd61bb834917ea468256cc2c70fbf0c9417145778aee07942128d290aee07943ef8ad915811f7e8aa85f913f245ac3ef5155905a27e2694c7d713f12fd60b68d3495b3014c4fcc2c7229646344fc49af82da46822bbc5e10aee0eb432590a5073226bc4e889cb0f0a449450049af9a520b1c1a281791d5a29ec190802722a915de2bb85e1084a26bc5698ae915ba0b1c24491a315b205b428684f48aef1784212857722ee2bc457d8b0117ea2bd28bbd177156e135489c5177891245dc25084d5898e) (ReplayFast.packedGroup 6 0x28de3238326931f036c0354957869a0dda41ac15b02ca33da416c5ed0bd605f48009024898713945c3448f81fa123c26148019a1e2e245ee47c78b0a1062393c72710011e760ad815917651e162f885e906311c9e3c2882d0bfa1c9c26887850c3620b2329c65300d51e163c28b9b0f391e163c2880102961c9a3c2c06100ba1f1c3c287e9864a087a3e3cb9b0c8e1f1c3ce903310691f9e26087028fcb0b0c1a582f48fb71fdc11282668faf090476a47bda0160904742436183720d8238dc1590e351e9e2c291588ef7035466346cb81a61b2a102c05904090fe603f83f88d8b015c362435d83660d7238dc1b1175d1c0e0af8c6307a61a3c3818013000a3fca36dc95706f519be0288eb70279187e02480748b33237486c431d80a20eca143c0f51e3902f66698bdb02b63432029c0bf018216e200cc0190a8e17c48a5913d1eaa421200cc01900a6017e050917480a700641d48019075a13ac143802500ba017c05e814103b61f5c3f380531c1e327215bc083010e1422143c0190c3e0eb446e83990b32151c2f7852f050e26d40bd880d0a110a1e15b824f0bd217c42f7859909d613341e3866f0e36146c26680fb09d610840c582871c4e38f47188d45088a0df427781bb0db50a1e14381051e790a1e08b828721920bf43bd42878232146c26682ed09d6062c18e8ce9041a084410a87a708623124143898122aa2b8c4ba47a78a3613340c584330bb20f840d185bd162e10d43d38da71c0634945fb8d8700fa09f477b47a7899a28dc7df8b568e3740fc58191648cdf17a42f8802b021a041c33787a7041a1c6c1b683168f4f0c74864877b86da01d4157821c8e3708541068f4508660f840cf8b87113519be81f917d22c90ade19382b7017e0abc81142b7864e083c7e382b7043516662cc80368c3f006446e8029075a0e64063861f081e375c48d84991ba5187e30f8028812f025c219461f80320e641d683a90c3e1dec3eb87e700a61c6c0918f270fb5187e27580c70a5e0ca446e818b1bce00dc0bc8f3d020a2c6c266851b078e184c17683011a1a35147138e3d20e6130434c868d21f9031e041808501863f048c5401991ba006415991610a8e09bc04285f10bd214c4297804f012a3f8406380251e3e376478b453381ca029a143cc8f1c0638546a88e5f01aa19ba064c351131d006646e9179003244f48048287075e0e6c0648d58850f014c3d340c98192006480483af09623d340d6861f017e45ea064d04122f2402414382b700320e6c1d780c9078611f489e9189025e12c403a83e10f4e403429980368f4f1ef43f287e921721e9a064c3af07360314064900d0a6603241cd83af018a13a46ac518d8be217a418b5189875e0adc8bd45338a6645fe10581f28fb3134426c87d8a2f7029c0ed81aca0830abc15b80190a8e0ebc299820f1f8f0c9c03a821e9e9b029c8208d9298cf1a5c32f487586a221d200cceb722f2402400c917b018241242ec8f851e9a06a476c8fc718cd45ee8bd80192012426c2a385f10bd23f840258051043a06b4106861e80330adc84d82af056e151c2f885e91fc2006c00c8051019a45f688181aca2f745ec2a385f10bd23f840258327044545ee15785470be217a42998fe1041e012c193821ea2f340240144f93875e3e4a78fcf1f006d45de08581aaa24702fc0ed461fa2063d3430f50cd80a205027a2c46f1e8940de1688ed8a063448c5514de7806e05e48a34c9f835a06a40968de697872f0c5d48c9f170539f612a83769bcf020c01b4de1a192076a6cdc083010a0d126c8cde1219a36426c9d0490bb1311e6238de318aa096c6c94d979db206a2633d0310a0640dc73e4c499892379c63382591b353126624825504b6316a624cc4904ae365a49fc35506a224fa8b5cfe30a0d26d60bd89b4850f0a1c1264d498a3e141a636c287051a162a627cd9d18da096c7044b179af22f9468a8c4f1a9118ce58b8633164d32765c3871a89a728e42698a44970f2e6465e8b8702be32725d7c0fd029d2e665d78b9902ca33d25d7c15902b62eba8b4c29104a1459e2b98230a2c70e3420b515b82aa0c628aad0c51665453e14c85bca16f42dc4c450338c0a40ca891ca690696289a6e9cdd3006d031e755803708fa031c30f4e419c7a18ac72050f1893205ec878912189c21422878c5030a0a10640bd8eaa9e3f04bc0bc8f3c93c7278c78f49db86a2276a536c03d00d128de5368351146d438e08885f4a19302fc1b650b986a2426285bcb67045629a25eac3d107be2f52856c5470be20b8a849c58f0b5a0922842c5470be214c429982e920cb04b401b504d85920b2c01b4f9387363e4a806c2cf20193e160278f84a09302fc06085bca01b0b4401b4fc78a3e117422785d89f2704dc76f4f43892214240d0903c9e2f456c78b85d89e3f28cc1ad89ee9e2f3f1c1284edfa1be0ba416480368aef12847a185769c1704dc1754dd98526456c1284dd18aa237626acc493006e04bc2594c81814210ca51bca370a1a28d24eec35106aa2772620ce1b1c120dcc6b8488b8696222a57acaf10a1a2bd2597c8bb1457143445849e794560d6c4f349e386aa0d444f14b1b8212042c2fa4b03a20606a253ac1e31e2d284e1a8881a936b126428249938a5e09042c5899302fa37441a182990c863f024c9c993048238ca4d3c6b50d41)) (q (ReplayFast.packedGroup 6 0xc8c2a8820f19611cfe00d802b02761cf43e8874123a2430439f47d18652030c015881502a60da43e84815810a0c8c3848cc9065633323eec3d90fb91f463d1832b0fa11e8e0428ca519661e8c64b47d18102427c65b8c9b0f47057c3854375838e0dd2384c0c30c8e2f3a329c3d910890d3602a8087010201dc04280831b5a34e46268dc919fa371c6c781e101a200ec08183d906fa194a1a3c0c521761462196c34d068e475406287090c96191c28f91d11f6e476c04387750eda031405d847f01860db42db8081010a44fc19687a30fa2152c1428df91bca315c6fb85c101ae3bf46ca47d1810e020403b8085010637a469d8c5f1bfa37fc70082770372035402d843f07a2171c2118f46865b020c04385071f6e1dc43b687d10c02166c19647d18f7608ac4254775873e4292196c08101061d741968c3904ae34f23aec7af04562052196c0c306da021c3d8832b065a13c472c4709a3aa0d348ed8fb7018a030c42387730eba1dd43dc822b0e121c5e38b86490b791dd68e883468ebb47541a691db0ee63edc423834723a21ee411587d10102021410a8d908e2f1ee43e980c3010a1924428836d0b3e0d446fa4709a3aa3edc42380c5018602142db884d0b2637f42a88db0869b0d1c8ea8fb7010a020c3ba8709108e1f4c3ca85bf05661dcc2a385f1068a1ee4115884f069a084c10b875c869b0314061808100ee02140418b6f17422ddc5e4854b087e2f447f785bd179a1c5c1e880d708460d3c1a68f46909f021c0428bcb04262f1a3eac41d171e0d2484c88508f2b030c05d8081010a40e23bac0c301760204042864b20711d766d585511bd50d1e3ba91d501860204042802d041e0d1c855884f23b21f545b78b7304b21d743af87950ec12dce5dd855117692dbe5e485511779213e8ea80bb018642ac3ba8fb700522f141a3802d041e00ac00d813b03a6020404280830faa2dbc2a88bc91776213c5c24b6f810202140418bbd176a2e04427c25916de1cea1a3c081010a09b410b829b018602ec15c85470be20d1c32580c306d200b410787a10fa61ee41a59188868f030c0428083068e0d241b7864706ee1f4a3bac77523b22f14061836f0c8e030c016820f232121165fd8cb88fab2dec2a88b748fa302040428bb70fa22dcc12a8b788fa3095c12c8bb88f2b1e541a5855117811dd63ba91d48f2b02140418bc917c62e923bad1d7205a1e543ba87d08f4702040428c468eeb3edc06280c301020214323864b04d616e43ea87a3109e1dd4425834b0542378a3eac351108a1f543b64845810a1dc46d788448fab0d44042905710451f4681687b08f2b40b43d2879523b61d847db87cf018a030c04286470c961f543e885bb218d378e1158de2a3af475c3d051db810202141344db59b6a154470851d78fa6475c1a5902d0f71475e040808523ad47660618368a3af09a46238772a3ab20c432588299052156c40e4daf8b3e37d25e7d1d106d92f1e04380851bee15446d74b8f810a020c1b2841c8e2f189c1768087010a2f2c5e38bd1087e0c2c3218b8f179e040c0db84c109de145438b8b86a3a70d4476d51d1859a366a8e7c087010a163a8e6c0c50a3d472e32580c3017602040428223207309b415c4bc5810a020c81c47718ee2211411587b6976f2ddc5db825b17892f8e1958be2a39308748e3d10904dd471601984972387060428451c1873a44ba8dfd1bd047a455a8dec03702fe451a7dbc085010e3eda43cc241171a21a613682c181d2029208dc2c102360b72429c86910f2049442951bb89fe1462374c6cf0dd13d667ac8c62a37310c46a551b788463e0a8dac2370a0546ce495812515fd46c62b088caa35f21cc0fd88cc91cb246409188e4a35b270c09188b6a35703a40d64b2f965e231a05cc0e3017146a613389551da93aee1a58ebb1d05469e1129186a34716443fb51a1812a09ba8cdc34b06ed1f6e14d87daa33305142845195847a0d127d2c01f1f49464e1e6912e9baf103c6eb5191864e086a8c7c05501b609cc33d4027806a00b4013801f22ad1b063608efe8a67011c299518b86b60b0c19750b98b2a15e2696d18b1a5a42e27efc31f1fbd462e0c990b8a313385c2a88db6a2f7034403551598366038433f50fd8526094265cccb9181d32be60a8caf031e32f265cccb9031e32aa85ccc3d031a30b2696c1911a5942b641f877303f61e42338c6ad0ce141ce35386c2997f32fc0b5815f1a194116018813aa08300ec046414f8206053a81fc10302e5408e84a8248a003115427f869c9fe70cec0c24fc789da3e8e22a869c9943057c6504f5589da060a360c6c105493bb613b8eec9e9b0ed4019813a9e4f00ec0344c95803a3c9a5bfcc9502be2dfa7a2c07d00f630aa05cc27901711ade0f082550d6d3c9e01983b49e2f03840e64ef780920502718c0ed03b5385622983870795383e54a892d038e231a701c3cf08c9376628485051ba70e042704da7a21208626a8c40f0a11349619290ac99ef115420b46f38a2205cc34b86f290b324ac42c8e89123933a6740821a998f10b48224c9d8aaa1534715467580aa19d2633c03d01fe063406c817318ce01a2647c1bf09722eba479c0f100ba23ca631c43f06fa0f025fbc3e51f612e6e07f81af02e52e260da8f72970f06fc7d14b178b0a2752581c52f0b152b8e6df82f11c35) (ReplayFast.packedGroup 6 0x1c4c44147319ae22ea40b18cec8e5f278c81847258e1e27ac1ad8a2e8e430364788471f88720f3c235471d81a23cca0a1c05102851c6606e83dd08d63cfc03447159e56119a009c01307811c4e43a88768e1f0d441aa89de8e1b044c0c0461f81e2187a385c35513b5194e5028a49069629fa2fcca51141a0d2c543456d81de13660258074869b007c01a83b6868f14a485e4227826e36820ccc7fd09922012011c0230bf2194c11381990e12158440b41998e4a42ac1a383291f6e17e43298199044d0d1e0118653069a2f143d783470e821c543d2434d8046136432982270f061ddc38491130e1d008e329802b003613b4011834d215e04ea011c0230bf2089c5e285610f6d0d363298081010606943928fb70bf2136438c87208047194c01183290e4a3edc2fc8227215606662b08712804717e426c865300460204017801b005a06641a6878f193e1d621a6c1990e4a1364329822700460204017802b003600b42b6834d0e160e8c3be470b826e0e8c3a2419982320ca4392802b0036062c0b7813d21560ea40cc870b0e3e022c386470b875213b47db871d0e1642ac3b047258bf220a238ec1c703291c4e0408083034a1d643b88ca48bf3194c857865309b2089c2fc87130e1f1cf485d87810e3a1c3a389c6530bf21c241138bc50e4a1cbc389831f1d9d1c7638490bb0c2a0204041871c8e2b089c3298bc50e121c4c85d87ab0e2a04840e3831f19691c4e38490bb0c2a020404187130f561c7438a47138e12030c1b490a121761854040808306961e6c389871d89ae1c72397c5f921761d2411391330e951c963a18ca5178a1e9439c8fb721561f3c11587608e171f3c3e287c10e661e922fcc70b0e621d4c2fc872521562f143b087cf0f8a1f043e690b30f491c96329870b0e621d4c2fc8bc5010e020c855873b0e4a259c3b787650e1a1db43af47258e5e1c943bf472f810a020c3f587a90e3e1e340b781c71a551c96040808301161c943a3872f0f6a071c0b78c288e4b020404287250eba071c61d47478116021c04090b307fe1c540e38c428e771d343a087550e8e1d5c859873a8eff021c04188130f661cb441d876d82de071c1ff8d328e6708ac3994739844e15743e645f9978a089c04380851faa163439c85910bf218bc113855d0f660d443e647538e621364113855d0f151cc638584d90ca600ac00d8fb70e6204ec39047319f6e1c2c85588110ea61db45e2877f0f6208ac398478d8f5208ac3f9477f978a1fc4399c08701020214041808b18b230ac1ff816f0f691c863c1873d0efe1e341ff87328e17021c040870b08651c76272871c8e1711cc385471d986a32ba385c2270aca1f8226cc2d70ca6089c015801b0e4242ec385818b02761ccc26c879107520e74396856b0e391366385811f044e1c8400d802b05ae062c09d86530e6613644d84731844e208c7db855d1039136685d822723821e4426884d9044e1cc42ae88068f23089c392871f07fe1cbc7db87908e67021c040808319761ccc699819318651c2e32982270f2642bc38584d10e951e4e7df82268e430b5c00d802b0282194c0408083034a1c8416e82bf057a24cc3d591d10f351e462ae872c8e73089c2ae88428e67021c0408083197632b2398c3a30fb21c7238cc2270f1e159c2b6878b073e1df238bccd11986332c66480e30d6d1c2685d8023010200bc015801b005a0d3609e8c9f02810d1e0118081005e006c0168c9e865b031404380831a91089e11380c5005e0f2a063c02f0036031a113c227065a20c4162831f018a030c05d860f0e123c0418b432d844e2f14061802d041e0da419687b90f4a0c9432387bb0f264622196c227065a01941a683470fa50d36061802d041e089c5e290a3065a01941b483470f420d2c399834d0aa21c646894347818600b410787e8844f0cb41a382270fa508a62948593045615e2113c081010a089c88c832d068e1dcc114832d068e089c39c8087010a020c41f90ad0e2e211c85388510b1a16448e987b9083a0d2476d4717865a0d1c3b98739010a1c5c3dc822b1b2a152c3fb4717810a020c3ea4229865a0d1c7db8847044e1ce406280c323a21ee41158716844f1ce4196834700aa031406180bb010e02040428083109a1e443b982b90542156c41f8fb7108e16dc2c98e131c2237a469e8c691b6a10fc1be822b044e08a4068803b0e621ee4682830b08391e463ca91da8eb716ec2c64739865a0d1c3c887a10e661ce41fd875a8e730cb41a387388ef335ac0af8d068e7f056c66647398f221e8415e90b51b411c660a58808868f0d1c39f8719227a030c05d81d31cf2006c015813b02a6020c3bc86470f461ce40ad816519c91ce639c83550e251e8e0418ce72142056c3854779810e020403b80830f462ffc6568ca91956328c068803b04fa06cc1ec843f0ce91c66015873f02a60d1c032913d0e321de405d802b0036020c09d81d30e86047c5bf8ca28f270d441aa87928e7f019419191ca868f44f41a346538176076a1a3c0bb03a6006c015813b018a030c05d873f0e423c0485d808101061f2c26f83470fa21c2c329871c8fa3021c0ad8165106a33cc67884ef0fb91f2e03287cb02d22e623e5c64701860204041870b0e723fc4389836f0e320d54697473f803600ac09d808101061cfc422872b0f96030c01681c7196a))) (q (q (ReplayFast.packedGroup 6 0xcc291843508b2114c2268c171822304c0df807f102a3c3c25c8c1507ce0f1a2dec98f000e081a2dbc851183516a61ef8c188b071fa460243618d321ac40f182f1040d0aa60198361183616dc154836118360a5c278c78b18090d86154836118120a242788c0486c30d8460782a90196148e01983ca86c3213c602852316d601540868bff05520a54606828f180e205c1b080bf00f602b407d84470cfa3bc432c818b0b060dcc0e98c008b07205c3f08c188a4704345ff82a9109e301414a8c0d051e301c1958c0d0efa30041b988170d6e300a278c2a9019600cc1e5874686c30aa406580bf021a2ffc012802b037606e460b8c0d1d4a0a5460d8c050e8e0bce3e78c1885530aa43c98c0c85df10d407d803108b6117422b8c0f182e30442778f6106fa18fa154c761180a01640868bff00f6043c05680fb00620d240dc887511160aa434d82ef086a116c22e84570cfe303c60b8c110dba13bc7b0837d065621dc20142ef8056009406682a90d3621d4445810d17fe06e41a48761180a044408780fb006600c42d4889705de30443da87ab1d4e301c27687cc85df00cc43a88970fb2303c445810d17fe01ec05681b90ec2301402c810f022200ac01280cd0b5219fc36e82a90d921a6c1a480fb00620df42c187ab0b7a301c313863d06560d842fa817705e60bbc29184f08b0701642b8840309da23cc2fa85830d8523ce31e8520912f21d4445810d17fe01ec05681b90ec2301402c8033021e04440158025019a16a433f86dd05521a6c1a480fb0062305c44b8c1109de3d841958c070f5615c4201837d0b6d225e5ff87b50a0a107a3dac0590ae21614361ca75180d16a62d48c17088a16de3ec8c0e8b531f646078439182616a421f8c108b5316dc23b84e10b52147a154c875111604345ff81b90ec2301402c807b015a19ec3d08033021e044443a8663021a2ffc0dc807b015a1d846028059111619ec0158025086a033444b8c170d86304c83e8f5f180230241b982a90b7e1ed4607843f182216de2db85bb0b0218f42fa48978876111460787b58f6a4412445c0250056033c40a80cd08a2304a43bc5710f56301a43acc1b0ec22146602884f8a9a30623d5c34104a11d863b08031041d18fe20183290f5502b60188271015a18fc107484d970e147c60b4805982641f40788c0116d6057c1ec806e8c7f02b43f48c0904ee2012141cf61182105460a88eaf18c502b61388025005600c4602828304ea09ec60d8c09180e2134056824b056a16da056cc0504f6301c1408c0d015a0cec4268283183618fc60b87958c861ebc24c85208c7f301413d8c070506306c2c28c110ae20a0460680ad06762ffc1948275181200ac138884d00ba2dac0128f39180202dc07d803309de3d8434c869f1e261b74201800906fa303c7fb9105182a0f3442240ad980a09d4604802b04e2213402e8b6b050230340128f3918021e54609827b180e0a0c60d80b7015a00cc018825106d2407416886430c7e305c08887d917fa1f9c607484d980a0a0c60d845b0fab1e2c60747958506306c22887948c7f18fc2c185f48f273c0c605478f837e06ec3c746c7836a1eda1afc627180206c417680cf01763024032815f01f2302c17e8c0d0faa0dcc1af87930d8d212e21b846487db116c1f683c8908f0a3478e484581b220fe0b58068907709fc8b3483580fa09547704829804201d240ac0dd01c220522eac5d50901208e1f28ea8903b4254128481781be036c40acc010efa2daa3f0c2790fc1204e7fb8c0e900b1d7460643eb982630441f58ea88ffb1f445b547f3807e300a3f8c7e918111b065b58c0d06e609dc06c8c030d8209543f5ce81180d1e4e78987928fd3084460547e18b860aa23e2c7c5181d1f3e0318023019a0a543e78c048fbb037433a47d988b60f2a3eac277050a302460d80f708a23d421a9c1d106a60dda3e9c0f31f9d1f4610a8c0a8efb3a8460a804b183203b403a8e9507d2304c3be8c0e8f9f008c2a8854d181e3e5460d47cd865605da185cbfd061630323e5c10f21c51f167fb8c148f83057c3c147bb84e609547c58f2e8f731d7474047b788763a6a3dac3cd019e304c83e80f107d630045b58c150f6705ac03747af8c8616147d447ab8ae2094202ec05d01de03323d4c329031606023d2c1b304ee1be23d1c07d04fa19e23d0c439086e303c3cdce1518211e5613a827b18123d5c60347939dfe300a181cc0b06062ff23c8c64b09d11e3e5fe8eef17fd1e361e88c188f17154460c4749837e06ec3a48bfc8edb03b483e8b6b0eda00fc3c0478382a62ff23a6c4450e9a305a3c0c0dd00d51df601180ed00ba1df41be8c110efe115c2a88c05052e03323bec77d0eff152c60d477d81da1db421c877d0782154425d84b5180a2ff460b829708ba3c023bec6d10dc61db421c87710eef302410b8c0a8ee3038c2e3846a8edf152c60c476d87a60f3c5b58ea118291d9612a82a68ec30c0c605475f884a303a3aec2fd18151d66603905f17fd1d5e215913a8eab3a943a9c02318311d3621f84391822304c04388f28e972ff483f8f4e8e9341845ff47478aaa303a3a2c09503591d0e16190968e8334b4653473d94422a741a58a628e771cec4f6835b14611cee1aa835113c11ce639c894112960d6c4ae4739927e25241a589508e671c4c44588968e27) (ReplayFast.packedGroup 6 0x1b54333835e86c309cc3b2430b861630221afc3d30f010c2e60c8583004615342a88c1b181e0bc61468736855309e433c40b58eee02d474a8c12816b1b2400780b518320aa42a88c0e855330641548c150a9a0fb460d42a985521df460081b104ea016460c85c7102e0f6c3db8c1705b30fa47d842a980fe1e6a143cc1b08ae304422e8c170f1a0df403f805b102a10d410181e91806301c1398287106a19f433c85c70d761b4483183c10aea12fc2ac428785061d220bbcc090b8e205c22d8453183630440bb81e9180641ec603417788a6304422c8c1708b6306c40b800f041e0a0c3fe83df02ed0a0e0df81c1061505de03f8279086a19d401c837f1d55052622c8f9e822f09d440b800f1e261ac403785bd1fa241fa05bcbfd037a1d2a05ac15517f902be0078154815b03dc423402598022dac0af80af016a02dc0128061180a02b46068f7705da1a42056c0af016a018402ecd5b180900963a98025051a3d7a012cc0116d630240128435019a017460280ad022e0d7c21a851e822f2dac0af86c0815b10d47c7405d8e02337417686b6804b0a5c14c8c0519ba3032007c0330a46303c02e8bff022604540078435088e111421f8c1b182e304427f841f0b0217d431e8ba6801f148c60784f1001e305c012828f180e0a5c60d807d015a0a24604881705522ff402b8295181a06f433f86dd022e032c28c411780ba2ffc2918c0f09da13fc7748c10804b003c60b805d17fe0aa45fe80ad01f60094015803102ee05241b08c1b022e117410780cd05da3c3c0de8c0d0c860b640bf836c8293148c607828705522ff4178814902960a0c230800f182e05dc02e8bff0226148c6078057015a03ec012802b0062045c22e820f0df219ec066865d0d1e21343218611062e300c10882150eda03e21b0c5230ede303a178c2a917fa003c60b8177015a03ec018836105e206f460680310eba083a1b0c00f182e01745ff807f18220c3622a91ba85e31b14176820e8507003c60b817700ba2ffc2918c0f05522ff402b80ad004a00ac6098ff5089e300406681b10a3213fc608807f0df219744028c1882ef009401580cf102a03342278c12801f003c14182ed006205dc60282ef852a083a141c177180a003c14a82a917fa06fc2918c0f098201745ff8115022602b407d803105063c3c03e807f180e304419d90ff041e161c18685f48507148c607888b050d003e2918c0f004a00ac2f08c0d001e148c60780fb05522ff41778b870d1a05dc60281bf098201745ff811300ae02b40188f0f0f46301c1478117041e306c18b86110c56202a007c2ef0a46303c07d82a917fa2e1c34986d502ee30140df84c1015a08441418c090782205c0078f0e85df05dc60282a917fa06fc2918c0f05da1fa46048c0b102e08541418b6b180600fc2db4283842a30641ec8b6a822f01745ff8033006201f403f8c07022e30420bbc5230fa9045e22b858504a205fc20f405d82ee1d1c60d8117180a0aa45fe81b700f6148c60780ad01f60094015828d11160a0c066805d01e603dc5b58c011826057c21c86c505da1b0a141c74718360aa45fe81b700f6148c6078057015a10d422b845d08a219fc6088c1718261b5414141778e8e306c1548bfd036e01ec2918c0f00ae02b46048817080619fc36a817708ae11742288c11182e304c141c37d09821e341e0417798120aa45fe8117180a0bbc1788c0d05da05dc0b68033003a0094015828306c21d1c31c8c1a8507148c60782a917fa05b43a38c1b181205dc17782ed022e30141788c0d0e9a305c260802b004a033440b81b7015a01ec02b84030cfe1b3433b869701f600cc14186270a2a13b42778c110b0a107a141d04906e2161419482828e9b00ac01280cd00660074321910106e244943ca834488070aa45fe8117180a0bbc1788c0d05da30240bb8747183605b42918c0f00660074012802b086a111421f80cd182e304432191010b0a0d861b8912519fd0bbe6048177022e30142918c0f05522ff4012802b05de10d421c874d019a41f45b5870118010bbe60482ef181a205c3a38c1b05522ff40db807b0a46303c05680fb1e1e130460b845d1f1d0bbe0bb88170e8e306c08b8c0505522ff40db807b0a46303c02b80ad00620d8433b8bf10ec21e2c34b86d70982301c1948c1705de09442b8858518220df47f2840286c3148c60782a917fa009401584350872033460980f120fa2dac66e8c0082ef205c3a38c1b022e30141548bfd036e148c60780ad01f600cc06582990526303460382f106560d843b08177088a10fc2768c171822107c2d885208e8f045c60285230e8d045e2918c0f004a00ac08b85e1819e205440b8c131812211c14341178a46303c08b82878ede306a08bc07b05522ff40db80ad00ae05b4143867b0d1e148c60780fb00620a5c10782ed05a22e1c08b8c1709321782143c523181e0aa45fe8025005600c421a8447088a10e460d8c1718260a5c1438f5f041e033416880f1022e2dac24c835f05b11e2e1548bfd00f606dc07d80ad00ae19dc34b835d02e23db4600476185522ff403d81b701f602b402b86770d2e3f0c195818b06ba075c60046c98fa23012361c2f10d6f3ddc60645238066148c1e5463f8cc601ba2dbc0ad1d02301c03e86748a47148c17680310196116c10785b68a470aa45fe80ad01f6)) (q (ReplayFast.packedGroup 6 0x2d9236acb690b262d9a364c77917a5175622885d48d8b103c2c7858d0bde18dc28146c38116098a360c58f0b120a4c2dd41e583ca2a9c45384cf15e11af625885a883e7091c0f946b79aae33ec0af8bbe8d63071c76946af817217bc6a846939ee2163a348c3f30761148614c8643035211741b6817d0a4118e621c87028bc306c40e645bd82ce3c5a2dbc16518cd16ae08f812311f916a6028916f076d165e00f80310279160e0188035233e29ec1db4581888a12d41e086e909b515f61a5835b14e515d622090768a4706a402681a68a2b3d948a7833e89e3041c0c144bf9c1e075c6b8445993ba27a2224c58f04da115c83a4447a2aa2d5a221c05d0aca158c2af8b5e886b00d4124824f05262e5a201c53701710fb6120826c87d704cc00743718c1e18921b0c5ad0b550d7e82682e886bb071c1bc435381d208821a7ce1f1bda0cac6a3431b8bfa2c52185c033004204ea181c3030242048c4714303922e047c4dc42f78e460bdc26b8af08603112c216841a85f7021c22a80cc85ef1c8c58f42f39a1633440ad8bd88553166c56a4297852e2312153c2cd206d02f605e82a7193205a45c842a782c605745c142978afa229a147c5eb0be60c5a143ceef09d2183c18b428387fe13da13dc6690cba1af437f917b08c60a9a12ac0f71d3d081e65f8730840b0b2c09682e883c740246ec41df85ee12e4764415189a2407a0a6c2410b1d051e01b8537048e02e208bc139001d02e6207858e816f04e417440b58be217a418a40b38876070437c40b181be0aa2057c7130e660d541ad888480c70a347e9406181c23f7202ecac30aba156c566403f809e43aa012c5b30b76115c2c7400581b21f9a001c003000a30140128c0d04ee1fc2012c00500ba3012006d08b0e8a3af2002cc0b000609ec6038281181a001413a80af17fa02d45b5800d1802057c05980cf180600fc77f86630d4e009482f8bff06a63bca012c003183200141408c0d01820c0417d85510ebd003600280f31812000c13b8c0d04e6301c13a87b91809000e0028003001a1e8483e400d800602d4030800501f2003460880251046303a006c0af17fa02d4221844100190186001800501ee1e846094025815e2ff400280b50872111c2228c1320fa003660d8025182d000e0068c050006017600280bf18160bf44318369146e003e16382e8801b02d45b58c0303be001406780bf0006018432e86af040e0bb400686b5001e30243dd8c07015e2ff402e905f040a06dc5ff400d9806077c030865d0d5e081c0018005019e02d45b58055028e003437c4061980602d45b5803f015e2ff400280cf0182019c83f815f180241f41af8812801b01f403d800d180e2ffc632820680bb02bc5fe8005019e02d45b5807d00f602c46038bff18ca1a42007c003015e2ff400280cf016a2dac0798c0103621a44176800f00fa01ec3ac400f815e2ff400280f3180206c407b8c13019e030405a8b6b00aa1be432e806f00c20f4c3e24003815e2ff400280cf016a2dac60681bd000630240798c0102be01743f88003816a2dac3f98003015e2ff460681bd016a2dac02a8005019e018c37c865d001e3bd43e08c01017241f2031c29b016a0874001807d0fd5000e0578bfd181a06f400280cf016a2dac17680630016300c001907d1802057c05b400380fe30440028c0300f62ffc005800305da02bc5fe81bd019e030405a8b6b016e41fc05c865d0d123fdc6078b87061a305a05cc0b516d6001406785a900d502de0a68ee71dfd018e17680af17fa06f400280cf016a2dac02a86f90cf21a843468063015e2ff40de8005019e02d45b58055001e304c83e80f71802302418d837306ba2ffc3d4872080c702bc5fe81bd016a2dac00280cf180600fc2d4867480c30f743d9400580c2303c002806308b21e3c60b406380c2303c00280af17fa06f41798c0c800b02e46038085016e01846078063061600146028275016a2dac40b805506fe045c33c807f1822114c066829302a105de1e68ea8822f045c03083c7181d02e60bb8c13016e0184607830b000a301413a80b516d6205c02a807d03c6424433c86bb0dda0dfc08b8ea9220a0f0c6088c1b019615cc2e280b9046a169c1a88f9d1819045e05a8b6b061600146028061181e0f341f3811682ef01841e28c0e82a3306c0028850816f02dc12a8c12816f05dc60b830b000a301413a8817016a2dac0578151016e30340308c0f00c610f421b8c1b1822021c752425580c2303c12a8c1b0886208c608425582ee305c1858005180a09d440b80b516d602bc0a880b7181a018460780630ea905de1858005180a09d440b80b516d602bc0a880b7181a01846078063087611242208c131836304414c8efa82a301846078151182e10ec22083ea82a301846bb8c0e828f0bb400781470f0501862788005800a0a5c60d830b00c2304c14a8c0d051e301c1388817016a2dac60c83df180601f402a803f04aa0784035865d0cca1ad432c90631e5e0d84152834f0b2e1be2030c005051e301c14b8c1b0616205c60c85c318063f9c2b885730eae3042002c00502a2303a002c005182601842268753019905460028c1300c2306401180cd08a21dfa002c06106160a6c05a8b6b1832008c1ef80cd02ee303c2a58c1b050e117422b820f182e30441768283060613040a88c63000a) (ReplayFast.packedGroup 6 0x2802609c10b2199304605f80cb08fd303e5dd8adc863b2fec18e8c0d8746302e30a82971f7d301e3ae8c06981326441a8899c980f352c602c0e91b250c76897901f0aca2b02173c8dd00460c7c162854705ce14c45dd831c9807138411b4c018eba17625ffc02317fb151c1d78b7094f70e6453d447788ee11bc06648a991522c625fdc55d17512fc64b6821c97cb19543e84be387262c5a314c62916592f4e681845517a312448cc4bcf892217d244bc11f112d2f3611e826697970d8c0664a87978e2a1a5ddc13917752f26685815f17b1024e219850301261262513c2cd144e0d025e3c05109652f062ec8e9504392b6656c8b20977b2c7426888c2977704c401b48a989a213244544bb9891a143427a4bb786ca39a2059c27701652ed6082831897532c6474488be956f041c09e4aab838e435a4d5d1a5135528a655f89f793e61b7424a49e5956e1434555470b814206a22edc50d1d9115f62ed89e50bb615f451445db8bb60d2c38589f6974f34545f2815f1af12e9684a824e97433bbc69a405d8c9201725cdc49309652e661d5803697230aac15880cc937f3b640d544d5937e1352562cac5113a1344556405d8c8e017436e861d157d2e3e10f8b8504352e1e10f856d8ada086a5c2c0ef00e92e067778f3c96ff418479e4b7b90d63d72478c59705d11c9e39388f0902f1c9c40b488b8e4e222a42ec72710b9126639384988e471c9c391496d8e4e25b2349c7270d250d7e393835e85f71c9c17d45838e4e160a1b0c72706c12de63938efa807f1c9c01f40ad8e4e02b25bbc7271f192dd639391be96e71c9c8de4b718e4e405a5b7c72722ad1666393859896d71c9c6f34b658e4e42125afc7271e3d2d3639390ea962f1c9c6ac4af18e4e4132571c7271f252b763938ede959b1c9c806446d8e4e11b2561c72722492a76393914694f71c9c53d4a878e4e3d9a4dbc727136d29fe39390d894eb1c9c8444a638e4e41aa528c7271e710ad639382b494931c9c7fc4a378e4e3fd2518c7271d49033639380cc806f1c9c01b44938e4e124a435c125024221aa513ceef062d28864d0900a8fb71f6c2e549eda03218624f4c397028f0eac0a349e18e4e35440bf9027081e0cec349858d1d4a11dc4edc0930865271e1208e85029926f64de833b1aa126f62078faf0b1926e68138dd70bde26e24ddc45d0a3d26e620780b91fe6141a0a3c727076a35440bf814693630b54163813a93431c9c7b8495d87d625724c7c23d01420e0c3938de7006e0cec8bb495d8e4e3754812823d093108be021825903c20234794822e92a31c9c099906492971c9c41a8241015a16323e5c7cb02a925262469050928304dc80885f3096524fe21c83c0924f052c67a49179cca37342a88e5292070d2c73e8e8290e721cc68b48ff836a073247ecae31a1923e65cf85ef204d23ce4398d1491e317cc24c8247068923ae028905a91d3090481783430be20b347bb900a91cb124474348e38bea0cf481148c18b12163c149902285230a443c746ff88461bfa002ce431c5611147158d751c7234440028bde912f248c48e850d1259222e04180cc9027204c4e340d581aa31ac0718c6081ab035406b8e06910b0dfc1f480c1078521de03c807f186513f627e845522c521c62c4887090eb2f141b642f7886e108c2328f2b01210a5e17b829690e721cc26084b91c9921ce72784bb1cbd21c687f826a90bb17d424cc499092e00da42dc43d0b8a11aa428c14d08ae402a427c4e9137d213629b823f0b151cfe39f8bd2908f01ac3bb803d000520d6120826a90473d2c5a647c788ae1f1a40bc0851b49205603d8f788f770ce438647b58f761ed447c481393a214344de46298c522d2a402c23720291ff602583b88fe7391c64e8dc2856f0adc2f791ce8fe30c0c42d812510e11fae248849902791fa61b58e1880cf00f406c816500cd1f9e03e82730cf11f8607b84808dbb44bc55f46d58dba1b523ecc07d00f2315a3eac4b50972344a3e8cfdb08651f3e11f853722fd176e3858a3e8ad715ac2ed47cd91fe268408f88928f8b115c20b45c38b860dda3e0c29906d91d1e14782950e8d1eee3da88e88f73110c71f42a581be0a9483981d08f6b1ed4481835b11d51ede3db88e50242047c4dd47b7915a217409288728f6b0d441a588f08f6733043ce8cf88f531ea46b285c31b091ea62e385c11ad11e865a78e6716ad1e6e2c385f485030a0413e8daa8f2b2a3c49381c711811cf60c6910a8e771cec39e479386a20cc23c7c5ed0be620723c6c10f02a5061e08981868c17449c3058a268f17118c56e438b835e0e2a2dbc1af0b6d1c7e070871e8817102c8e2478380fa463a3c0c0db00dd1d5601887548eff10fc5b845d581ee1752031c0f700c51df60408f528ef303447934777807645ea3b7c44b198d1db622b8b1682bb05746474765831a2e6a3b0c19d09e11d7e03c8f448ebb03ac8dc475988aa14723aac01d21e11d4e1f28faa8717034c7eb414f836e053a188c03302a60c24188838a8e9b095c820474b809e0e0421783b48e93058479647478bd635322edc6170bb643923a2c29f0b3a172a39bc34b0e251cce0908cbc8e63166c2e44723867a3e6489247219f3e0fd2389c2c31d891c0e87b8f6f096513d60b784f48e030d4459f46ed8abe39ca374c2ef1d020cfa36ec59b0b3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x944172862512d90b96271825185ca0b8c16382c905d6086409c8bbb072e327c15582c104a209b2172cead0ad60864314879105ca17b4312856512d91e463c880491f791e462b287910c9625b6266836b1c36278c25f479186d6075c7b78207015e16cc0f28d791cc6383c3ca8595118518a6271856b9d5a0bac31487910c9608642b281d7026215ac7828153040e23122b5c6290f22192c10c836b05c625b42f985ed14be21f40778ba50ad525b609881d705c60aec325896d02a6081a4b6c565015e2194444909711a51e463c8862890c3290c56f86b114ed18a6756821903ae0bac17190df02720b244fe8af114be21844b6887d017e18a24b6cf6f040d2186057836b10c22d341cb8bd108f6229428d896c96b315944624af189620baa4b6cb2f1cb9086664c821905c60bac09c8b8f12da471c111496d85920aac1074959858e2bc421a8cfe900315f470d44a3a1261622208c03319e5060e0c18ffc8433326417182eb14be0b8c1758ead05922eec09c85f10bda17cc25188c1082225b431480bf0b5a32ec2c58e8f043118a61078b8e89470b8c16485f1094602fc7568249004915ae0eb8a29158e3124620897f0ad62562251c2e305d63ab41648bbb1a0a0dac25180af0a362cbc70e44a399760b8c1758ead05922eec68281d71ede146c4008cb70c522d621ddc3bb0945341620a8bd099ff17c46768af099fb18a465b4199833220c267ac59b0c5d33ce20a91c299e322dc25288ac96c3146c5b04ced881a163a650cb5322922d225d7cf490a092d862238e3c96b32f7c6ba815f1a2118a62ad862893073ae4587487d80ea0124175473f8e7e341a18ec983143a2d8418e8b588f671ecc0b28ca0844f3b9c5d74137844e04dc43e479d8f3a2e72452c8c308c6229266ecea91f2e40a265fccdd177d227e0ad8d088f732b1c3dc486190c2227a563ccbf0db922864508ac6997f44bc65f4ce7996e353c3c54ce59b7e058c67d46758fba19d40688c6a8aa333942a685511c5933966dc854b1b8933766dc83d31b790096012858a97433c0c5d04ccd85260922665c58b0b1a021c4d04cc99b122fe40af8d26998f01441db4cc38066008409e4bf39f7a0baa567c2c7001e338c0288ab6903b029405f881c93cb27945604003807a00ec00148a197e62b3a430c8611141330606c81d0997701d409c82ea935326a465d487d872e21f265fc8c5099e2c7a65ec3a908f532ee5ef8e3907a638aa430c86103fa227265ccab312162aa486988a2959f167c5674cb7963a2d542868b30995739d471b4c9999320baa565cfbb0a7d2b1e5638aca8f27124465583810a11185e87386168e7b1e4c39e8f229967125476b43ad873242ac1d6835e996342ac15a91a1019932be16582c907320eb401b47ab817e1eaa656c4f106892f361598bcc90fb21f41724cab892244846814ca980522912653c225231522360e3892890ab3a9c11b45ab90aa16ac4464ca5969a32025aecb591f6a2d72455ce0f1b111fc66528c0686071fc418188aa981330244e8485b858e216c31d8d28985342ac6144b7b90d62dec47042898512083a652cc65040b42ac10285989947124c11e910c993f099c1378e811b4d303e855839b11ba0ebc607495d877e38aa3f1c9250fc62a3200ec02b0039216e865895c8c17038c42d45fd8bfa182a3a6c0d10e99160e0168582993b038464f4c3581c2327231cc0d90c71304e1138c34895f12bc609475580661d5243bc07b10ed0a4619b82908f1b0c1c3c641df8c06077a224c4490b1509ee06b827a8f5f11743d746f383761bca2c1c01f0b051e9606f87a480c306d40304b73a05a2dca64fc4391c0532760da81ce96eb40b45ba4b6fa05a2dba5bfcf6f16fd32660288fbc95c7089c57140998132413a626c2eb05c60b2460c8fbd013e2f4e1378bd304d93066719904317a70aac12849e797a210640a28bd28e1f01441dc46538ca61c3c4f34add844e2b7243ac0c310e92b6602882ea94130e5c43e49fd97760baa43ec3ab15e1177624a90c28acb190424ac2e70aca125462685dd202627f22b2c56505ce2b642b38495141217f443e861a892b17fc30d8ad9193212542b2c3a30ac92b6656c82e71831222e0d591031115306650a85ff15b2306264dc55d1645125630a8297092921f650484d110f932662b382f88b7311442dc4add826e0e941c98adc992f184c58d4c8f872600da634ce8104cd319e04d917498370acc60d916098cb0e7c5fd4c1b9d02306a00ec033003a2dbc11c80cc916715744594ad98c922b62630c02316c9315e8a58b64989b21ec26b89fe95b317ec6268ad90c3531362b28c0b074631342ae8b450b3e33ac5464c4d85ce157450848a98aba22a25fac17f17e930d609b82e518670e941c98af096870b8c175813315e127de1158d5e91e3292c26888868a7b0b2447842db85b614f45a185e68acb1594173861513ed30a65b285470be2452a603d16105663a048e441a782f22dac0d58345034e02548818a62968712145a14bfb856609bc3248c0697ab192400c4a5f87360b245dd49a997aa2f641ec8e249133047c44c431da19e297a173cc0b17f60e8c18e8bfb1816185427483af05ce44bc4d4802311ba124c87c84b2863b192418e4c1ba29a0872173c3a905cd26a62b08565135130665de861a982f12642814c15859a) (ReplayFast.packedGroup 6 0x97454441838ae204dc192811706d6150c2df818303e21cbc430835d142e0b0c19785250c120bd4157837906ee383c06f8fe70c5e0e9e2a68540855f075c551881d0c5e15346bd41f18bf607c4314861883e317ec1b580a91e42075c3f18c3f12f224940458ae0830704dc192854303060e74157811708b211cc5ab81f10b2224c454942af83060e7415742198e5624aa0c1c137064a2b1c0c141f18c0225b20c1c117026e0c94514818316920dac39784e90abe39820c1c137064a28a40c1919321d9060e1d387f8822f150c08b86530fe2045c2a182b304de003c163818303423ff20c1c1170a86306c0c1839d022e301c2a14183822e003c2a182b304de01345168653026e0c94661813d0a72325a08bc1170052045c1639011026e0c9414b8fbf026e0c940c18591227208620c1c117026e0b1c5e28325001e0fac096896713422a5c2c44117830607c4804811683e30b1c28a85f908ae1174018879d0a79045e08b81f0874f41a45624117822e003a0f8c137064a060c2c882af074d060e0c181f120120e8c1cac53d159d07c61638137064a07c42b28b5713f22804511879521ad0abe2fd87910c3507c609b8543058e003c08b853d03e21ba410b8bc0822f045c43e41f1801e046409b832503e213147df86ed16ad07c600782c70a7a1ba410e910f1986060c2a1870f08e610243904183858e2f142a181370c3e060c80488dd1555060e09b8325072a150c30f82c7178a2aac29e890f043a0abc3a781f10062060c3098bce921f3a044874aab8dd217e45f8461f9c96187c0074395826e0c941638bc5001e0e5486f813919962684123858917762a5e3098aea872b0e5400748a989e2338a40ec8950e5624021d3c8a916ad08161cf82050a8e23741d385ef0bd22f4c40e886894ff08948b84a2d847a28b252fc5290af128b6163874f0556099a4fcca01153d261e0e384e683fb2a7c0fe895a92cf0b1c5e28133025a25444d089668ca70b1c1208b8d05561d3a08bc00f0922045c1638bc5026e0c94098865292cf07cc123890f84121d3a320c6410c3521f61638131030521863f18a1f16c6435c54d47fb961625bc5238a03222e29f23d9c1c711b51e7680a81828e771cec0b5816117251cee5d5816319dd0d7647b888906ba28ca1adc72f0ff61cbc05784d106b519065de82f90ace1902376c4a91232280c53e8aab11591a4625883948ca7268458445f98196096476842e585ca235a2b9c7b30f3a2e2a2a1c137064a193229fc4e9128114b680a8b2e894736646f944598ca602ba1caccc3198d0e467f18be4863b38fc6ba81611a210966065836e843329f45898ceb140504de756821912ce17e410c813708b20c7412c82b322c243fc10d4259826e11641ca864b04320dac2fc8459026e0c7401a824f09461594296886107020dfc1c8909b0d22149429f85430a9639246f88c750ae609644c3469186d639946fa8e53216e153c31744a3843217e409b8459063a1594325872e863b14b40108033006a2e5c29a85891996105418e82b30476083c10d4459826e301c10c81370c96006451485f908b21594376886088b3301c0108033006a2e5c2518ccb082a092405f831d814e116209bc0350bf208643488b9718320e6409b83910e7628b418e88a10abe243a39dc73b10fa157c2be431d93f20c72516c36b1c41286e292855693fb440c28f490f921e079456549f98b262a5c5ae8a1a921f243c2cf914490fb39cc39d469190fa08642fc89fd145a1a444fc85ed05c51a46019803510fa00bc53f821918261a441444a2d806a304c2b2836b0e5e1b5414483f31459290e2a6854b1b8d21f61b5821913fa15942fc887d15c6349439786d509d6133473147db8ab61f6a516c2971cc527f62fc85350e730e042c445f98432259c1bf82190e7217e44fe864b0ba210cc040813716860e445168a2890c329845b18a1f10c22612516d10909d60f824fec2190e7217e42d98ad912ce21d601a8033070a0e4443a8ca50baa410a47ecb430a6a10d621a8cec8e731ce447e8d250432304c56c83b9006a0b8c2f6862513c70fcc14449dd94ba2a541a58a1892cf44f45a148fd8e72349443ec2191c160ec2400c0bf018216ea39cc7390c9a0acc67491608e73259c10c89dd10020dac2fc887d07e214cc4a082eb05c61ce408c85f30bda17c410988c10aca055c14b88fd13c5128e29a84a292cf08644ee880110fa17441fa487d928200641d8480193ba17e4400887d0a6601cc1f889670e7308644a082970e72086c7478c4892cf0a3415c473986d61ce472a8e5b18f2108c4b3487d87ea018c1114801843227744a084cd08f620041f083b110fa402402949e38952280a4eec21909d2304c27245f98432021c1c08b4286b70d6c2fc496d8e5e18ba400c36b100111660ed8d9686b711641ad89dd1459243e5888593161922a65498ceb142d21a643482668513088c144821e90eb163c666858890c3433c5ad47b59cfe2afa208d0bb082227f23c8c8a90c311cae0e38a928d93156c46b46538e5e194c26b87b50e5e18a432981210c2d086610c8c988c531cec2ae872e8ad70e4c5dd421984320b8c5788ead0bda27e41b58c330046387c320872e85cb28940a58b2884a321844874219843202ec5e2887510fa428c0eb872b0d9242a43d842198432159417185ed058e)) (q (ReplayFast.packedGroup 6 0xea41ca409d85920bac08580b70842060c16b8649013a04c41298fdf183242ac0509043003e313410b821109ca1c9414b8b650ff2376c6d48bf9192207fc02180d10ce20242098cfdf0306027432482eb03c604643fd8725052e04f409841e3830602dc0858649013a3684099879d0e4e07f2099ccaf05d1027608580b70266102418f809c826744f404c80a120861034719409d816e042c89e82eb03060a5c804809d023204cc0968435134200d40f183bb081e1b145cf82430b5e18dc28381a1019a10cc23a8cc683c729f40f188ac813b0ba42f985ed0be20b2c4ac88c1013a103c4df42eb816e0e9c08542e5877e228a085c10b05933f7c08b410b8c92042c1ba82eb02320b8c1648fdf03063dbc0eb82e517e6139414b8049040e33c2172c1831fbe02dc85581191776102c172419990121ffc0cc84a484bb0e743b4844304b90dd67ef856a855f0eec53e891912de22b4150837484bb01742748ac7098639c209ec4a5149e08a45934131855e256a085c6490ae6075c18f81830216097414b8131027a04642fc425d83060c7c392825d016e42ac50482e902320b94248919907ee103c09e87f1151d0b963a1813d85ca1e4414d9134821715cc05b8183073e0eb41d484cd0232165c8048bd3013e04f4208810b085e46622fcc29709ca23140f182c30e6620b2098ca8514fa04c425245738c920c7c2b5c1830e4a25fc30f8a928a7f0e7c10b854707c217bc21582550a0504c64808895024229f205bc0b71d5a02dc0988136895325ec3904205817601d2098c6471fbe060c05b81311c160bac08c820488230eec57f4131826202dc75642bb832a139c49a425195e60efc554413989c63fc2098c0b7026204de7ef8136826304c405b8c98826310442b5825113ce00d40988139169a2f42102c29715260aec102441189520b1405b856b05920b2c29f84a9059217cc05b841104a3191c254825103060b143978a9284a315ac0c184a9058a09422b5c0b705d514fe09e80490511130e1df8b1e84a304641288692895302dc17142518dda094446242e58ee62314395837a85c340246148028857712a40f1ca0315e61cdc52340b7864a060c18f8117016e192465040b7816e44f40f182e118ad078e18f81170c92078a102c8b71d7222b20f1c183063e0c9405b800f05d217c40f18547052e17e43d941e3864a2b7429f40b7863e045c19281830ca615cc15d8f6f098608140f182e5016e330c38740b785c202dc0eb870910d208f42b541e38a8e303c2f78051156e078a102c1830ca615cc19286090576328460782050cdd18263298573064a060c8048ca089870c7c15d82e10232194c2b983250306130c46286b10c121902358c1830232151c60785e900a23f8410286098fca2a4a172c44309d22b1c30482e51a4d190608c86410bf3452412e44c3857604643298573064a060c80485f90c82130c462460980ba11ec2748ac71cfe39da261d1490d610aee32982e9063e15cc15d82cb02a60c940c190ab0c1221842614609a07a30cc2744573863e306a15dc3250ca6003c0c1831f05d20b2c0a985f10a8e0aec0eb825d16a61fe44308573110222dc45e86091291218610b914c8ca70c7c08b86490ca50abe157894684a3094441682c321dd1ac64978a9b16721ac4530482d91de248439b88f68ff3156c12e4653864a060c3298b528fe3164c77147e585860de41a4834102da065449541fd954207f454d47b393062ca23cec88910ca220444a911711a5097612e8a9a8f231dcc0cd82c311891dce47b8ebb11dd1d0e4808a3315162074769472f94b63aec50b472794b6285c39b8b1e8ddb1bb44ad4613a106184c1bc46539526194c4bf472594ce235c5508a250e6e2ca230fd0830c3e1c92320c93514ce235c3208aa08c3f0b0c30f472586f2139c4a7834b128d1bb64808a77103a43ba349c95b129e219446d86b112ed194e46282c309cd19063588b408987075c14b84c3118918a62c5858d0a6a105a30fc88906962202309c7b310c91036155823f0c2604cc4a88b97081a21d2309c88b035917e643c804d07d9150e452889a83073f7c0c190090ac9060e7ef81828a8308341b64435934210d401b4415806e105434942038406134629285588947117436044598b363cd2204d13d11f90e9e81d89408307045c324818286bb192408b432f905a05f439385f4830717ec32041518c7626e208bc18302a2150c8048117040a301a0c1c137064a045c0a890090aca1cbc2a385f111ba0dac127818318ae452c630808109461dca0c1c137064a054446e81172012093c2b2872f06d62d640c183790587071c495418383ae256c54f8a33103a27da0a8c183026e0c9408b81510aca1cbc5a78a5b142e1d0c75d897e830704dc192811702a215942a18a9f13de2a8c519818312b6329c8b041838e5e27bc3a18a3282a3150c0c19161044a04dc19281170586150c0c19161044a045c0a8832f14ba3a0c50c432f8a86060c8b0822502a2407c197835d09a23a0c503435d9d0621ea197c11711e1054654a889102a22a020c1c137064a045c1ad818285eb1c944ee4183826e0c940c1811716ae296c50b8a93169225fc29286050c5e1f9448183a68587296c50b8e8315250abe4a788650e6e25ca12ec8cd143e298439b8b248307060c09b83251f7e13144a0829683e3) (ReplayFast.packedGroup 6 0xdda0c3cac709d20e2471380990892094406a85a919a503564d583bf2359026656384e903ae35c440e8b1f05860b9203ac63700ea191c11786371fe2026406a86bd08f62e040c383891352088c5c08fcd0b69035631b8ff109c61a440eb847b01aa10241c48bc31352226a06ac76901a9061e23d851b0a860bcc6ef89e5196e15cc0ca40d583ae11ec28d854301aa27945ee8cd502ca35ca04cc637041a082c7f88187013208be10991c6830f1af405084e303560e5c11782a707562d7c14340998c6e3fc434886371fe2138c1cb820b045e061c1e389a903ae082c31b8ff109c608bc28d86170c1e083411180990baa1f845bc84ab078e26a470787e30a36075c271849d084211d421880fb0c1209b44a58613203a44ac0b2855f17bd061e0eb8186845f18dc30782d3092218245cc41878a36185c4f28bdd19aa059444d40d58a362fb406a8813112e2cba06accab17b901d631b820d041613ac06a8ff1075a442411784e303ae18dc3078769009632541da8075169a3dec1c280c10caa20043609015059a0c14184878f030e162430b834f0abe1f8a1d6c6371fe20eb430f830b1275187e0eb847b0ed232544d481550b6b2f0c44d44eb8c8e18da06ac6371fe216d488480d5045f1af471881ac81ab18dc7f886910c6e3fc4271839703ae16d48848213093a183c210820d0416012c74a84ab00ea00dc566843301aa195407d86090bea103c2b88587045e0ca451383490c26185c70784eb103624a2275c1c70e2e13ac3e646179aea33f46b94613965e184a117c1d7050e0db43a086170fc608bc2ad855f121108be6cf8c711bda351c1178e1e8b6b18dc7f884e30c3e0eb635e83ac837b334c5c085b51a1a02f40db81b1037a35146b88e1b02fa378231bc4e90f71187e7f88691072e075c7f8860f078e108424e820d0416088c15c80e901ee19544d483ab095600dc07d860905a627945ee8cd51ae6059430946179ac6354c6ae8c3d04e63dfa309ccd518de2eb46b945438a3611ec2a18b2f1c6d18261688ec0850f0db414345f985ce38fa2dac51b1c7a2cbc409812315ea2c022d8d1af10c902f66868bdb05da02f466985b501fa42721a7ce2b1c8634441a78c45098229322d7cdb9088a37022cbc1b1035e34347778d448b13146c2d988a113ca39122bdc7a91b06362c2e28d668ae732dc2318ce68ad726ec1214541949209ba147c747051d0e267d88e15078e0e24281453f9c2a405229ecb67216e297a275ca8105522a22261c563113912de204918d0a821e121f6c1791342026c1f6416f82de0cc2252c19f04d5128e16787ce88eb0e5c1d58eaa88133bbc1dd42d3892210248138d510be23bbc18b82d31d9911261cb83ab162d10d62af896288230b34803440d8f6a2d4a00ecbcb0039102e5e680368813409c5cf80b90caa205a1ddc491175d0eb610f8223041a0e9e15c8e9d23550e562eb843286eb11742ec4027847a009a147c36d051d0d7e01882cf0416456a197c17906890c962518588813b027419785ef064902760be809c86bb2e5c2c58247006d0cbe207891a864b2e7c4dd8dd6863f3c8c25b833085b70b6c5b542e19ca215546e542af84820b843de90070686174c15742f78a4a15ea16dc24716dd0b4e24889e88577103c0a689c70bde0aea0efc00f03be0b9c47382f683bf0b4c17b831f026e0b6c419861914220af40ef8b4b0c9215845a3431f826e0b6c43742f7826e0b6c58c42d3826e0b6c54641f385a607ca0efd01f06aa077a175d00712aa2e3216dc2db05ce27b216dc2eb001e27b418f82f70bfe159c494912d05b62bf218fc56714290bde2b389c085d7157476b90c30c92286216dc2bd05b50ba61738ed685c712cc5e38f4c83e714dc0f942e18a6a33b2049c0bb012509ee01d827a8597038436342c9810a263a15dc9e1137a26e2157c0830e450a965db881e825b00cc096835e84bb09e44644243969a305a09bcc0d225e04da108c39b075e42ec566875516e22f3a0ffc0d705ed07f60bf8792816b43fc2a388dd22d202d20d3cac3162e00dc25881a683c7049430b41959582118c5744183848211220a8c27706e60a9209ec879009e0fb209bc1310c3904ce28a82b50bb104c68048494822f2c0c814824901961a72085c5b10b5e033204ec40f1aa2141c2f78637173d003e0078325013a04da05bc4df1fe10276323800f9fbe0d7408b809d058e060c08580b72022003c42d8119026502de04e810b016e00a2085c10b022e0274163818305c62e840eb813109ca0a5c09e889513de2a1440e8926827b02dc0a8809d001e046416381832352089409e837906920d040b68b4f032a45c449a41518306042c05b81fd013a003c08c81510692184c5a94151813a3b541128d3502da060c09e81950576236a05bc09d016e0b1c8c08117178a060c00783eb023204b44d0832f02670a5c20840b78216045c04e82c7016e04c409983ed205e003c04f8ab68267042c05b809d022e04c40078cc30b2e04cc0a8805116e504ce0c18297001e0464099834909e234d2099c3bb055e2c3a098c0b703060972085c09d05c2402404e8ead058e02dc5e28133022e0ea41cf84eb030614f465c8cc3078e042c098853f04de027c55b8b730fd618ec2824131995a0894266811907762c2c2948130827b2d4c8b8879482632c3c8b68b0a8217))) (q (q (ReplayFast.packedGroup 6 0x62c0c784ed02eb13c469b406b80d60fcc0778db300ce19bc30f8dbd0caa370c2e38649157901ae3058bbf189619bc2da80670c1602ec06080bf00d636e407c8d5714ea36cc371861f1b7a01ac6dc84390cde1b0207ccc4b177e00ec30f866f0386184c07c82cb0cda1a6435286d905361de40ba865c8ccb34dc321d0011b7505d603c861f1b7a10e402d80cf1d6613b430b84231b7613fc69b818f035e072c0ba89570df1185e0678e6d011e1dfc348460b8cde03940738bbf1aae0b2c79d806700d6039c6ab80e91b66030433286590c16370c3598db70a3e190c2a8460b81d236cc30f85758d9e36f2200c3730f7e1e92165cd570bf22efa110c221189501ae6bb80679b82019c6dc8221189601ac6ab80ed05961ac46dd42cb81da2efc01d860b0c3e36f421d866f1f0603cc6d9807900b6187c6de843b019e030421086db1b560e0413984190ae20b2c78386bb0cee43ec0dd86528597418c6c6406b80f2016c30f8dbd087619bc06781b500d60b2c33c8613177e03bc3678db280d7182c30f8dbd087619bc30b8bbf01de36cc13b82731b6e36ac03586e30dc21b4436b866b0d8e36ec1be842318c615d420084c11a6e13b467d833b03111b1e36386db88420e043e34617836a182c2c8861f1b7a10ec33780cf0182184c37186f508ca10842118dbb07021a743e384ed05023d8c289461380ca070c33786128c1737143058db301de2efc0798d5700b619bc30f8dbd0c2e167478486e30c273c4c30946179aae01e430f8dbd0cde018432e86168c1701e402d861f1b7a10ec33780cf04f2182c36f86f9102a06fc32946cf8b8e370a110c0e901ca0882033c0671b811b1e3bd8d8c8b6b3c4c3bb406780ce38546dd40678c3e36f421d866f0d8a1b8c3708f130cd6019c6d980e901e603bc6258d57177e108c73685b50ef1019e337806718961ddc4428bbe80cf19bc07280e7177e355c3c080670b691b16337861f1b7a033c2328423189603a43608db28cff3bbc69b406b8cde187c3608dbc80af187c6de8dc1087619bc06780c100f201ac67d8057037e1be433f86df0d9a119421084231b763a64276851109721a4e7fb8dbe80d7187c6de8dc1087619bc06780c1017e02ec3498d5701da1f4c5df8db3007601ac33386e70d831dc46e146b1977e00ec30f8dbd087619bc8db469380f2187c6de8dc1087619bc349806100aa00045df80ef1b661ac46dd81ff0d73096c6c646b180aa2efc0398ea88d2719bc30f8dbd019e030432e86df08ca108c6dd8ff71d5236fc1f48bbf007620fa337c61f1b7a03041e6866f1b7e0f3c1e48db88d233314338c6371b7519be0608ff70c3e36f46dc83d11b85194e69b8eef19f519061ec8dc28c6f062c0c78d37020e336a30fc0f101ee088230bcbbf1aae184e3bc85f98d6e05942d845b58d6e16c679b8cc48b53355c5df86b702ca3dbc662459785f628dc64045738b66391a1cfc1ab044a2bda1ccc17d11d1027604e802886130c24461405f80be1c2c0419053020e29ea02fd00900be02843ba9103073e15cc1cc841f11ba29ec0bd89b5035618ec7e681db02121eac86d457380be440c1cf83990ae50e7e64080f5073d15ce02f877514f6440c20f91030a3e26d21cfcc81073e12020cdc6db033515ae1a48b6e825b0fac096454386ee469c7d344eb83860c7a26ac23904d511b623683a1194912fe2368c80882b05fc20a44b787462f5224cd11f0af111d6215847a88931124470886b134911265bd88991209083610688f2886b13fc67b441789624332104c14b079a1da40ab8d1e83d708240f5874e8813007c82243c780fa3f221dec3bd078e084c2a88dc30aaa391a1e3cbe10a962f7a1d6c4ed0a350e2601b8acd0fd9060e1918388817314bc4c98241030602e409e43898c1e289a02eca6b00ba2ad41c48ab12306191c559438980ba192455a405d87120eb402e8aad2012297c55743ad875a28d430082250c5e0d241aa905513e10eb630083510c5e0e2602e8aad0b3e4024557405d8a76017455a8601071228d4535915d15660eb43258ab0875b0d4467a438994d60e24557853b00ba2ad42cf8601075a45cc4f843ad8a76017460a8ab4871314ec02e8ab50c020e247908ab28713192c29d805d156a29ac558855b0b363cd44af90d517190d3e191807486730f4c001420580360812064c0c913310c9e07e86b88007000c03443118c923f8a13ac27522390c2e0d681a9020e3bda184c88d15210936014824c860b2f5c5ee84ef17450b96007832685a705840b18bb2858740bc2f8814c854f164c3ed42a58672419a009c6890d9e1304222801317d50a1e40081da84a3231c43d8355112108be39d8ba6841b1f5443941bd9f9a06b20c3caeb082d03568819150817b0f241e380c110510266185813b159a2ed203acb8700ea1854274912f0bf101d603a864900ea02f415991c70c9613a456382b31c122d8406a809918ce16a41058499054a04bc4db84b70ad63d0c4384099958e13a404c830b078e389a06acb61207a334c0de87b6817b01d43258ac709d202f410991091c7e313c21a8984817b01d43258ac709d22d841058187017a0e2471380d51b3a16c41d884e90922213c20484d50a123fa410340d5a07a334c06a8250817b13a456381d7097e02646b88e27103a165c7d88f97078e0c44720830b017a) (ReplayFast.packedGroup 6 0x1f9c7898f3a80a7010c62580e5177e01540748db3000237040248d57036a187c6de843b001217c42f685f3019e02fc0f7824911c60cdc69b8db700f60dcc776400d8086003462540438002370430f8dbd087619bc067805308ca1b8433580670086023a033c067198a01246ab80070316063c0ba40678c3e36f40008dc10092355c21d866f019e01040c9805300af1e1c0474053800e187c6de80c10842108c34e8dba809300046e08009018202fc52480f3189636cc0248cc500a61a6402b825304ae08846d58d37037607bc124819101fe3e6a02bc0530cda02fc0608a49189603b45df803b000e187c6de80cf0dfe02446dd84210d39014e0248cc5017e03045248c4b01da2efc004866f1e261de40ad810f19f5012600380011b821d8469b81bb017e03045248c4b00f203b45df803b01e636cc30f8dbd0002370421d866f019e36343bb867504b6197c13c82730cd637146d586ff01221b6c6dd4007800200242f984ed0a0a01240c5861f1b7a00046e0843b0012044c3dd81811b6e0cf416681c11b56001c62580e501d2039c5df8db31aae1e0c1b986a70b523302003c0090092062c0898181067a36ac03e87bb1b6e0a040008dc10382014c5df80ed1aae064c0038cc480a7187c6de80011b8210ec337803b0fb9012630f8dbd00023704004866f019e003462580790092355c07680f3177e36cc02a803b00a6043c67d8067207e34dc1108057011a36dc059866880cf16d434c405781e636cc0768bbf001219bc3dd8221033a1c1c0ad8cc480a700046e08009037606fc0e08d3719f636dc18390608093187c6de80011b8210ec00480cf036a01246db878d19f6014c28886f50d9a1a34354871b039a33140b080671b7d014e0008dc10182130425c86931b7101260008dc1036a187c6de81c3001a312c00480cf0092073461a83731b6603bc13d4049800237040da861f1b7a01e421d866f019e1a8435486f10dce144c78484650c4e18ac2df84231b8a014c6dd85850502015c37c805b1b71003630f8dbd0002370421d8009019e039407480e7177e36cc6ab8055001a1e346db837304ee30d435088150cfd00360738d5701ca033c67d86b70bc21a9478981ce800f01244d84001801208cc6ab82910cde187c6de80cf001a2efc07780e5009636cc6258079000236fc6bb83f31b72016c21c800700d6019c66281a500820884046866908021be46db82790a423712035c2331aae00345df804b01ca312c0008dbf000e0fcc07780090cde03e43c68cfb00d6215a07ccdb31aae23ec6db40078012062c0c781931a6e33147f584b1133d00060068bbf01ca312c0778db3001208cc6ab82910cde187c6de80cf01f2062c0c781031a6e36ec110870d086e07fc194833d0002001c2958daa81f300345df814101f208cc6ab8009052200345df80e5189603bc6d986b91f010a460d981b11b6e1e3467d414181ca312c021c0431b1903e61198d57001217c42f681610f9633ea006c2331aae019416382cb19f606c40068dbf039e198c33386a70dce3dcc07c8dbb02060d4c62541038326040a07cc61f1b7a10dc362400d8466355c1658cfb0362019416380550012187c6de80cf1aee36e421c80f901d236cc0a08f130fce36ac0f7800d00fe01ec6dd8d37022600fa006c00900ca08cc6ab8d771b7203e40748db300aa0b2c67d81b10c3e36f421c80cf058e050478987e71b5607bc2f9832b1b6e02c46e28291066e1ebc08990f500190cae03282331aae35dc6dc80f901d236cc30f8dbd08720b1c02a87a50cba073a165c009021f043c0aa42c78466002413dc5f10bda1f2c35b4233801217c42f680c101da2efc11987cb19f633940ad851f198a12c432384e4846702ec06080bf14ea36cc5248c4b01da2efc004866f0c3e36f43bc865d0d6a08cc21084231b760e0421a84e11a6e15c435c8707032233140848051006e07bc6c690631b5508ce3378232844300242f885ed0be602fc129825711c636aa0e7cbbf028319bc79d406b80120504076806b1aad050600480bf177e056c662810900a212c40a082c7058a0da2035c159198a019e0078109082d002611080670176030405f81cf1aae29d46d98009177e19bc03582338d721c720b4c4371b75019e05d80c100ce02fc0e78d5714ea36cc0048bbf00f20154285866f0c3e36f40678421084636ec1c08dd3086a15c469b82331b8a10f413c85c500d61de432e86f70df2169c0dc908080d700245df806b1b7e33940b485b084671084033861f1b7a108c6dd8381086a34dc6e9857109fa02ec06080bf039e355c53a8db300122efc36d90f31b5617d413982570c7a0b2c11986b504f50b2e194832b0f8236da0e7c009177e00ec0358dbf00ce19bc30f8dbd108a05ac32f86630cce19ac35386e7071634dc0e784210846190a0e7c66f0c3e36f40678e6d011e119466284370ce1040e31b8cc4801300244428db880130394625807901da355c0778db300d636fc033861f1b7a033c0048421084636ec1c08fa3086a13b469b818f035e073c0b980fb0206055467d41cf8872016c34f869b0d2a1b9c33d86a10e3e0a7c0e740098c3e36f421c80ed1aae0394625806b1b7e019c3378c9d0dc61b8436886d70cd639b466282cb00120f04305c4bb09e33cdc67d42cb81ca312c0768d571cda3314067808f0c2e)) (q (ReplayFast.packedGroup 6 0x331401e80690cce1b9c23284210cc61aac34e903d011e0ec47548db9026e12d426e408f977e36fc6de83dd00123314021803d00d2199c373843b07ea05a46e140678002112c215847f0eae1d4c0ba8dc280af0f641e28db8802b00246628053043e023c124801480770e045ca8e98802b36f404c8dbf011e040c0048cc50082010c6dc80570842005409586810d0e1a54377803b1b8212d426d403b8702002466284351f4634dc276876500cd005602b84211b7a36e421c80991b7e023c0818381010e000424e87fd0a76370c00a84b50992370422a84e10a5e03346368db30ee2171c37186fb0add00566de8099011e0e0402b8421093a370c3fe8009198a36fc24f80150b82371422b9009083100566de8db9087202646df808f0206021c01d80d7001233140208043000211ac37186e10da21a143758f07127e04a426e85510a92153c00a849508ae34c45bb85e70ae236ac6db82bf050208d202bcdbd1b7210e404c8dbf011e040c06b8009198a010402b4103879e05dc6dc408f813236fc6de8151001233140208dbd1b76108c06b808f0ce61b9c42540999b7a035c0048cc50082010c0248bbf013236ec8379078813301245df8dbd01ae002466280410112010c0dc8db9197e0ce404c87070cba197c21082530d121a54341812b093a040c6ab815b1b822fac67d81551dde00c47b481111a6e06ec0b885050652045c3b3415b8012010c06b8089037236e419c86670dce10e41c0808702b60c34110410382e636f2029c0fd01fe194a01dc1031b7e16fc6de8009198a010401d8dbb084610dc0a88052807707fc1bf81031b7e16fc6de8009198a010402181770076370421d80530e3210845df8e9900960fa45ca403b83fe05dc6de825b1aae00ec12b425b83fe05dc1bf823304af2efc124c3e91d5108ce0438009198a010402187790132108474c8435044313b40598d3683ff040c6df85bf1b7a002466280411b720f3c21c8053084636ec1c081ff1aae36f46dc84391b7e16fc02187191c622efa0ffc4390012331402083cf00a6108c6dd842101ae010c38f86e50d4e07341c581b51a6e10d46e04103809216fc6de8009198a01040218bbf02061de404c866708461b9c6dd81b91b72035c21c846a83730f9c75441039b7a040c5df411792fa045a0b9c009198a064c01d40b3801233140c880ff0cba197c34a866b02e600246628191000206ec0dc8dc11b6e11545318a51016507be0c581930eba312a0d1c6a30d2e068a0dbc009198a06346df81b7039e2efa0f2ce6d1895074e021828d053236cc0c78db6839f0e0402583f117cd06de0048cc5035e16f46de8b891b822fdc7498db909da0f5c2db41a382e606862768e92831f037c7ad41698046000423587710b8236cc1788dc482b7115467b90750842312c06b8464829f010c1e683e9177e03740d141499d2a2efa0a0c421085e05a4232410387be370a01dc0d100861de401d86631b821a9c47f40b39b561d346d940998ef203447ec40098012053c1e6809900860fbc1f883e51b7e2efc6dc814919f612ec0598dbb0206318c62586d30eba1a3c0d0814081672efc6dc8dbf19f612ec0598001089611fc32582968293053c004809907de36fc14b83711edd002679b8cfb031e37040048dbf02b612ec0a48db8834710842178dbb086e3eca01dc0e1008600ec3bc865f0cc619ac353808f20f20e2c2108664831f13c40048dbf0972056a058c001016209dc6e28a311b6d00365df80431f1100266de818f1aae00340d1800919f5068e0a783e71b720fcc5df80e1079a02640218639098213946e086470c7e146c27681b10316010c34d903f1a6e041c0be8ecd062602bc6db400d813200320c7c14f079a00041f983e703a6370c0118dbd177e03746dc80430316068c0ce8c4b1a6e00ec3bc865d0cbe1a54335808f20f210846dd83811686105c00380fb19f606dc00981731f8e37020a7c14f013207946df414f8132138a059c043086210ac625814f1b75026602180b31b7a12c46df8099113605461ed8dc2813312c405983a3031e0fa40a88dc31b7e010c25480991b823cdc25c8cfa82a3191c0a884a90a7d063e2588dbf008636e430588b0830306048d888cc83031574364415b808622c20a8c0430a362cbc6e040b38166010c00084b10ea636fc6dc8151089611fc0ad88b082eb008c00083610aa1056e25a83111b8105460a883cd016600043a98db9096236fc24e8dbb02b63704227831108fd056e1be80430b01054605980010ea611f422885511b85053e1eb81028283053c69b411387ae12ec081cf590ef103e61ea8dc28167127400084b11b7e3a541ce842b177e36ec0598db9089a337a059c04300020f5c1be85811b823a7c32586dc813322cc45b40919d2a36f2035cd570002076a033ce311aad010e10d80431f9a355a029c0d70e2a023a021c043177e014c67d81610099014e0218bbf1e6e33140b3804d9b7e01261f9856c808701940e185f8801b003c09f4009801e001e0828416800302ec00485ed0092355c0218c4b01ca2efc006818b000205942d48cc5058a013404c40018086312c0728bbf00aa03a46d980011b8201246ab81b50c3e36f4003843b001219bc06780671b56014c1298f3b02a2197433186671b6e1a9c37382a503a23c2469b829f1029019e02a81b50876) (ReplayFast.packedGroup 6 0x371401d84690dc61a34024cbeb1f2e36e201dc0210ae900360068db9079a008400a8c4b002236f40da8009198a00041f383e91b7e2efc01d814f00ad00361e68021002a312c0088dbd01c206d40018dbb008600041be800d1b7e12d449f86d30da21a9c024400d879a008400a8c4b002236f407081b5008600041f9800d0d4a012637180490399015e0c58d4a80a744245df404d8c922c02023c011096a0132010c0211d2a2efc02b8dc2804300840a48011036a00246628043007a0364330403b807a211478a8f72804300240f78cc48023000c6dd8dc1002210fc21b8db917ee36f2008c0111b7e00841e68dc11f62014a010c0211b8a00ec6db81b3002236fc6e080031b7601fc0048cc50002011c5df803d01b2019c02e40479b8200846e28001007636dc031805b008e019e40b828080b7370402d82d91b71018e0708090808f37040108dc508ba00ec6db81b3000636ec03f80010cee19f437c866b0cb21a840318c4b0102011c033818b0146094c066828d0d7e36ca033c1b3000636ec03f86f90d42010c0c78f171b6636f41f885d480c706cc0048cc50086064c00a86cb031e094c0318db2804300ec6db81b3002236fc6e080031b7601fc0048cc5008616441428021189601040698193002a019c02e8bf71b72016c7fd83bd0d42063c6d9405d80aa0172033c021189600540088dbf1b822fdc029c0f91b7100860088dc10002014c1e680211b7a113c3cb4053807636dc14281b3002236fc0018dbb00fe00246628053177e015401e80d900bb3b744224053807636dc1428dc100020b646dc805b00a636f4227843107e211f2029c1b3000636ec03f8043000203848ac86510dce01260c581411a9500ee6e0800100762fdc6e180231462154201dc0111b7e37040018dbb0012331402180011b7a00540708c4b010228c46e2803b177e00f41ee88450e32197433385c5009e1ad43738db30282029c84682531b5636340f0883a807700046e08015189602045188dc505b236e42a58dc2804336fc1e683cf1f6236e2008cdc1002235dc6dc80490c822efa008cdc1004200246628043000201245df803d01b201a432f866b0022113c23e842108620792008c043001233146e08049177e00f406c80690cce1b9c32e8f131aee36e46de80151896013c01d8cfb0362004201dcdc1002a312c02780811b7a008402e8d771b72000c6dd837d008600246628049177e00f406c80690cba181c33386e71e26016c262807f002206bc14881b31a6e36dc0869061061e3dec01b81dd091e193a008c081000636ec21f805b00fe000437c8271016203346d9845d1b8a0f1c2ce8dab0022119a00ac009198a064c00a4021879a000c6dd8d771b7210fc02d800107de0fcc6de8dc301c2008c0068551146236dc0d987a3102e36aa009c4ed083d0046210908c800700840048cc50086004462581b91b72019c6de801501ae064c0c88d571a6e3a845df8cbf000619747778cfb002605a2008c381004200246628043000210bc02780a5031600ec5df803d00220f341f78dbd01ba01a432f8683011e0ee424e80530255023e04780210372370c22b8550811f00840088001085e426c46e803f00860024662803b177e00f41e683ef1b7a0374034865d009e02941c09075083226d40bd81028023000421780111b7a112c23e4011800210bc84d804f014a0e041d9874b0a7612740048cc500762efc01e818b004206e46dc825300860f4c06e80690cbe1a0c32b812b002208046c6403b8092008600480b31896023c0238021085e0fa401d40218166312c04780470002383404c8dc11b7e36e425a85af001233140108d3701fe02cc625818b085e1bcc2768dc312fa1542047c0991b8202cc62583f700022efc047811101b636f46d9844b085a175c23f40998166312c2178098820715c40c584fd08aa34dc043800105f608ec6d58fc51b6e28c431d8baf0c51026627e84550166312c04380090002426c02783811ba612cc1dc82fb21c2042c28f40218166312c0108dc108aa13fc83a4021804236f40598c4b1b7e0fdc0048cc5008604440a88129033e355c0da838101c2073435286a90d1a1bac373815d19f6043421781031e1202640438001019a045c20c41298166312c1fb80211b7a04a408841518166312c1fb80211b7a04440c58129885e346a088cbbf01ba023a010c0b318960fdc000842d00423704088818b1a362efc04780d903b2355a088c0010166312c5bc875d022200040598c4b00423704216844b010e0fdc0cf89b51aae06d41c08419022e2efc06c808e822f15c413880470a6600dc129823b03ba21346d58231134e074a088c0b31896112c83a4021885a021c27f8435060200cc01085351db2029c805810b1e3502ce0598d57022e37040ad80b31aae00246628193002a03fc0d781a3036d02ce6df8087001233140218129177e05446dc83d70ef2044469b81910166068400a411187ee04a40888169861a37020a8c3f7025204446e08bbf02a2056e1868d3682a30e1c0048cc5032205dc11941298012073c0ea8014822f0fdc0888009198a064c0e7801482232efc068808f9b7e36ec0048cc5177e00f402180671b7a0f7421d80690e32198c355808f013336ec021845308ae36e46e284b50b82154c30c84dc811f36fc0338dbd177e0f7421d80430012)))) (q (q (q (ReplayFast.packedGroup 6 0x1d202bc0571805028e015812c80cf27044eb4039a012319200cc9f31572006401c9009059a04dc5688a01159100e600c90090646192c45080a500722ffc1d481fd0b1100e605182530a8e192c19182cd1b3622842d98ff1098a0b5c01c8eb700be04fc051864b06463fc426282cd1b3622842d9854704a600e475b805f05ae02c201ccb710072013c028804b18e62f840338995154d028e3258323114216cc16b8029014e028c0a180b188923362053c8a1014a2ffc051c05d0b110066051813920120c8c56088dd0c1e006405380b517a6099c1d48589075e084416040a7849e023c55e8abb12c2165411585b31bdd028e32680198c96006409b8ad1147a242c39e8a70813f23748b082b317a643f4600409d8146273404f89cf133a02744e886010b363ed4317898d0692060c60440a58c8e15ca04ec09f0139028e49e809f8bf604dc79089c8813b191c4e74099855a1352049c1fb120d023e00789910122277c047809d0011023e04783a314aa0264048800f0126264204ccf7d14b502460488a5b011e02dc007899100120264443409185ce239c525408f9472023c52c85630121023e047864b14b6134c7df40918122296204ec4a7110d0246048809f1472402452b8593145e45c479a85c9044a25342318e3314810246048808f001228e404e84c71495027647a809d14b6028c51c864b0ac62962051c08f001223d4092809d14b6028c670862319ad028e04782d7027d02760478009013e134c007813103c62642047c08f14b604dc04f408f9472192c04783230ed202744ae8a4a811f027c325808f14b1027e51c809f14b61684525409f801e264404987b1069d027652c855b0ac629541d18a38813335545254093910e277c525814b145e277c323903314b902460078990811f277c1d18a3914960efc2b18209110d01ae6aa800880d3191c17a406781a241b4423406382162882030c11f1255015602a84df1189015e023885480ab131480988b080a7395c68c8be918fa39440898e60809b253c4c4835112b5011e0238649065a01341cb849107520e740a3809d001e201402b8390809b011c04e864900a6103c02a804d1f0a2f92029c64b001e1924196806300c2019c00f804f08660e5423b919d2042159437485f30f42142c029406780c6011c04e864900ce10cc60287d080cf1924196804700ba29ec239846f076e00d428f824280c3018c324832d008e017404e848300ce01a4239858300c2090a034c4330fa23c14074821c80cf120c00f804b1b45018e0078056809b1924196840f009a10cc122847680c3011c04e8649072101760188bf480b715443f940578c92203411b40558c920cb4207804d11f2091c2e8809306c1014e81391b4809b103c15b86af0806163420a85ad06c211dc4ed40478c92011c28f82b3008e117423785d8808f432c02391372196140c24b8049013e102a024c433072a135423b40478576003c11b404387e2088a01dc121023e262a00ac0a1073e38ca004ca79001a00544ff864b15fa0c8c00491490c8e2be458090090b3615ca00ac00d0c96191c57e8fb5160100260068009001a00544b58a7900760d241aa835113fe291432582cd08222bf419f8a7f15f500ee76d800d0c96170c57e400d802a25ac021803b001a02e457c403b808615c457f803b13fe003c4d98015148a29e4861834b1e32011c1bc837715f2037c741856703ee3c2a023c1312185010e57f803b0bba27fa00aca790023005400889ff008629141a583770542011a021c043002b003c4d9801115fe15944ff8d7d0029010e02180478c962bf2021c2a1002227fc129800f13660dec6be8af92012229c01481c7122100460088afb00862bf48a480148087192c01dcaff00430b9c3884015a0122be2008c571002200543258011802208ac8b88afc802300442b8864b002b2bfc659804c802315c41298ca915fa24444c388a6801b452457e8f7d0c962bfa004c64716010006000806a80070cec8b440018086000400881b5004236f400a80e11896000c2108d4b031607343528047001a1da2001c021002a312c006800300aa014a001c011004236f407080031b7611040da807f00123314021803b00c219e433b86510cb61a843468f07031606340e88d37008e008400a8c4b009e36f400180110a160dfc02b8cfb009237142e28db306ee06145b6856a80af000401080151896013c0518253010204348a98fed006e2dd4194833b03ba3cbc6d5403b80420054625800d002236f407080031b7611040da8043007633ec02b80471f2e371413c827f1b6636ac02d8b6d0b7e062c23489af0399011e0068021002a312c6dc8047221232fa023c0031b760df478986d1004236f40708009198a010c49f804714da2efa02bc021002a312c0278081002236f407081b50a16000c6dd8009198a010c00086a50dc607340e88ea30316063414f80a31a6e36cc132810d22a6090c88685028077008400a8c4b002236f407081b5008600ec6d980570b7e016c6e280490d1a1a940e681d103162db414083768093002466280fd001a0044021804880b709c401080151896000413f8dab04ca0ae202bc009198a03f40068021002236f407080031b76110402184690dc61a345f587691b7100ee0048cc501fa003400880211b7a03840018dbb088206d403f804304ba) (ReplayFast.packedGroup 6 0x4dc55f413387f62312098cf7d1571020660586471609018e120826d0102025404d814302f2018a08bcc23002d044608b81112005045e3068b1f0012121c25081118c1a0a5a030c061013903f607e8916813f2fbc68e815f1afd00e604f80038072192400191cd22c20acc11c826f02220dd40994111889e32c43ae40398be2151a001c547000600e4001864b17f60ea402381170aee0022001c5f10006366c29888dd18ce2daa001c6490006096406085ef046e192c281813102722f540ec84e9158e044417382e91155044622381111b0d04e622d85ef0a06096409b844707460a5c2728e3d1cde39ec17e8dd0826308dc0018131089a1bf2098c64b08be11c42378bd517f5000e2f88d9b0bd217bc11b864911ba1454212864b0a060ad42ec8003179603ac13740038aca1ba400141178752133202bc04700ae08dc202851881fb290c17040e381c610ec04940dd8c02166c2ad85251dd609d42ac400180021942065c0011909024e000867c802f000400b4089811240245924089965225cc27381c30542024c0fd892105be098c08c8089035902c612c851e8157133c58a408d8c8e2cd203fcb3500fe1924598407f80fe04dc03f8b2d0ace0c6c30c407f966a01f63238b3280f7042c5b54079800206c407e871b1df21a2c346866b0d4a023414e81ca80ef113c0664027a1724164825401582320052001c4471bb9000600180210002000c3cf85ff0ac21862000c79f004e000c3e486150bfe186403c835519d616442a6807716063a04172800080ef000c2ff86191efa15348cb807680f3000c7be807b00f204dc001407b80063df409b883c80f319244204077801e1e22028c319052a0c5a013c003092a037430e400380061f2403d8079032e071c39440038ea220bc3238003101e01ec03f883709f6200a005c1230011000e323814f000600a4013860f0646002a013c0030f92192c41b876b104e09843cf400b859a01dc03d807f00f234a40be83631a8230b41a284131492091c2c3852310b9000e3238051022e009c03c807f00fa3164001800b18ee4324531400b80fe009c03c81170156323400581688157045c03c807f004e000c43b87c118ee01440ad8189184a002c6458147098212e463f8ff7191101460ad8003022e009c005864700f201fc065887703123094645836d18ee014422d80ab18fd014603f807902e1009e005800302b6045c01380510c8e01e403e87c118aa38cc03e80790ebe062460f8c5d1d321f64055c4c1028d014608b80030c8e0144798826a80a301e408b807d18be002c3238c5d02ba3152013c00b0006056c08b80790f4e191c055860f06d6385474080510272062401340ab8006056c3d38647203a014483385010f3604c2028c00b0c8e045c03d8079186e30e40ae8c2e804f009c0a3807902ba321c2608c26804f01e463d8c7518421304401400b82b6191c28d400382b6045c05886470c96000c3ac811702b602c4323864b000601ec03c807d001630ac61b870b0356090411c876d1d6a014461c8c310592009c1b78f6f185e307431584c11015009e7e5910322c9002e0588117031602ac005807900fa009c19d90db18ba314c7e682ff0c4630ec60f874918b5009e0138179022e056c0588141194a01440de90428283191c325842b0007017c03b807f00f201f42198c5910ee252c11e8239000616e463b8c8d1d2e322c31581508163191c0a080b102b6045c0b981750ebe0a940bb841b030e20d4307828a82ef045c8be4175867609040d29103083505ce08b815b02821d9c03b88350f7a115c5c84141822e02c4323917d022e01e403f887700fa316419d8c770482056c325817281630504058417380f201fc03e8c5913aa14740b8cc8d02d3322c0aec62b106d02c608b887702b605e4323807f00f221dc3b08c43031602ac00581550a3630946458b2f0e92057c6448b7d096202c20a0c15b022e0574323814100ee090442883ed0ebd057603b841b172220d20adc117029e05f41cc81a92206056c32383ba82b701dc0be887702ba003c03b903502fa21dc8b784e102b5057632384070a3e056e0be81a90a0a17cc1378a510681054603f807d1091053e323814e82930d4404741478f86202c1a887ac822f191c08b4143a05e0b5403141178c9601ec03e8837022e050c3e44117828e0544050880f022e05242868802822f028481782c3022e0b5401f415180fe01f44138837029e0e648158820829f20dc3e4807b00fa050a0a4c07b0fde2084141880e828f191c3258827106e051c40782a91005051e3e4807b00fa05f40a1c333011d0506325807f00fa2084413902b106d04e66288c930aaa320a098cb3b1db104be12089c71eee1632096c0db013902160428087018603143ad412ba30a027208bc0350a6e08fc08b4129806e2b0c8ca412194ea06a208bc58b0f8a163a089c037227a04ea088c219118903fe66482d301fd04367028e1706e635b2085c0270051040e89385fd165503fe5ce816b19f103e61db804f04dd00ee429803b11da048c46f40e98ed20f8206fc55b0abe2af206ec0dd026e0be206ec49513d9036e791808e81af003c04e40d3806204bc08488a881a303445a4855b16a5034606885611935034674481808173048c49940b5801e2662059c331031a3c8a058c00f0615029e191800f016e)) (q (ReplayFast.packedGroup 6 0x1640b440e780061f5a04ac0e90031000e0019160808f0b541974003856609040a3833b044a039c313800f000607fc02380110fee3ffc2c883f722d61762023c241008e003c00181ff028e089474581a2808f039c313824106760254385800f008e0274010c009004224ca073c64902ed025615980950c92378204ac1e303fe025441a826b028e089429381db01ea077204ac0e7012a076a073c1d901ea039a0f1c1e303ae037e61480de83c73c347c885d881cf039c1358835044a003c0a3800303fe149c0eecdcf0af106860f181038a1620140f340478072051c0ff808d008e146c11b81a10eba0acc29385d90996099a046c08d0142040c023851b046e06861ca826e8207040c046417b82f60042081c08f002a0272046c03903fe023408181b506b602740c2854303050616065818c8207040c046803903fe05dc0c6813781960272081c08d0206051c01c81ff0a4e06840cd8a81057a04dc8988010826f05f43c9408d813a051c01c81ff0a4e02340ee8183030a0acc13382252162401409b801083bb02340da818b80b2023a046c039028e07fc293808d1eea00440f3848d1d22068a046c147035206040dc808d00b207041668f750022079c0ee90b11d8613da01cc4b7007103866b0801080030d5c1ac83490912062c1a0816d210e143c31583730b9a038405c8000804300848d941ff80422d22030c02100c107f60108a5a8113008404441f780422312081c021020504ae010812a809b008402641f1804214f20ccc021033107be010840c83cf008422341e580421eda0f1c0210f41077e01086d483bb008431941d5804243120e9c0210fe90746010882a839f008441841cd80422bca0e5c0211651070e0108a0a8383008452741bb80422c7a0dcc021138506de0108a32836b008454941b380422b5a0d8c02113f506be01089688353008456d41a780422bb20d1c02115cd068601089a2833f00844cb419b804227ba0cbc02112fd06460108988831f00845a9418d8042285a0c4c0211545061e0108b68830b00845774183804229a20c0c021165505de0108b5682eb00844ec41738042251a0b8c021120105a601088f682bf008449b415d804225ca0adc021124105460108b0e82670084099414f8abe00620a3c021169d050e19d901c828326d400841398922004209bc16d0f2504c616685f4804300846068f7d1751005e3568016812338cc11e83970121047e0bc90cc8203140c00840fd9a060042071ca510a8103760e3811f033502ae4818f18812747441668f7b01230eac0d340218042450a046ca85111e0084048808d1505024630a8090811b450c88883a3011902467be8a8480ff0dac17a80fc80fb245404e40119512004406b406b8ac60062008c01101220402008c06b03f622ec55280111ed6283c06e8811012501ae03f862711762c5407180ab00fa44f445d80dd014e01aa080cb1500fe189c45d80e3941e07c405ac2bd1d8902ae4ba88bb0a76024406e864b00fa017c08080e307462dfc00c847b0156037405a8b150f16052c68586231a4104060488a0e81c7002425388ba8123024405ac0dd0c962cc2048c09100fa2cb44ba805f01c600643c580b481c70e8c45d80c98172002205ac07d00be16fc1e6847b01ba0c8c2b18e388123040405a8b3505420ddc1a8834901ba183c1918a27012102d60718b3702022cd412980dd026202d480480c9167904c659b917900f9040632380dc81c7192c06ec0e301ba2cb2071cf7d1665037e4c9800281bb04dc59940c98456167c52f4015802a3c8a046c61b09ae002203ec0c90c9601f445d800f013a248c08f812c80fb032403e8b3115123ed4046407d80fa283a064c1df166501f601082cd1666183c0648b3100fa2cd41a4881a81930d048a98323062d01f6010807c816b192c52940938a76029a02cc3510a85006600c80dd016a051c0a88abd1142206c1a4857d00b2089452f801901ba02d44fa8fb514dd01660498147016a228455e833f0be2151c55c80df230e172a00cc0dd016a054455e80c900b229bc5098a3b059a051c05a88a101ba18043178349028e02d445081310c1e0bb406e86010646006418a80df040501660648147016a05444508abd05da037430085290af218b4317827d0382006406f84d1217e1cc42e580591a463b9407140c9828e02d40a888a1001e037430089cb182a032431740dd828e2b0205ad009157204c432591491579024e05a9009012502d609880930c962af405a80dd0542051c2d988a10202003c4f98fb5135a04e44868029233628fa080c1310c962af429d82ed001e0c8c00c89ad15a604c4307800f1c420c8406440dd812602d40a389650262192c55e853b001e050449c40939572051c098815b0126053c4b24093957205743b1815b016a04c4065864b157a037c0a1859b0b96206c3a282a301ba0d6477280928197180429281e719d643041aa9033222a0de480d81010b4a168c0ac84bd0195057655c815b029e04c20adc0b5001e051c4d6893902a22af406f845882a3192c09840b58262254c05a8ab9001e26640a7c7990c96037a05ac0b50262192c55e814714e6166c29d86010c5e0064176857d0a8e40242f88a0114dd051e3238130822f078408b41438a4a166c3008557088a39aa0a0cfb5003104e61fd889a826304e40988abe8273) (ReplayFast.packedGroup 6 0x3c024808b04a6018c0a3809d034607440e78f231e32011402a809903fe45c4035801721b902662ad8055801e02740248f191e4601140458063028e192487481cf03a2068c12981ff0b2645c486e8055002f08b41fe8599040203ec00b408b80c6051c0248229032d01560f7806b0b910126324800f0092023c02f81a3031e02740cb8859036a022c80780dd044a274c0d18099001e0124047805f0c92063c0cb812b022206d402a84e68133026442c805f011d0266324818f011e031c1b2800f009219240d181b5032e02740e881bb01160a84246825f06ee1b0c11281e104fa07e408d841d014605b40e28098818f003c04e8049026605cc074819a813307241fc84f880c307ec04c40498216023c007809d028e1924024806113a60894063849880c3003c09540498092018202ac11904c201540f7842903262162030c00f00c207da088c00f02d1042e047805f0279008e256819d0046040207cc243113e333a079c305048638a469f84ef1c45039e073823b04922f62073c25717bd038e10484e1002100860078049013a0084001c64d0006003c0d040038c9a000c3de82410ba6099a06fc08b10b1034e6858e3502c605845ec8eb11add02b654081cb21060572051c1b509ce063a03bc00f03fe01f403b40a1810e082204cd00903fd024e0be834080ef01240cb4063a01245240ff405f801e027402480292012015e0cb891503fd012602480570c220b344e9823d23a20d9402f809b1ef62daa02fc04900ae18441668f7b00ae4744024836513a608f45b580570092299402f89d3044a028c2c8915f02fa018c0b6850b021604d40de826e80bf012402b89d3047a08e41128a6502f20b3430891d106ca017c050809308da3dec07980f880af01dc02b8099067638ca04cc057013244f404840998132015c05081ab02321c2c024807706ce0664071409980ae440c3854057809201dc31d80630ae2003c04e805f013205f400880570282034c04381290832440c291409983fe149c0dd848d1e4a063203bd02d00ee089411c809904ca03cc07380df0159042e8438dfb0365037e0318049001e027402f81ff01be05f40f5812081cf01dc112823901320994079805f00c6003c04e85ed0682039c0be40ad809202b432240f3809240b402f81ff00c6003c048811101e6468c32240f381e61c2c08f81ac81e703cc2cb4099a08601dc1128063001e027402f81ff01ce05f41a085f30131039e0ff822501bf149c7ff83ff021502b602f81ff00c6149c26580768147017c0ff87f700c501de13380490c920cfc2f6834302fa40b402f81ff00c60aac5c882b100ee191422b80ad1902061415381a680ef05b4324850b00ee115464081851d8e06a2031c04900c6051a024c05f03fe028c0a38527009205f43268003068217cc10483f71335028e024817d04820d0c001864c8093193402481a300be07fc00181770146051c0738411026e0272051c3ff0c6a06ea04cc8250411017e02f80df0c99017e4c980990146017c4e9915f044a164452f814680bf037c04c8993001e051c04e805f0a520614085c1b1084e06a2011c0231c5d028e89e810b01be142c4c9814701460ffc86e907102a1028e4c9814701be017c0d385930145042e4c983af073618ec0858b5e8133264c02f817d013218ec1a085f31ba6082204cc17d00ae05040088087071a02620c2c347018f164c0c740a380be037c0d381d322e2089402382670b320a6c03585ca813323ac094405782fa0842024c0a10c92192c0018099018e0abc085804901460fac23b8ca48093192c00182af00ae192406380a1009104de0bb8185036903468148146814f335c3b48ccf047609245c18cd101e21362046cd0b02b235ba011ce3709de350a00ec0a7003a098c068401d8c9200740538176803b029c011821d07e20fbc1d283a3072607fc2ad818f08e211e4007809d045e0acc0da808d0eba216409b820b0e7a063401b801d011d02360078627011a0612117c00f013a24540cb421d814e1184035825b001e063c1d48bd5034600e442c905d032d082e10e826904163a02046cbe30946023201cd009007104de09b81fe814f192c1178263014e0bb412e83c504e609d4323826d04ee3f8c381820d04e109de053825d04c608bc2bf847509563f8c1389141020109d612e8263045e09cc05383550c8e15fa139c14f153109c60a78b2284db218c12c8480845f029c12e83c507e20e741f7864705da30441b78fe302ae3c341178a9106aa2d52117c20d045e22d2131c3a31979029e12e80a70c962852053c0231fe2137c325847b0752029a12ec55b04c6097403583a31fe22842131c4df00d5097603583a30ab60972130c1390965097654686471f6a2d2a12dc14f03fd095e1218e3883ab07540bb424f84060842036c3cd00d901be1e6806e80330f8c00c424987a20062122c3cf0031090e1e98018847f0f7c00c423b87b2006211bc3db003108d61ea80188467133c00c4231877e0062115c56900310886276849a843313b476c40118a0a0042108c5070021082628480108407103c00841eb8a2e00420bfc17f002105f60be801081a7125c008405d80ba034a0f2c1e903c900768e8801c80ef020c03b41e78c9612da040c081160d079610581ea83c7473c1ae41dd95aa06e20b4c1e5025503a606e81f680b3))) (q (q (ReplayFast.packedGroup 6 0x8645a8e6b117100460088e8d041100660198e31000600cc0108023007a0062011c0030076008401980710c8e008c007817d00ca137c130817f027500660018647003202bc3f4403b800600ec3238023001e03f4032814103e900ee0018d01000600cc010803b007b0fcc7f8403b8006191c00c825904a23862019c0030082008432380230066137c71b8065028200ec1768bd900320554685805f19a200f41938ee700d9017e00784168083000c323804113fa35ba020c003008200843238ecb0076192c011803309be2f6471c8019001e0364037865d0d12017c8b790471f7238ec2a58e2480bf0bb46688b810e0a342a020c0030042191c011803309be019201dc0030042191c011803309be003c00c886d008202c470c80af00be075c09f8d6f19a2383c01d83550b55017e32a805e8083000c01080411c4a191c011803309be2f6400c800f1c6e01940a0841702a63344685803d037e1304113806c80cb003c00c886d027e334488d88a68083000c010864700460f9c019c0030c4a0fd425485eb1c2a0402010c0211c6a1da471282351c7100862718003004238947a08cd10032191c07380232212012c26c8ea1170a31ac06786551ade381c02081931c6e03f42228eef046201e46854023803200e4063402180063aa400c8fb10c8e14b471b401980ca2f6400c80231d520082011c0771ade0064019806505e6034c27181d7220612b4011819d1fca0822019c0771ade01945ec801902aa00cc88183c3004101de007806517b205ac0b28bc900fa38d200cc06517b201dc00c80891a16058c1f38e348113000c88181570c1e043c21240198006003c0328bd91ade05945e4801919a23bbc05b810503ea04fa03bc00f00ca2f641fa80771ade05945e4807d800e334203bc0031c4a38e42a58e3b0c8e192c143406580ca0fcc0328e3100ee02347a08cd080ef003c79b8cd10016000c77780651e6e38c46b784df22120694325830900d638e2032c0031c6235bc71a816102ce342c6688ff11edd0066032816517923dbc66840158006192c007807700322d2c5aa822b013a022400a81950f32260403e809b2252173a03ec01916962d54115809d00ee022400a879913023e9464a83b5169a0e1403e808f029a43a45a8407d8032000c4638b21152a20e439b834f1431005641c854503f626040488015011d00665aa808916420ea40ca807d00310226004809d0172231a03bc1d700ed01f64638233164101de707876900ee08c459040779b0201ac5aa40678646000a022c3030089018e325800280c307ec17b894480bf03ec1d6817d068217cc1044049809205f2005c00b0139016602b814f1195015e11584c2804f191c001402181ce0084715400181b62a345a38819059a009c4bc82dd0542420c2ef837b069200040494027859a2a345a382dd0bc6177c01382eb168901365468b4710360d240268b451426023c208897901ba22fa026c1251e4630540474045801e075c184813f196900e651588c6804308fc712401781fe02bc029400d8462143404f4003801e005c313864d001a008401c8002802f000c00681770752005a010c00f036a013400b81770042017c006810b009a015c0108059000600341cd9009002e00340a380450206399a02fc00d0746000a02cc04d001a000c02c83a303dd01660268003001a063c0308731074601aa02bc00320120034010813900ae000c02c817b17f90166010804d001a000c09c839b01c5015e04180a08043000c006804d00b200840f3809d00ae018402c80770345015e006800303ce03a40ad4021809a015c010807d00c60772010c04d00b2005c010805f00ce057a031c04d0042015c03e8fb515aa022403181c280fb000c2ca9009028d015e00b80030396061c02b81a680ef005c0ea83ad00ee244c0a34077800600341d18cdd015208c406f8c8280c3005c0bb4059802e000c0ae81af0322015e246850d0c0618b42798e910b220fdc06840218042016402b819080b30084001800d011e0164324818103aa079c24684f502bd0166010808f00ae05d478c806103be07c202bc017009b000c1d4800c804307f4001800d06a21c040dc80ad0166079c0ad40038236000c090800f004201f403b81b5022207fc59f8701009a24540cf402181ae015c00180590222008408a811a80af044401081b50236015c0c5809c80af003456e825b00ad04560a481b480af39cc0ff4003801e003408881150006015c04e411581ae04440bb808f022a0d440da4115822a180c0dd4115823e045202cc1110042048c02c80b303062cfc0e0412382222a040b88189177206da090c12100fa035c0888a8101160602090c07d00ee023a08fc16d066102ce059837880b3008402c406783ee071c27380dd00cd046e088817680fb046c0cb81ff001e01f208dc11102ee0444010808f10b206d4007873d01390456006863101f904460ff800d0c92005c1ce8111046245240e541118c92003400b839d08861da40888ac71ce1044681d800c821713a413040fb9d960bea063c3ad1c6d028e28f8203013304e408040458272011202cc05902bd022e1a884eb2215018e60a814680ab080c12782090bde0c92006c00d01ad012608a8220801b07dc0068123052e3e1a006c1cd03ee35540064045828a038a00cc23100d6006200bc649031e) (ReplayFast.packedGroup 6 0x4600180070e06004401380630ed20254136847b003a10ac21880ff04a2014a008c063000e0354019400d801a3c3471883f4801b0e4c88183ca80030854000400b80da0002004c2170001001e01e8000800b0464096400380ce0006013800300c6004402f8001001e00140038b810019001600a80110006018c02f8001001e00142578383002e3cf4024828e800b0054001801107e60f9c1f7806300be0004007800922463b2c002800b059e0b4416684170032156c022401983ea08640d6803f0201002e00a806500a1002600a801100060fcc02f80010a760194007800b0032250c004838100360e8456683190bea0c5c0f6838f0b0e0e24023836c80370ee402781bd04450066001801100be018c0008017801e00368a480448013002c008800307e6018c02f800f12863cf40049103178606b4027800d097e0e9c111400d801e21b400a801100060194031805f000214ec46383b9070a04c4047808b1ce6156c44940098022000c02f800f002a250c1f7806500c6000429d851f019a040404b8f6904320024166806f144e07b47bd853902861d6a005c0150022000c1f983e707de0194031805f000214ec007916f219a041c0848b1b0e1e182402a8319062e0eb41b68fc1205e3afc2c3845f08661df4111400380c6000a004c01500ca456c16690c90625000e0018019000214ec00a8065001e0d7c00f80750042020c00d802b005e021c102910701e5000e000853b002a003c23d90a500e900060058001001200442628eb880030004804801100be018c2d9801700061da4716823b04922f8474a801880170004031801116422c742cd800b00be01ac80480028017003c458809d00221314004800b1f0d000600a800d00c6004402f800f1696027400488bf001601340008924801b00343968015001e01d2006c015001e00344218074801b0054032800f06be007c0108075003600ac01780bb018603141028807220e3c040ed800c804300442718015001e03f40418074803f005400791cd00e900560ab801500422374144801f170d008600a801111ba278a00fc20f017e136200ac0150042003c00f809d00164302010c01f001e02740048d55140d005600a887b00c6230c7da8890803f007c448887b003e018c008805f00b200543138355222a387c51582591f4204e4021808d00b5007e008805f002a189c007801f00f2008435e80190022017c88183c90c4e27f407c8063050e3a846ef873f0c562f82010c01100be018c06a401f803e3a54008805f003e02f400c80210022017c1248d111aea056425880a6804300446848d6d09620564667401f801e004402f86bd178500560138015001e0274008805f004e007c45788cf110622e424382f6803f004402f8027003e004402f80270042355450240218022017c013814b1aaa34440318022803f003c00489c5094e283200bc0150b36208a008c017008217ac03b8011003200b4031802707e20f947f18157040e007c0108e3c803f00e400f876f020100866878e290976008200fc3e500720404225842b0112423c135801e80472c442ad8080802f01dc03180351502005c0138231004500d6013803510c6004400c825900e100d600880191f5a00b401a810d188208d448f40358022006474a8011003203dc03e802d002e018c01380410bd6095401a8157040e015c01c8e4280fb01f4048802700c6005400b800f013a032c5a3409180c6005c50e814f1ce501f6008801900c63eb454082311c4e08cc449401180ee00b400b8063004e02440498011151a156c5484011805a01dc03e800f004e018c00b80410bd60244049809d0022284405a8b188023018c013855b16aa004450a409382ae0c72008c00f013a009c031809107f63ed458e89290bb61c4c008817d011d0246448887b11863ed4463408d86d60794177407d869201f402085ed00ee01a419f8e81011a0fa410f408d80ee3a042308063004e0fd4039808900b616cc149812f0572086a044ce810eda016a03ec76900fa08dc1228e2a80fb1da471382491c7d01ee651802880f3218c0ed402d9e1a00b4019c09501da1362016c027220601dc0318287006600b4390807907d201fa03cc21318d1010e7548fb1020100d67f1848108960402019c02700ee01042f6802d00660cfc7408e31043d00ce1b5886304b2298c1458ffd094a0762016d12300c63a747188222804b00a439c8b6a803f1f7c0214017808217a42a340138b06003c0098261004e1024009801700ee00d406083c30062055407280ef017e147c43180e10132007c01980a32086093417a820d188e25c200fd00915c9004e46e8fa50182005c07880350786039405f84330026007c0138077042a07cc2dd807e803f030401a801701e23e94072843300260f0c013801f005a00c44d080c1017e01042dd802500ca078c0f4807e802f2374013801701820d347d2809501ee03ac215851f013209bc03b8035003e00b456180bf00623ff43a78f55048e093200bc063004e030404a80eb006a43241e180790062055446e834d08ea007403b801680f303d4076809480070294001406980d2000a03bcff1000501c65d8800280df3f2c001406d8c42000a032c60f0005017e26f800280831894001403d8c46000a01dc2db00f500ce49d826080472a44546801513d608ac302859b1435)) (q (ReplayFast.packedGroup 4 0x22006c0051121002e0018882800f001401388c7000a001c004c89100063ed443d4007804e0014007886d11b2001c001887e800f232c0658892800b003c00080c90139000600380030022003c0068001001200141304009804e0274034808f063e05bc4968b3f1239000600a8001001200441c983a5000e003c013800b00c6005c0428b8d03e62b0c5cd803717c6124c2fa8119020e0d1475f80130bca027200bc011002a00040048393074a003c0138063000e005c00c84b3090a17cc6cd85b3194601ec009c0130022001c006800f0746000c031801b168e02740308334803715ec8a487e28033002c2578113027642541338028802f004400a807300120e941ce8007006200ac5cd8be300ba352c1374015802600440038003004e0fd400a82591f3d00560088393074a003c003902d00762a742fb88e50965004e0088393074a001c00680030e060e74013800b00c63f8c60883e51d2a00741b780ff002602bc816803b153a2dbc47290950966041c6474013841a22c2008c0110ed23a540088009221209bc10280010006001c013806309b2012c05f80c110c6004c24985bb00fe005c00a839b2012092c5b74017800e0e5c2198a871539005600380630022136400982050096124c001802710c60024884826f001e0ed417183850049) (ReplayFast.packedGroup 2 0xc6000c0028001004e2364006800710fe40241aa909911a100060008027000a003c003800d0012002c1298735115e21b429d80031106402415e88d5126645c48688127023a122c08b8f6a801721b4005800110ce22bc055912d011e45e442f4009800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28290 : (runProg 6 (evenMask 217) (s28290,get4 s28290 0) p28290).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h51 h54 h58 h61 h64 h76 h79 h82 h84 h96 h98 h107 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u115 := (R u51 Z2613 51)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28290 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4594 u48 48) u107 107) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z887 u20 20),Z5469,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1893,Z6886,Z1893,Z1893⟩,⟨(R u57 (R u51 Z3029 51) 57),Z7681,(R u57 (R u51 Z3029 51) 57),(R u57 (R u51 Z3029 51) 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4811 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R (R Z5618 u48 48) u96 96) u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2081 u112 112),Z7017,(R Z2081 u112 112),(R Z2081 u112 112)⟩,Z3412⟩,⟨⟨(R u1 Z396 1),(R Z4989 u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1374,(R (R Z5773 u48 48) u112 112),Z1374,Z1374⟩,⟨Z2339,Z7224,Z2339,Z2339⟩,Z3824⟩,⟨⟨(R Z646 u79 79),(R (R Z5297 u48 48) u112 112),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6735,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2757,(R Z7472 u116 116),Z2757,Z2757⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4659 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5498,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1924,Z6908,Z1924,Z1924⟩,⟨(R u128 Z3104 128),(R Z7740 u28 28),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨Z293,(R Z4846 u76 76),Z293,Z293⟩,⟨Z1197,(R Z5650 u96 96),Z1197,Z1197⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R Z7051 u116 116),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨Z453,(R Z5027 u107 107),Z453,Z453⟩,⟨Z1424,(R (R (R Z5801 u48 48) u107 107) u112 112),Z1424,Z1424⟩,⟨(R (R Z2453 u79 79) u107 107),Z7283,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,(R Z4012 u76 76)⟩,⟨⟨Z683,(R Z5349 u96 96),Z683,Z683⟩,⟨(R u98 Z1751 98),Z6767,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2839,(R (R Z7537 u82 82) u116 116),Z2839,Z2839⟩,Z4364⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4691,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,(R (R Z5535 u48 48) u112 112),Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z6939,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3256,(R Z7765 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4885 u48 48) u76 76) u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1245 57),(R (R Z5692 u48 48) u112 112),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,(R Z7080 u116 116),Z2207,Z2207⟩,Z3547⟩,⟨⟨(R Z490 u76 76),(R Z5209 u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5835,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7356 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4068⟩,⟨⟨(R u7 Z725 7),(R Z5387 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,Z6809,Z1787,Z1787⟩,⟨Z2884,(R Z7594 u28 28),Z2884,Z2884⟩,(R Z4428 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5575,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2030,(R Z6982 u28 28),Z2030,Z2030⟩,⟨Z3353,(R Z7792 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z343 7),Z4940,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1317,(R (R Z5732 u48 48) u112 112),Z1317,Z1317⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7168 u116 116),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3690⟩,⟨⟨Z553,(R (R Z5251 u48 48) u112 112),Z553,Z553⟩,⟨Z1579,Z5861,Z1579,Z1579⟩,⟨(R u51 Z2671 51),Z7427,(R u51 Z2671 51),(R u51 Z2671 51)⟩,(R Z4204 u96 96)⟩,⟨⟨(R u1 Z817 1),Z5425,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R Z6847 u28 28),Z1838,Z1838⟩,⟨(R u57 Z2945 57),(R Z7633 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4488 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4616 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z944 84),(R Z5475 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1900,Z6890,Z1900,Z1900⟩,⟨(R u57 (R u51 Z3033 51) 57),(R Z7693 u28 28),(R u57 (R u51 Z3033 51) 57),(R u57 (R u51 Z3033 51) 57)⟩⟩,⟨⟨Z247,(R Z4824 u76 76),Z247,Z247⟩,⟨(R u71 Z1161 71),(R (R (R Z5625 u48 48) u96 96) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z7023,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3422⟩,⟨⟨(R u65 Z421 65),Z4999,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,Z5783,Z1381,Z1381⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7250 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3966⟩,⟨⟨(R Z651 u79 79),Z5312,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1700 65),Z6745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7484 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4664 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1030,(R Z5509 u96 96),Z1030,Z1030⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z6917,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨Z3228,(R Z7751 u28 28),Z3228,Z3228⟩⟩,⟨⟨Z298,(R Z4862 u76 76),Z298,Z298⟩,⟨(R Z1207 u20 20),Z5670,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),Z7059,(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,Z3475⟩,⟨⟨Z461,(R (R Z5039 u48 48) u112 112),Z461,Z461⟩,⟨Z1447,(R Z5814 u107 107),Z1447,Z1447⟩,⟨(R u57 (R u51 Z2518 51) 57),(R Z7292 u116 116),(R u57 (R u51 Z2518 51) 57),(R u57 (R u51 Z2518 51) 57)⟩,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5360,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1755 98),(R Z6783 u28 28),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2853,(R (R Z7562 u82 82) u116 116),Z2853,Z2853⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,Z5550,Z1070,Z1070⟩,⟨(R u7 Z1997 7),(R Z6955 u82 82),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u128 (R u126 Z3292 126) 128),Z7776,(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4890 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1270 121),Z5703,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2245,(R Z7108 u28 28),Z2245,Z2245⟩,Z3610⟩,⟨⟨Z500,Z5221,Z500,Z500⟩,⟨Z1553,(R (R Z5841 u48 48) u112 112),Z1553,Z1553⟩,⟨(R u51 Z2616 51),Z7366,(R u51 Z2616 51),(R u51 Z2616 51)⟩,Z4084⟩,⟨⟨Z772,(R (R Z5397 u48 48) u112 112),Z772,Z772⟩,⟨(R (R Z1816 u107 107) u115 115),Z6822,(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7599,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R (R (R Z4443 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨Z163,(R Z4784 u76 76),Z163,Z163⟩,⟨(R (R Z1125 u82 82) u118 118),Z5586,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R Z2054 u48 48),Z6991,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z3372,Z7823,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z363 71),Z4952,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R Z5737 u48 48) u112 112),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7185,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3725⟩,⟨⟨Z561,Z5266,Z561,Z561⟩,⟨(R (R Z1600 u79 79) u96 96),Z5872,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2678,Z7443,Z2678,Z2678⟩,(R (R Z4226 u48 48) u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R Z5434 u96 96) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1848 98),(R Z6854 u116 116),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2955 121),Z7642,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4624 u48 48) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1001 84),(R (R Z5488 u48 48) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1909,Z6895,Z1909,Z1909⟩,⟨(R u121 Z3057 121),Z7717,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z270,(R (R (R (R Z4831 u48 48) u76 76) u96 96) u112 112),Z270,Z270⟩,⟨(R u71 Z1169 71),(R (R (R Z5635 u48 48) u96 96) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z7032 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3428⟩,⟨⟨(R u65 Z428 65),(R (R Z5014 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1387,Z5787,Z1387,Z1387⟩,⟨(R Z2423 u48 48),(R (R Z7255 u28 28) u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,(R Z3990 u76 76)⟩,⟨⟨Z657,(R (R Z5333 u48 48) u112 112),Z657,Z657⟩,⟨(R u98 Z1739 98),(R Z6754 u28 28),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2825,(R (R Z7502 u28 28) u82 82),Z2825,Z2825⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4668 u48 48) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R Z5515 u96 96),Z1046,Z1046⟩,⟨(R u98 Z1963 98),Z6925,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7755 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R (R Z4869 u48 48) u76 76) u107 107) u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1220 84),(R Z5677 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u98 Z2177 98),Z7069,(R u98 Z2177 98),(R u98 Z2177 98)⟩,Z3501⟩,⟨⟨Z476,Z5052,Z476,Z476⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5820 u48 48) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),Z7300,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u7 Z710 7),Z5369,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1759 98),Z6790,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2866,Z7577,Z2866,Z2866⟩,(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4732,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1075,(R Z5558 u107 107),Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z6968,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3318,(R Z7780 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z335 7),(R Z4898 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z5707,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z7132 u28 28),Z2252,Z2252⟩,Z3645⟩,⟨⟨Z519,Z5234,Z519,Z519⟩,⟨Z1557,(R (R Z5849 u48 48) u112 112),Z1557,Z1557⟩,⟨(R u51 Z2623 51),Z7392,(R u51 Z2623 51),(R u51 Z2623 51)⟩,(R (R Z4095 u48 48) u112 112)⟩,⟨⟨(R Z783 u48 48),(R (R Z5402 u48 48) u112 112),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1824,Z6828,Z1824,Z1824⟩,⟨(R u128 Z2912 128),Z7614,(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R Z4460 u96 96)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4796 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1129,(R Z5596 u96 96),Z1129,Z1129⟩,⟨Z2062,(R (R Z6999 u28 28) u116 116),Z2062,Z2062⟩,⟨Z3378,(R Z7828 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z367 71),Z4965,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1358,Z1358⟩,⟨Z2313,Z7195,Z2313,Z2313⟩,Z3750⟩,⟨⟨Z620,(R (R (R Z5278 u48 48) u107 107) u112 112),Z620,Z620⟩,⟨(R Z1605 u79 79),Z6716,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2719,(R Z7449 u28 28),Z2719,Z2719⟩,Z4244⟩,⟨⟨(R u65 Z856 65),(R Z5445 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1857 98),(R Z6867 u116 116),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2962 121),Z7653,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4528 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4649 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 (R Z1017 u82 82) 84),(R (R Z5493 u48 48) u112 112),(R u84 (R Z1017 u82 82) 84),(R u84 (R Z1017 u82 82) 84)⟩,⟨Z1920,(R Z6899 u116 116),Z1920,Z1920⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7736 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z289,(R Z4839 u76 76),Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z5640 u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z7043 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3445⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨Z1391,(R (R (R Z5796 u48 48) u107 107) u112 112),Z1391,Z1391⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),(R Z7263 u116 116),(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,(R (R Z4000 u76 76) u96 96)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5340 u96 96),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1744 98),Z6760,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2829,(R Z7513 u82 82),Z2829,Z2829⟩,Z4330⟩⟩,⟨⟨⟨Z35,(R (R Z4672 u48 48) u112 112),Z35,Z35⟩,⟨Z1051,(R (R Z5525 u48 48) u112 112),Z1051,Z1051⟩,⟨(R u7 Z1984 7),Z6931,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u128 Z3246 128),(R (R Z7761 u28 28) u116 116),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4875 u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1232 u96 96),(R (R Z5687 u48 48) u112 112),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2196,Z7075,Z2196,Z2196⟩,Z3521⟩,⟨⟨Z486,Z5196,Z486,Z486⟩,⟨Z1485,Z5826,Z1485,Z1485⟩,⟨(R Z2556 u115 115),Z7323,(R Z2556 u115 115),(R Z2556 u115 115)⟩,(R Z4048 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5379,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 Z1763 98),(R Z6795 u82 82),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2875,(R Z7590 u28 28),Z2875,Z2875⟩,Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4744 u48 48) u76 76) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5569 u48 48) u112 112),Z1082,Z1082⟩,⟨(R u71 Z2021 71),Z6976,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,Z7786,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R Z4902 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1296,(R (R (R Z5718 u48 48) u107 107) u112 112),Z1296,Z1296⟩,⟨Z2262,(R Z7136 u28 28),Z2262,Z2262⟩,Z3665⟩,⟨⟨Z547,(R Z5241 u96 96),Z547,Z547⟩,⟨Z1563,Z5857,Z1563,Z1563⟩,⟨(R (R u51 Z2635 51) u179 179),Z7416,(R (R u51 Z2635 51) u179 179),(R (R u51 Z2635 51) u179 179)⟩,Z4112⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),Z5417,(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1828,(R Z6843 u28 28),Z1828,Z1828⟩,⟨(R (R Z2927 u116 116) u118 118),Z7627,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4803 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5610 u48 48) u96 96) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2075,Z7005,Z2075,Z2075⟩,⟨Z3385,(R Z7846 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z386,Z4978,Z386,Z386⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5768 u48 48) u112 112),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7200 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3757⟩,⟨⟨Z631,(R (R Z5292 u48 48) u112 112),Z631,Z631⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6720,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7457,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4264 u96 96)⟩,⟨⟨Z881,(R (R Z5457 u48 48) u112 112),Z881,Z881⟩,⟨Z1873,(R Z6879 u116 116),Z1873,Z1873⟩,⟨(R u57 Z3019 57),Z7668,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4562 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4595 u48 48) u107 107) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z917,Z5471,Z917,Z917⟩,⟨Z1897,(R Z6887 u82 82),Z1897,Z1897⟩,⟨(R u57 Z3030 57),Z7682,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4812 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5619 u96 96) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2082 u112 112),Z7019,(R Z2082 u112 112),(R Z2082 u112 112)⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R Z4990 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,Z5775,Z1375,Z1375⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7225 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3854⟩,⟨⟨(R Z647 u79 79),Z5300,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z6738 u28 28),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2758,(R Z7481 u116 116),Z2758,Z2758⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4660 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),Z5504,(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1928,Z6910,Z1928,Z1928⟩,⟨(R u128 Z3116 128),(R Z7748 u28 28),(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨Z294,(R Z4847 u76 76),Z294,Z294⟩,⟨Z1202,(R Z5652 u96 96),Z1202,Z1202⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7053,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3470⟩,⟨⟨Z456,(R (R Z5029 u48 48) u112 112),Z456,Z456⟩,⟨(R u84 Z1429 84),(R Z5804 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2507,(R Z7285 u116 116),Z2507,Z2507⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z689,(R Z5350 u96 96),Z689,Z689⟩,⟨(R u98 Z1752 98),(R Z6769 u28 28),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R u51 Z2842 51),(R Z7547 u82 82),(R u51 Z2842 51),(R u51 Z2842 51)⟩,Z4368⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4692,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1062,Z5540,Z1062,Z1062⟩,⟨(R u7 Z1993 7),Z6940,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3257,(R (R Z7766 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4886 u48 48) u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),Z5695,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u171 171),(R (R Z7085 u28 28) u82 82),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3548⟩,⟨⟨Z491,(R (R Z5215 u48 48) u112 112),Z491,Z491⟩,⟨(R (R Z1497 u94 94) u125 125),Z5837,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z7357 u28 28),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4072 u96 96)⟩,⟨⟨Z758,(R Z5388 u107 107),Z758,Z758⟩,⟨(R Z1813 u107 107),Z6815,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2885,(R (R Z7595 u28 28) u116 116),Z2885,Z2885⟩,(R (R Z4435 u96 96) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5576,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2042,Z6983,Z2042,Z2042⟩,⟨Z3355,Z7793,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z344 7),Z4949,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R Z5734 u48 48) u112 112),(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7172 u116 116),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3691⟩,⟨⟨Z555,Z5256,Z555,Z555⟩,⟨Z1590,Z5862,Z1590,Z1590⟩,⟨(R u51 Z2672 51),(R Z7434 u28 28),(R u51 Z2672 51),(R u51 Z2672 51)⟩,Z4205⟩,⟨⟨(R u1 Z823 1),Z5429,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1839 u34 34) u164 164),Z6849,(R (R Z1839 u34 34) u164 164),(R (R Z1839 u34 34) u164 164)⟩,⟨(R u57 Z2946 57),Z7634,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4619 u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z945 84),(R Z5479 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1902,(R Z6891 u28 28),Z1902,Z1902⟩,⟨(R u57 Z3034 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z267,(R Z4825 u76 76),Z267,Z267⟩,⟨(R u71 Z1163 71),(R Z5630 u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z7024,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3424⟩,⟨⟨(R u65 Z422 65),Z5000,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z5784,Z1384,Z1384⟩,⟨Z2401,(R Z7252 u28 28),Z2401,Z2401⟩,(R Z3976 u76 76)⟩,⟨⟨Z652,Z5317,Z652,Z652⟩,⟨(R u65 Z1701 65),(R Z6746 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7488 u116 116),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4665 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z5511 u96 96),Z1032,Z1032⟩,⟨(R u98 Z1951 98),Z6920,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨Z3231,(R (R Z7752 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z302 7),(R Z4865 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1209 84),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u98 Z2164 98),Z7061,(R u98 Z2164 98),(R u98 Z2164 98)⟩,Z3489⟩,⟨⟨Z462,(R (R Z5040 u48 48) u112 112),Z462,Z462⟩,⟨Z1461,(R Z5816 u107 107),Z1461,Z1461⟩,⟨(R u57 Z2524 57),Z7295,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5361,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1756 98),Z6784,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2854,(R Z7568 u28 28),Z2854,Z2854⟩,Z4384⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4720,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1072,(R (R (R Z5552 u48 48) u107 107) u112 112),Z1072,Z1072⟩,⟨(R u71 Z2007 71),(R Z6961 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u128 (R u126 Z3301 126) 128),Z7777,(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4891 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1271 121),Z5704,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2246,(R Z7118 u28 28),Z2246,Z2246⟩,Z3611⟩,⟨⟨Z503,(R Z5222 u96 96),Z503,Z503⟩,⟨Z1554,(R (R Z5842 u48 48) u112 112),Z1554,Z1554⟩,⟨(R u51 Z2619 51),Z7367,(R u51 Z2619 51),(R u51 Z2619 51)⟩,(R Z4088 u107 107)⟩,⟨⟨Z779,(R (R Z5399 u48 48) u112 112),Z779,Z779⟩,⟨(R (R Z1817 u107 107) u115 115),Z6823,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7603 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R (R Z4444 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4787 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5589 u96 96) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z2055 u48 48),(R Z6996 u28 28),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3373,Z7824,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z364 71),(R Z4953 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z5748,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7189,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3727⟩,⟨⟨Z564,(R (R Z5270 u48 48) u112 112),Z564,Z564⟩,⟨(R (R Z1602 u79 79) u96 96),Z6713,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2680,(R Z7444 u28 28),Z2680,Z2680⟩,(R (R Z4227 u48 48) u112 112)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1849,Z6864,Z1849,Z1849⟩,⟨(R u121 Z2956 121),(R Z7645 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4628,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1002 84),(R (R Z5490 u48 48) u112 112),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1911,Z6896,Z1911,Z1911⟩,⟨(R (R Z3069 u107 107) u115 115),Z7722,(R (R Z3069 u107 107) u115 115),(R (R Z3069 u107 107) u115 115)⟩⟩,⟨⟨Z286,(R (R Z4835 u76 76) u96 96),Z286,Z286⟩,⟨(R u71 Z1171 71),(R (R (R Z5636 u48 48) u96 96) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),Z7035,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3430⟩,⟨⟨(R u65 Z430 65),Z5015,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,Z5788,Z1388,Z1388⟩,⟨(R Z2425 u48 48),Z7258,(R Z2425 u48 48),(R Z2425 u48 48)⟩,(R Z3992 u76 76)⟩,⟨⟨Z663,Z5334,Z663,Z663⟩,⟨(R u98 Z1740 98),Z6755,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u51 Z2826 51),(R Z7503 u82 82),(R u51 Z2826 51),(R u51 Z2826 51)⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4669 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1047,(R Z5519 u96 96),Z1047,Z1047⟩,⟨(R (R Z1974 u110 110) u118 118),Z6926,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R (R Z3237 u61 61) u191 191),(R (R Z7757 u28 28) u116 116),(R (R Z3237 u61 61) u191 191),(R (R Z3237 u61 61) u191 191)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4870 u76 76) u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1221 84),(R Z5678 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7070,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3505⟩,⟨⟨Z483,Z5053,Z483,Z483⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5821 u48 48) u112 112),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),Z7301,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4044 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5375 u48 48) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u98 Z1760 98),(R Z6791 u116 116),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R Z2872 u115 115),(R Z7578 u28 28),(R Z2872 u115 115),(R Z2872 u115 115)⟩,Z4400⟩⟩,⟨⟨⟨Z88,(R Z4736 u76 76),Z88,Z88⟩,⟨Z1076,Z5563,Z1076,Z1076⟩,⟨(R u71 Z2016 71),(R Z6972 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,Z7781,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z336 7),(R Z4899 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),(R (R Z5710 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2256,(R Z7133 u28 28),Z2256,Z2256⟩,Z3647⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z5235 u96 96),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1558,(R (R Z5850 u48 48) u112 112),Z1558,Z1558⟩,⟨(R u51 Z2630 51),(R (R Z7401 u28 28) u82 82),(R u51 Z2630 51),(R u51 Z2630 51)⟩,(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),Z5404,(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1825,(R Z6839 u28 28),Z1825,Z1825⟩,⟨(R u128 Z2913 128),Z7615,(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R Z4464 u96 96)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4797 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1132 7),(R Z5597 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2068,(R Z7000 u28 28),Z2068,Z2068⟩,⟨Z3380,(R Z7830 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z368 71),(R Z4966 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1359,(R Z5759 u107 107),Z1359,Z1359⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7196,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3752⟩,⟨⟨Z621,(R Z5283 u107 107),Z621,Z621⟩,⟨Z1614,(R Z6717 u82 82),Z1614,Z1614⟩,⟨Z2735,(R Z7450 u28 28),Z2735,Z2735⟩,Z4248⟩,⟨⟨(R Z859 u82 82),(R (R Z5447 u48 48) u112 112),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨(R u98 Z1859 98),Z6874,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u121 Z2963 121),(R Z7658 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4650 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z5495,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1921,Z6900,Z1921,Z1921⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7737 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z290,(R (R (R Z4842 u48 48) u76 76) u112 112),Z290,Z290⟩,⟨Z1182,(R Z5641 u96 96),Z1182,Z1182⟩,⟨(R Z2131 u107 107),Z7044,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3446⟩,⟨⟨Z446,Z5020,Z446,Z446⟩,⟨Z1392,(R (R (R Z5798 u48 48) u107 107) u112 112),Z1392,Z1392⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),Z7273,(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,(R Z4002 u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5342 u96 96),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1746 98),Z6761,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R u51 Z2830 51),(R Z7518 u82 82),(R u51 Z2830 51),(R u51 Z2830 51)⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,Z5528,Z1053,Z1053⟩,⟨(R u7 Z1986 7),Z6934,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u128 Z3247 128),(R Z7762 u28 28),(R u128 Z3247 128),(R u128 Z3247 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1235,(R (R Z5689 u48 48) u112 112),Z1235,Z1235⟩,⟨Z2198,Z7076,Z2198,Z2198⟩,Z3524⟩,⟨⟨(R Z487 u76 76),(R (R Z5201 u48 48) u112 112),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1487,Z5827,Z1487,Z1487⟩,⟨Z2560,Z7342,Z2560,Z2560⟩,Z4056⟩,⟨⟨(R u7 Z720 7),Z5380,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 Z1764 98),(R Z6799 u82 82),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R Z2876 u115 115),(R Z7591 u28 28),(R Z2876 u115 115),(R Z2876 u115 115)⟩,Z4420⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4748 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5570 u48 48) u112 112),Z1088,Z1088⟩,⟨(R u71 Z2022 71),Z6978,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3328,Z7787,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z340 7),Z4935,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5723 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2264 u48 48),Z7153,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3666⟩,⟨⟨Z548,(R Z5245 u96 96),Z548,Z548⟩,⟨Z1566,Z5858,Z1566,Z1566⟩,⟨(R u51 Z2667 51),Z7420,(R u51 Z2667 51),(R u51 Z2667 51)⟩,Z4116⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z5419,(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1835,(R Z6844 u28 28),Z1835,Z1835⟩,⟨(R u57 Z2939 57),(R Z7628 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4482⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5611 u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u112 112),Z7006,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3386,(R Z7849 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z387,(R Z4979 u96 96),Z387,Z387⟩,⟨Z1368,(R (R Z5770 u48 48) u112 112),Z1368,Z1368⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7217 u28 28),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3795⟩,⟨⟨Z632,(R (R Z5294 u48 48) u112 112),Z632,Z632⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6724,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7459 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4266⟩,⟨⟨Z882,Z5462,Z882,Z882⟩,⟨Z1876,(R Z6881 u116 116),Z1876,Z1876⟩,⟨(R u57 (R u51 Z3020 51) 57),(R Z7671 u116 116),(R u57 (R u51 Z3020 51) 57),(R u57 (R u51 Z3020 51) 57)⟩,(R (R Z4563 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4596 u48 48) u107 107) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u51 Z935 51),Z5472,(R u51 Z935 51),(R u51 Z935 51)⟩,⟨Z1898,Z6888,Z1898,Z1898⟩,⟨(R u57 Z3031 57),(R Z7690 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4813 u76 76) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5623 u96 96) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,(R Z7020 u116 116),Z2083,Z2083⟩,Z3415⟩,⟨⟨(R u65 Z415 65),Z4992,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1378,Z5777,Z1378,Z1378⟩,⟨(R (R Z2344 u110 110) u125 125),Z7247,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3866⟩,⟨⟨(R Z649 u79 79),Z5301,(R Z649 u79 79),(R Z649 u79 79)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z6741,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2761,Z7482,Z2761,Z2761⟩,(R (R Z4286 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4662 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5506,Z1023,Z1023⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),Z6911,(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7749 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z295,(R (R (R Z4852 u48 48) u76 76) u112 112),Z295,Z295⟩,⟨(R Z1203 u20 20),(R (R Z5656 u48 48) u112 112),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z7056,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,Z3471⟩,⟨⟨Z459,(R (R Z5036 u48 48) u112 112),Z459,Z459⟩,⟨(R u84 Z1435 84),(R Z5805 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 (R u51 Z2509 51) 57),Z7287,(R u57 (R u51 Z2509 51) 57),(R u57 (R u51 Z2509 51) 57)⟩,(R Z4020 u76 76)⟩,⟨⟨(R Z700 u110 110),Z5353,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1753 98),Z6772,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u51 Z2843 51),(R (R Z7550 u82 82) u116 116),(R u51 Z2843 51),(R u51 Z2843 51)⟩,(R Z4372 u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1064,(R (R Z5544 u48 48) u112 112),Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z6942,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3263 u125 125),(R Z7767 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4887 u48 48) u76 76) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1265 121),Z5696,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,(R Z7097 u28 28),Z2242,Z2242⟩,Z3550⟩,⟨⟨(R Z492 u76 76),Z5219,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5839 u48 48) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z7358 u28 28),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,Z4076⟩,⟨⟨Z761,(R Z5389 u107 107),Z761,Z761⟩,⟨(R Z1814 u115 115),Z6818,(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨Z2888,(R Z7596 u28 28),Z2888,Z2888⟩,(R Z4440 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z4782 u76 76),Z141,Z141⟩,⟨Z1105,Z5582,Z1105,Z1105⟩,⟨(R Z2052 u48 48),Z6985,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3357,(R Z7796 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z361 71),Z4950,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5735 u48 48) u112 112),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7173,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3692⟩,⟨⟨Z557,Z5257,Z557,Z557⟩,⟨Z1592,Z5869,Z1592,Z1592⟩,⟨(R u51 Z2674 51),Z7439,(R u51 Z2674 51),(R u51 Z2674 51)⟩,Z4224⟩,⟨⟨(R u1 Z825 1),(R Z5431 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u98 Z1845 98),Z6852,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2947 57),Z7636,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4622 u48 48) u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z948 84),(R Z5480 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1903,Z6892,Z1903,Z1903⟩,⟨(R u121 Z3045 121),Z7698,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z268,(R (R Z4828 u76 76) u96 96),Z268,Z268⟩,⟨(R u71 Z1165 71),(R (R (R Z5632 u48 48) u96 96) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2095 57),Z7026,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3425⟩,⟨⟨(R u65 Z424 65),Z5001,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1385,Z5785,Z1385,Z1385⟩,⟨Z2413,(R Z7253 u28 28),Z2413,Z2413⟩,(R Z3984 u76 76)⟩,⟨⟨Z653,(R (R Z5320 u48 48) u112 112),Z653,Z653⟩,⟨(R u65 Z1703 65),Z6749,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z7491 u28 28) u82 82),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4300⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4666 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,(R (R Z5512 u96 96) u107 107),Z1041,Z1041⟩,⟨Z1954,(R Z6922 u28 28),Z1954,Z1954⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7753 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4866 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1212,(R Z5674 u107 107),Z1212,Z1212⟩,⟨Z2166,Z7062,Z2166,Z2166⟩,Z3495⟩,⟨⟨Z472,(R (R Z5041 u48 48) u112 112),Z472,Z472⟩,⟨Z1464,(R (R Z5817 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u57 Z2525 57),(R Z7297 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4028 u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5362,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1757 98),Z6786,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2855,Z7569,Z2855,Z2855⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4724,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1073,(R Z5555 u107 107),Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z6962,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),Z7778,(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4892 u76 76),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u121 Z1274 121),Z5705,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,(R Z7128 u28 28),Z2250,Z2250⟩,Z3613⟩,⟨⟨Z514,(R (R Z5228 u48 48) u112 112),Z514,Z514⟩,⟨Z1555,(R (R Z5847 u48 48) u112 112),Z1555,Z1555⟩,⟨(R u51 Z2620 51),Z7378,(R u51 Z2620 51),(R u51 Z2620 51)⟩,Z4092⟩,⟨⟨(R Z780 u48 48),(R (R Z5400 u48 48) u112 112),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1818,Z6824,Z1818,Z1818⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7604,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z4448 u96 96)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R (R Z4792 u48 48) u76 76) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z5591 u48 48) u96 96) u112 112),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2057,(R Z6997 u28 28),Z2057,Z2057⟩,⟨Z3375,(R Z7825 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z365 71),Z4956,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z5750,Z1341,Z1341⟩,⟨Z2295,(R Z7192 u28 28),Z2295,Z2295⟩,Z3729⟩,⟨⟨Z599,Z5273,Z599,Z599⟩,⟨(R (R Z1603 u79 79) u96 96),Z6714,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2683,(R Z7446 u28 28),Z2683,Z2683⟩,(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R u65 Z853 65),(R Z5437 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1853,Z6865,Z1853,Z1853⟩,⟨(R u121 Z2957 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4526 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4636,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1004 84),(R (R Z5491 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1914,Z6897,Z1914,Z1914⟩,⟨Z3071,Z7727,Z3071,Z3071⟩⟩,⟨⟨Z287,(R (R Z4836 u76 76) u96 96),Z287,Z287⟩,⟨(R u71 Z1172 71),(R (R (R Z5637 u48 48) u96 96) u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),Z7037,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3441⟩,⟨⟨(R u65 Z431 65),Z5017,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R (R (R Z5789 u48 48) u107 107) u112 112),Z1389,Z1389⟩,⟨Z2427,Z7261,Z2427,Z2427⟩,(R Z3996 u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5336,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1741 98),Z6757,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2827,(R Z7505 u82 82),Z2827,Z2827⟩,(R Z4320 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4670 u48 48) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1049,(R Z5523 u107 107),Z1049,Z1049⟩,⟨Z1977,Z6928,Z1977,Z1977⟩,⟨(R u128 Z3244 128),(R Z7759 u28 28),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4873 u76 76) u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1224,(R Z5679 u107 107),Z1224,Z1224⟩,⟨Z2194,(R Z7072 u28 28),Z2194,Z2194⟩,Z3517⟩,⟨⟨Z484,Z5054,Z484,Z484⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5822 u48 48) u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2550 121),Z7303,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4045 u76 76)⟩,⟨⟨(R u7 Z714 7),Z5376,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1761 98),(R Z6793 u82 82),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R Z2873 u115 115),Z7587,(R Z2873 u115 115),(R Z2873 u115 115)⟩,Z4408⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4738 u76 76) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R (R Z5566 u48 48) u112 112),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z6973,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,Z7783,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z337 7),(R Z4900 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),Z5713,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2257,(R Z7134 u28 28),Z2257,Z2257⟩,Z3651⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z5237 u96 96),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1560,(R (R Z5851 u48 48) u112 112),Z1560,Z1560⟩,⟨(R u51 Z2632 51),(R Z7404 u82 82),(R u51 Z2632 51),(R u51 Z2632 51)⟩,Z4100⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z5414,(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1826,(R Z6841 u28 28),Z1826,Z1826⟩,⟨Z2914,(R Z7616 u116 116),Z2914,Z2914⟩,(R Z4468 u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4799 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1135 7),(R (R (R Z5601 u48 48) u96 96) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2069,Z7002,Z2069,Z2069⟩,⟨Z3382,Z7831,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4972 u48 48) u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5761 u48 48) u112 112),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7198,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3753⟩,⟨⟨Z623,(R (R Z5285 u48 48) u112 112),Z623,Z623⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6718,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2738,(R (R Z7451 u28 28) u116 116),Z2738,Z2738⟩,Z4252⟩,⟨⟨Z869,Z5450,Z869,Z869⟩,⟨(R Z1869 u116 116),(R Z6876 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7659,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4652 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z5496,(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1922,Z6901,Z1922,Z1922⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7738 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z291,(R Z4843 u76 76),Z291,Z291⟩,⟨Z1184,(R Z5642 u96 96),Z1184,Z1184⟩,⟨Z2136,Z7049,Z2136,Z2136⟩,Z3447⟩,⟨⟨Z450,(R (R (R Z5022 u48 48) u107 107) u112 112),Z450,Z450⟩,⟨Z1393,(R (R (R Z5799 u48 48) u107 107) u112 112),Z1393,Z1393⟩,⟨(R (R Z2451 u79 79) u112 112),Z7275,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,(R Z4004 u76 76)⟩,⟨⟨Z679,(R (R (R Z5345 u48 48) u96 96) u112 112),Z679,Z679⟩,⟨(R u98 Z1749 98),(R Z6762 u116 116),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u51 Z2832 51),(R (R Z7527 u28 28) u82 82),(R u51 Z2832 51),(R u51 Z2832 51)⟩,(R (R Z4342 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4683,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,Z5530,Z1054,Z1054⟩,⟨(R u7 Z1987 7),(R Z6936 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3254,(R Z7763 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z319 71),(R Z4881 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1239 57),(R (R Z5690 u48 48) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2202,Z7078,Z2202,Z2202⟩,Z3545⟩,⟨⟨(R Z488 u76 76),Z5204,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1490,Z5832,Z1490,Z1490⟩,⟨Z2564,Z7352,Z2564,Z2564⟩,Z4060⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1765,Z6806,Z1765,Z1765⟩,⟨(R Z2877 u115 115),(R Z7592 u28 28),(R Z2877 u115 115),(R Z2877 u115 115)⟩,(R Z4422 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4749 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5571 u48 48) u112 112),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z6979,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3351,Z7788,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z341 7),Z4936,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5725 u48 48) u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2267 u48 48),(R Z7156 u116 116),(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3670⟩,⟨⟨Z550,(R Z5246 u96 96),Z550,Z550⟩,⟨Z1574,Z5859,Z1574,Z1574⟩,⟨(R u51 Z2668 51),(R Z7424 u28 28),(R u51 Z2668 51),(R u51 Z2668 51)⟩,Z4196⟩,⟨⟨Z811,(R Z5422 u107 107),Z811,Z811⟩,⟨Z1836,(R Z6845 u28 28),Z1836,Z1836⟩,⟨(R u57 Z2940 57),(R Z7630 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4484⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4807 u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5615 u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u112 112),(R Z7007 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3388,(R Z7852 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u1 Z389 1),(R Z4981 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R Z5771 u48 48) u112 112),Z1372,Z1372⟩,⟨Z2332,Z7218,Z2332,Z2332⟩,Z3818⟩,⟨⟨Z635,(R (R Z5295 u48 48) u112 112),Z635,Z635⟩,⟨(R u1 Z1672 1),Z6725,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7469,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4268⟩,⟨⟨Z883,(R Z5464 u107 107),Z883,Z883⟩,⟨Z1877,Z6884,Z1877,Z1877⟩,⟨(R u57 Z3021 57),Z7672,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4564 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4600 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),(R (R (R Z5474 u48 48) u107 107) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,Z6889,Z1899,Z1899⟩,⟨(R u57 (R u51 Z3032 51) 57),(R Z7692 u28 28),(R u57 (R u51 Z3032 51) 57),(R u57 (R u51 Z3032 51) 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4819 u48 48) u76 76) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5624 u96 96) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z7021,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3420⟩,⟨⟨(R u65 Z418 65),(R (R Z4995 u48 48) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1379,Z5778,Z1379,Z1379⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7248 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3868⟩,⟨⟨Z650,Z5308,Z650,Z650⟩,⟨(R u65 Z1698 65),Z6744,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2764,Z7483,Z2764,Z2764⟩,(R (R Z4288 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4663 u48 48) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1027,Z5508,Z1027,Z1027⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6916,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨Z3211,(R Z7750 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z296,(R (R (R Z4861 u48 48) u76 76) u112 112),Z296,Z296⟩,⟨(R Z1205 u20 20),(R (R Z5665 u48 48) u112 112),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R Z7058 u28 28),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,Z3472⟩,⟨⟨Z460,(R (R Z5038 u48 48) u112 112),Z460,Z460⟩,⟨(R (R Z1443 u76 76) u96 96),(R Z5812 u107 107),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u57 Z2512 57),(R Z7288 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5356 u48 48) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1754 98),Z6780,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2849,(R Z7561 u82 82),Z2849,Z2849⟩,Z4374⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,Z5549,Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R Z6950 u82 82),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u128 (R u126 Z3291 126) 128),(R (R Z7768 u28 28) u116 116),(R u128 (R u126 Z3291 126) 128),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4888 u48 48) u76 76) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1268 121),Z5702,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2244,(R Z7105 u116 116),Z2244,Z2244⟩,Z3609⟩,⟨⟨Z499,Z5220,Z499,Z499⟩,⟨(R Z1499 u125 125),(R (R Z5840 u48 48) u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R Z7360 u28 28) u116 116),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,Z4080⟩,⟨⟨Z770,(R (R Z5390 u48 48) u112 112),Z770,Z770⟩,⟨(R (R Z1815 u107 107) u115 115),Z6820,(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨Z2897,Z7598,Z2897,Z2897⟩,(R (R (R Z4442 u48 48) u96 96) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4783 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z5584,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2053,Z6988,Z2053,Z2053⟩,⟨Z3359,(R Z7821 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z362 71),Z4951,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1338 u82 82) u122 122),(R (R Z5736 u48 48) u112 112),(R (R Z1338 u82 82) u122 122),(R (R Z1338 u82 82) u122 122)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7179,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3696⟩,⟨⟨Z559,(R (R Z5261 u48 48) u112 112),Z559,Z559⟩,⟨Z1594,Z5871,Z1594,Z1594⟩,⟨Z2677,(R Z7442 u116 116),Z2677,Z2677⟩,(R (R Z4225 u48 48) u112 112)⟩,⟨⟨(R u1 Z827 1),(R Z5433 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u98 Z1846 98),Z6853,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7639,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4623 u48 48) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u115 115),(R (R Z5481 u48 48) u112 112),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1905,Z6894,Z1905,Z1905⟩,⟨(R u121 Z3048 121),Z7713,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z269,(R (R (R Z4829 u76 76) u96 96) u107 107),Z269,Z269⟩,⟨(R u71 Z1167 71),(R (R (R Z5634 u48 48) u96 96) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2099 57),Z7031,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3427⟩,⟨⟨(R u65 Z427 65),Z5010,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1386,Z5786,Z1386,Z1386⟩,⟨Z2415,(R Z7254 u28 28),Z2415,Z2415⟩,(R Z3988 u76 76)⟩,⟨⟨Z654,Z5328,Z654,Z654⟩,⟨(R u65 Z1704 65),Z6752,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7492 u82 82),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4667 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1044,Z1044⟩,⟨(R u98 Z1957 98),Z6923,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7754 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4867 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1215 84),(R Z5676 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u98 Z2171 98),Z7064,(R u98 Z2171 98),(R u98 Z2171 98)⟩,Z3498⟩,⟨⟨Z473,Z5045,Z473,Z473⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5819 u48 48) u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2538 121),Z7298,(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R Z4036 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z5366 u48 48) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1758 98),Z6789,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2865,Z7572,Z2865,Z2865⟩,Z4392⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4728,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1074,(R Z5557 u107 107),Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z6964,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3317,Z7779,Z3317,Z3317⟩⟩,⟨⟨Z334,(R Z4893 u76 76),Z334,Z334⟩,⟨(R u121 Z1276 121),Z5706,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2251,(R Z7130 u28 28),Z2251,Z2251⟩,Z3642⟩,⟨⟨Z515,Z5233,Z515,Z515⟩,⟨Z1556,(R (R Z5848 u48 48) u112 112),Z1556,Z1556⟩,⟨(R u51 Z2621 51),(R Z7381 u116 116),(R u51 Z2621 51),(R u51 Z2621 51)⟩,(R (R Z4094 u48 48) u112 112)⟩,⟨⟨(R Z782 u48 48),(R (R Z5401 u48 48) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1823,Z6826,Z1823,Z1823⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7613,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R Z4456 u96 96)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4793 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),(R Z5594 u96 96),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2059,(R Z6998 u28 28),Z2059,Z2059⟩,⟨Z3376,Z7827,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z366 71),Z4964,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1352,Z5752,Z1352,Z1352⟩,⟨Z2310,Z7193,Z2310,Z2310⟩,Z3732⟩,⟨⟨Z609,Z5275,Z609,Z609⟩,⟨(R (R Z1604 u79 79) u96 96),Z6715,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2692 u20 20),(R Z7448 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4240⟩,⟨⟨(R u65 Z854 65),(R Z5441 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1855 98),Z6866,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u121 Z2961 121),(R Z7651 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4527 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4640,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1013 84),(R (R Z5492 u48 48) u112 112),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1919,Z6898,Z1919,Z1919⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7734 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z288,(R (R Z4837 u76 76) u96 96),Z288,Z288⟩,⟨(R u71 Z1174 71),(R Z5639 u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z7041,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3443⟩,⟨⟨Z436,Z5018,Z436,Z436⟩,⟨Z1390,(R Z5794 u107 107),Z1390,Z1390⟩,⟨Z2441,Z7262,Z2441,Z2441⟩,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5338,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u98 Z1743 98),Z6759,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2828,(R Z7508 u82 82),Z2828,Z2828⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4671 u48 48) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1050,Z5524,Z1050,Z1050⟩,⟨(R u7 Z1981 7),Z6929,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u128 Z3245 128),(R Z7760 u28 28),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4874 u76 76) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1227 84),(R (R Z5680 u48 48) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2195,Z7073,Z2195,Z2195⟩,Z3519⟩,⟨⟨Z485,Z5056,Z485,Z485⟩,⟨Z1484,Z5825,Z1484,Z1484⟩,⟨(R u121 Z2551 121),(R Z7322 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u7 Z716 7),Z5378,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1762 98),(R Z6794 u82 82),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R Z2874 u115 115),(R Z7588 u28 28),(R Z2874 u115 115),(R Z2874 u115 115)⟩,Z4412⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4739 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5568 u48 48) u112 112),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z6975,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3325,(R Z7785 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z338 7),(R Z4901 u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1288,Z5715,Z1288,Z1288⟩,⟨Z2258,(R (R Z7135 u28 28) u116 116),Z2258,Z2258⟩,Z3663⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z5240 u48 48) u96 96) u112 112),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨Z1562,(R (R Z5852 u48 48) u112 112),Z1562,Z1562⟩,⟨(R (R u51 Z2634 51) u179 179),(R Z7413 u28 28),(R (R u51 Z2634 51) u179 179),(R (R u51 Z2634 51) u179 179)⟩,Z4108⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),Z5415,(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1827,(R Z6842 u28 28),Z1827,Z1827⟩,⟨(R u128 Z2924 128),Z7624,(R u128 Z2924 128),(R u128 Z2924 128)⟩,Z4474⟩⟩,⟨⟨⟨Z194,(R (R Z4800 u76 76) u96 96),Z194,Z194⟩,⟨(R u7 Z1137 7),(R Z5606 u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,Z7003,Z2072,Z2072⟩,⟨Z3384,(R Z7844 u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u71 Z370 71),Z4977,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5762,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7199,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3756⟩,⟨⟨Z625,Z5290,Z625,Z625⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6719,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7454,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4260⟩,⟨⟨Z873,Z5453,Z873,Z873⟩,⟨Z1871,Z6878,Z1871,Z1871⟩,⟨Z3018,Z7667,Z3018,Z3018⟩,(R (R Z4561 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4658 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z5497,(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1923,Z6905,Z1923,Z1923⟩,⟨(R u128 Z3103 128),(R (R Z7739 u28 28) u116 116),(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨Z292,(R Z4845 u76 76),Z292,Z292⟩,⟨Z1191,(R Z5648 u96 96),Z1191,Z1191⟩,⟨Z2140,Z7050,Z2140,Z2140⟩,Z3449⟩,⟨⟨Z452,(R Z5025 u107 107),Z452,Z452⟩,⟨(R u84 Z1422 84),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),(R Z7276 u116 116),(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,(R Z4008 u76 76)⟩,⟨⟨Z680,(R Z5348 u96 96),Z680,Z680⟩,⟨(R u98 Z1750 98),Z6764,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u51 Z2836 51),(R (R (R Z7529 u28 28) u82 82) u116 116),(R u51 Z2836 51),(R u51 Z2836 51)⟩,(R (R Z4343 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1056,Z5531,Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z6937,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3255,(R (R Z7764 u28 28) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R (R Z5691 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2206,Z7079,Z2206,Z2206⟩,Z3546⟩,⟨⟨(R Z489 u76 76),Z5208,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z5833,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z7355 u28 28),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,Z4064⟩,⟨⟨(R u7 Z723 7),(R Z5384 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u51 Z1773 51),(R Z6808 u28 28),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2878,(R Z7593 u28 28),Z2878,Z2878⟩,(R Z4423 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4750 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5574,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2024,Z6981,Z2024,Z2024⟩,⟨Z3352,Z7791,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z342 7),Z4937,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5730,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2282,(R Z7165 u116 116),Z2282,Z2282⟩,Z3689⟩,⟨⟨Z551,(R Z5249 u107 107),Z551,Z551⟩,⟨Z1578,Z5860,Z1578,Z1578⟩,⟨(R u51 Z2669 51),Z7425,(R u51 Z2669 51),(R u51 Z2669 51)⟩,Z4200⟩,⟨⟨(R u1 Z814 1),(R (R Z5424 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R (R Z6846 u28 28) u116 116),Z1837,Z1837⟩,⟨(R u57 Z2941 57),Z7631,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4486 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4810 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5616 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u112 112),Z7016,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3390⟩,⟨⟨(R u1 Z392 1),(R Z4988 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R Z5772 u48 48) u112 112),Z1373,Z1373⟩,⟨Z2336,Z7220,Z2336,Z2336⟩,Z3823⟩,⟨⟨Z644,(R (R Z5296 u48 48) u112 112),Z644,Z644⟩,⟨(R u98 (R u65 Z1689 65) 98),Z6732,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2745 u61 61) u181 181),Z7471,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩,Z4272⟩,⟨⟨(R Z885 u20 20),(R (R Z5466 u48 48) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,Z6885,Z1879,Z1879⟩,⟨(R u57 Z3022 57),Z7677,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4584⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28290 ok28290)
