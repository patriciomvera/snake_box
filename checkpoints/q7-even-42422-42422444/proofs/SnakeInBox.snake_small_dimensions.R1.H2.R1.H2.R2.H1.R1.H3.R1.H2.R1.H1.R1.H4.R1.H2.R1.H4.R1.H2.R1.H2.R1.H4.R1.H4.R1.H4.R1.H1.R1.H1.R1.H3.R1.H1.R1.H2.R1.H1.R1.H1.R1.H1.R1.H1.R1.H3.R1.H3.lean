import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426187) (lf 57349) (lf 57349)) (node (lf 10773132750418740527108) (lf 102266661453876) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 9150666050922397696102) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175112393) (lf 891795194960723990) (lf 16175112393) (lf 16175112393))) (node (node (lf 13490069641) (lf 1106026) (lf 13490069641) (lf 13490069641)) (node (lf 24741897609229) (lf 8855446061760190873654) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175328513094859710474) (lf 1103492970520854566) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 1108019663920054450) (lf 855785095410728998) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1812127763) (lf 8855446045267516456984) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 136352327729216) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530437) (lf 738665111048454152) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326223) (lf 122058139484240) (lf 3326223) (lf 3326223))) (node (node (lf 1269787) (lf 126454307012636) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 1035944469373567060) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393488019486) (lf 7969759128750899150860) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3252619))) (node (node (node (lf 1138823) (lf 1080976069815566412) (lf 1138823) (lf 1138823)) (node (lf 15369281669) (lf 8412670159695316156468) (lf 15369281669) (lf 15369281669)) (node (lf 7822338331541218279556) (lf 1103486371437723656) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175177933) (lf 972867685371379744) (lf 16175177933) (lf 16175177933))) (node (node (lf 81000834017446539126980612) (lf 9150359763266782461976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 7379562422871689527354) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 134703731900490) (lf 112713566560397) (lf 112713566560397)) (node (lf 2039929) (lf 828759099868315690) (lf 2039929) (lf 2039929))) (node (node (lf 10537345157) (lf 7822194192156302082076) (lf 10537345157) (lf 10537345157)) (node (lf 434226) (lf 1026930672914841672) (lf 434226) (lf 434226)) (node (lf 66526426882133) (lf 792708306576998408) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178789) (lf 8781623061066245931070) (lf 3178789) (lf 3178789))) (node (node (lf 2147721242) (lf 100067101294636) (lf 2147721242) (lf 2147721242)) (node (lf 106115691405487) (lf 9150621005030519259220) (lf 106115691405487) (lf 106115691405487)) (node (lf 17181712606) (lf 7969885229540465754124) (lf 17181712606) (lf 17181712606)) (lf 1116976279532273688))) (node (node (node (lf 4630618117) (lf 123154362794070) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 9150666023434607001652) (lf 15503646887) (lf 15503646887)) (node (lf 127007083520195) (lf 1103473178237517846) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080995317645164718) (lf 1071964470836232224) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81605370723245044590002182) (lf 9150449835259330035736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 123157785346106) (lf 16040452267) (lf 16040452267)) (node (lf 6375989319) (lf 6272523563778688778248) (lf 6375989319) (lf 6375989319)) (node (lf 17181868268) (lf 1071957878195994672) (lf 17181868268) (lf 17181868268))) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 13422641224) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769369) (lf 7305793433487435923464) (lf 66526963769369) (lf 66526963769369)) (lf 3309873)) (node (node (lf 6375858207) (lf 9150503889449974857772) (lf 6375858207) (lf 6375858207)) (node (lf 35738289045536) (lf 15301640278) (lf 35738289045536) (lf 35738289045536)) (node (lf 6778798116) (lf 6272631657866327261206) (lf 6778798116) (lf 6778798116)) (lf 1116987274648551468))) (node (node (node (lf 581639) (lf 15033171979) (lf 581639) (lf 581639)) (node (lf 828759099600830600) (lf 8855355989767643299894) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933703852041) (lf 134705073340448) (lf 48933703852041) (lf 48933703852041)) (node (lf 974931) (lf 7231979450987862016036) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 9150503878454858579992) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 954868679890862144) (lf 16174686383) (lf 16174686383)) (node (lf 101553310987325458780586000) (lf 8191029983444245594120) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3211529) (lf 999903583229689918) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 116558702215196) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136901614297241) (lf 123158993305676) (lf 136901614297241) (lf 136901614297241)) (node (lf 1117015867454554264) (lf 6493929530858903093260) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3244363)) (node (node (lf 87046201075363972919787536) (lf 9150593961442522431532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161584323) (lf 9150666047623862812768) (lf 14161584323) (lf 14161584323)) (node (lf 16577847527) (lf 882806692101259286) (lf 16577847527) (lf 16577847527)) (lf 100064886964278)))) (node (node (node (node (lf 548869) (lf 109956934729739) (lf 548869) (lf 548869)) (node (lf 10773348927599370608644) (lf 105565196386356) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125907840311491) (lf 16107044970) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876169) (lf 972859988790345750) (lf 1876169) (lf 1876169))) (node (node (lf 221195) (lf 16643981319) (lf 221195) (lf 221195)) (node (lf 26391299260428) (lf 1026920777712959542) (lf 26391299260428) (lf 26391299260428)) (node (lf 13893198019) (lf 1103512761730449446) (lf 13893198019) (lf 13893198019)) (node (lf 2007221) (lf 101166210482214) (lf 2007221) (lf 2007221))) (node (node (lf 1269907) (lf 8855464059666025971736) (lf 1269907) (lf 1269907)) (node (lf 12282405043) (lf 918844282260521032) (lf 12282405043) (lf 12282405043)) (node (lf 1098997070630109380) (lf 7231871349203642138632) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3293463) (lf 1071978769453793374) (lf 3293463) (lf 3293463))) (node (node (lf 10404224882845061103626) (lf 9150666010240467468316) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 104466155454634) (lf 14227783764) (lf 104466155454634) (lf 104466155454634)) (node (lf 1843297) (lf 891813890684928012) (lf 1843297) (lf 1843297)) (lf 105562176487435))) (node (node (node (lf 1204363) (lf 116557292945492) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 1026919677798563892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412670172896167501956) (lf 134699301863432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906480301) (lf 972874282441244704) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552868493) (lf 9150395792063801491480) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485359) (lf 9150485882748046737466) (lf 7449485359) (lf 7449485359)) (node (lf 112713499443340) (lf 134706147819630) (lf 112713499443340) (lf 112713499443340)) (node (lf 991320) (lf 972878685991010346) (lf 991320) (lf 991320))) (node (node (lf 14295441541) (lf 9150359765465805717532) (lf 14295441541) (lf 14295441541)) (node (lf 12148170917) (lf 13422477384) (lf 12148170917) (lf 12148170917)) (node (lf 53332287348761) (lf 891813890416492552) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162407) (lf 7969903274725300846660) (lf 3162407) (lf 3162407))) (node (node (lf 10537361549) (lf 9150449846254446313516) (lf 10537361549) (lf 10537361549)) (node (lf 105015911309487) (lf 14227947604) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 6125012669280108625942) (lf 7181475939) (lf 7181475939)) (lf 900805696441352220))) (node (node (node (lf 11074084997) (lf 7114244107) (lf 11074084997) (lf 11074084997)) (node (lf 1368229) (lf 9150422830154240180278) (lf 1368229) (lf 1368229)) (node (lf 1035941177416278150) (lf 1103503964563554326) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1974385) (lf 118753162035232) (lf 1974385) (lf 1974385))) (node (node (lf 1433745) (lf 900803494129762328) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 7231754255613330292744) (lf 14966972619) (lf 14966972619)) (node (lf 17248952545) (lf 7305793455477668479024) (lf 17248952545) (lf 17248952545))) (node (node (lf 47832447000599) (lf 9150449837458353291292) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076626847213796245654) (lf 8265096220299510841420) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622493385) (lf 8191237149027105013768) (lf 123709622493385) (lf 123709622493385)) (lf 3309887)) (node (node (lf 12819095703) (lf 8412670155297269645356) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 868438) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906676933) (lf 738672807629848598) (lf 15906676933) (lf 15906676933)) (lf 900818890580885556))) (node (node (node (lf 1630343) (lf 1080989262411497483) (lf 1630343) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 8265096208204882935862) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 110514274869385) (lf 134702523777060) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 8781505953182282924068) (lf 679987) (lf 679987))) (node (node (lf 5435957261) (lf 8486457120597125791768) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 1116998268757917760) (lf 16174686381) (lf 16174686381)) (node (lf 1728595) (lf 101164196823048) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 107764488208452) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346057) (lf 1116978477548617756) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 9150611993433217990732) (lf 12416622745) (lf 12416622745)) (node (lf 14967005387) (lf 675616915288408076) (lf 14967005387) (lf 14967005387)) (lf 3244369)) (node (node (lf 3422855203) (lf 125355869110316) (lf 3422855203) (lf 3422855203)) (node (lf 15235342531) (lf 8855473108646722584676) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 999900282413105174) (lf 131407143526599) (lf 131407143526599)) (lf 12214951990)))) (node (node (node (node (lf 548883) (lf 109958276907019) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 9150485879449511854132) (lf 99517413499043) (lf 99517413499043)) (node (lf 112713432342661) (lf 1103464381204840456) (lf 112713432342661) (lf 112713432342661)) (node (lf 2040009) (lf 999883785980084250) (lf 2040009) (lf 2040009))) (node (node (lf 1269899) (lf 7822122132363240767512) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 8855473083357955145782) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921869) (lf 1103489672657010736) (lf 44535388921869) (lf 44535388921869)) (node (lf 8121147447) (lf 7231979452087373643814) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 126454038577176) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 954873077937373256) (lf 12550856883) (lf 12550856883)) (node (lf 48934106488855) (lf 6494019600652427411464) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 7969876249829001691198) (lf 3244315) (lf 3244315))) (node (node (lf 10537361555) (lf 8412526040109193527340) (lf 10537361555) (lf 10537361555)) (node (lf 855786745484361882) (lf 9150593983432754987092) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287299617) (lf 999900281742016524) (lf 53332287299617) (lf 53332287299617)) (lf 900803497418096664))) (node (node (node (lf 1597587) (lf 1026937272333533268) (lf 1597587) (lf 1597587)) (node (lf 10846928735012479320070) (lf 1008905279691817012) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 134699569905676) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856929871) (lf 12348686368) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552966797) (lf 9150404799263056248856) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 954865381355978810) (lf 4228243495) (lf 4228243495)) (node (lf 1695823) (lf 1103500669115629636) (lf 1695823) (lf 1695823)) (node (lf 17249018073) (lf 7969849217236121141290) (lf 17249018073) (lf 17249018073))) (node (node (lf 14295670941) (lf 9150395794262824747036) (lf 14295670941) (lf 14295670941)) (node (lf 34638307581975) (lf 8486529204579442917448) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 999900281473581064) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309863) (lf 8781560015069509140550) (lf 3309863) (lf 3309863))) (node (node (lf 2214846487) (lf 900814489246040108) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299327646) (lf 1026943867054456918) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15504023779) (lf 792716001010778134) (lf 15504023779) (lf 15504023779)) (lf 85770967531548))) (node (node (node (lf 13221601413) (lf 704523) (lf 13221601413) (lf 13221601413)) (node (lf 1368201) (lf 7822320307239519846454) (lf 1368201) (lf 1368201)) (node (lf 48933166964805) (lf 134701180551200) (lf 48933166964805) (lf 48933166964805)) (node (lf 7583957040) (lf 7969759141945038684196) (lf 7583957040) (lf 7583957040))) (node (node (lf 1695883) (lf 900803495471939608) (lf 1695883) (lf 1695883)) (node (lf 62126769446929) (lf 136351925076026) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 675614713043927048) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 7969885249331675054128) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279848181766) (lf 9150485866255372320796) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12416639157) (lf 9150539935839179931724) (lf 12416639157) (lf 12416639157)) (node (lf 119311307448473) (lf 8191246156226359771144) (lf 119311307448473) (lf 119311307448473)) (lf 3162439)) (node (node (lf 53330676293663) (lf 116559775957036) (lf 53330676293663) (lf 53330676293663)) (node (lf 140750441922736) (lf 1026943867457142880) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 7969741119849947774998) (lf 1892455) (lf 1892455)) (lf 1116991672695062580))) (node (node (node (lf 9739988966106397196292) (lf 15301640203) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6862972516324592599178) (lf 9150539923744552026166) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14564270277) (lf 134701180911652) (lf 14564270277) (lf 14564270277)) (node (lf 2007251) (lf 8191237164420267802660) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 116558433779736) (lf 3288604689) (lf 3288604689)) (node (lf 16174817457) (lf 8486529200181396406336) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 74772159660040) (lf 14295916691) (lf 14295916691)) (node (lf 3260685) (lf 909835988728627270) (lf 3260685) (lf 3260685))) (node (node (lf 12416393367) (lf 1008892085552283676) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184537) (lf 126457528238156) (lf 136902151184537) (lf 136902151184537)) (node (lf 14899888330) (lf 101164465258508) (lf 14899888330) (lf 14899888330)) (lf 3277145)) (node (node (lf 15235063971) (lf 1116987273641803820) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1117018059967381604) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 7453340372176197894166) (lf 1892581) (lf 1892581)) (lf 900825487650652224)))) (node (node (node (node (lf 1138821) (lf 13422878792) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 918833287144243252) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 1103473177297993736) (lf 117111747289221) (lf 117111747289221)) (node (lf 60480320978986) (lf 972878684917268506) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 42333143932933) (lf 7379472332187444281368) (lf 42333143932933) (lf 42333143932933)) (node (lf 1062946280693907620) (lf 12214681654) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 43985633099788) (lf 1103512762401538096) (lf 43985633099788) (lf 43985633099788)) (node (lf 16712130791) (lf 7969876236634862157862) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295441555) (lf 131951596797976) (lf 14295441555) (lf 14295441555)) (node (lf 12550824083) (lf 8855392028460266979400) (lf 12550824083) (lf 12550824083)) (node (lf 4353854988144777773126) (lf 8781415865796572561416) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3211553) (lf 8781541996272953114686) (lf 3211553) (lf 3211553))) (node (node (lf 12550627475) (lf 7084369473998944649260) (lf 12550627475) (lf 12550627475)) (node (lf 96111964126363120197550110) (lf 9150611997831264501844) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490649) (lf 7969849200743446724620) (lf 141302345490649) (lf 141302345490649)) (lf 1008889888475185176))) (node (node (node (lf 872488965) (lf 1080980467862077524) (lf 872488965) (lf 872488965)) (node (lf 12282290339) (lf 9150611980239078457396) (lf 12282290339) (lf 12282290339)) (node (lf 98531217785703672605851654) (lf 134702523580428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503516619794991923246) (lf 882809985133166624) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 7527046286980775231620) (lf 102264782405656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 116560715481146) (lf 12819243183) (lf 12819243183)) (node (lf 7449747535) (lf 134703731048522) (lf 7449747535) (lf 7449747535)) (node (lf 9445854497302812229816) (lf 891813893100847152) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 954862087519273106) (lf 100066027552796) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 105015777091735) (lf 125357748158536) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 7453340364479616499720) (lf 48933972287513) (lf 48933972287513)) (node (lf 3309867) (lf 972888576092667978) (lf 3309867) (lf 3309867))) (node (node (lf 4228112411) (lf 9150485875051465343020) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 15033172054) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 891795194289324054) (lf 15504007331) (lf 15504007331)) (lf 94567060389932))) (node (node (node (lf 1105927) (lf 1080987064931844192) (lf 1105927) (lf 1105927)) (node (lf 1351817) (lf 8486403093894271664182) (lf 1351817) (lf 1351817)) (node (lf 48933166964745) (lf 16443179040) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177905) (lf 891813892295540772) (lf 16175177905) (lf 16175177905))) (node (node (lf 1433759) (lf 7822338305145354944536) (lf 1433759) (lf 1433759)) (node (lf 11216124835161333678096) (lf 7822338327135587500096) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418185) (lf 7231799291609604079624) (lf 62127843418185) (lf 62127843418185)) (node (lf 3318163) (lf 891817192172601406) (lf 3318163) (lf 3318163))) (node (node (lf 6715326495144419672198) (lf 112160655638556) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115288719513) (lf 8412724216084984234060) (lf 106115288719513) (lf 106115288719513)) (node (lf 136904298930329) (lf 8191327221019652587528) (lf 136904298930329) (lf 136904298930329)) (lf 3293511)) (node (node (lf 53330676293657) (lf 1116987273641639980) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 1035951066711900256) (lf 5033730115) (lf 5033730115)) (node (lf 531485236082262086) (lf 8781415873493153955862) (lf 531485236082262086) (lf 531485236082262086)) (lf 12080021515))) (node (node (node (lf 9740205143287027277830) (lf 15435874315) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 837765199679471754) (lf 100062672371766) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 972888033719779464) (lf 134702523793446) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023603) (lf 972867685371740196) (lf 2023603) (lf 2023603))) (node (node (lf 11879456909) (lf 1080947480969527320) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 126456722931776) (lf 1466419) (lf 1466419)) (node (lf 48384216547396) (lf 828752500516749320) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211535) (lf 1071965575314260038) (lf 3211535) (lf 3211535))) (node (node (lf 14563877001) (lf 1026906484061798428) (lf 14563877001) (lf 14563877001)) (node (lf 34638576050203) (lf 9150666036628746534988) (lf 34638576050203) (lf 34638576050203)) (node (lf 122059885199514) (lf 972854491231813644) (lf 122059885199514) (lf 122059885199514)) (lf 3318163)) (node (node (lf 15235113123) (lf 136350985551916) (lf 15235113123) (lf 15235113123)) (node (lf 55530505183301) (lf 136354743648356) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999689) (lf 7453367393773962166294) (lf 16711999689) (lf 16711999689)) (lf 1008911876090232843))))) (node (node (node (node (node (lf 90117) (lf 12886040640) (lf 90117) (lf 90117)) (node (lf 10773348927599370608674) (lf 7379562419573154644020) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 112713432342723) (lf 131956831289446) (lf 112713432342723) (lf 112713432342723)) (node (lf 1974501) (lf 7969885235038023893014) (lf 1974501) (lf 1974501))) (node (node (lf 13490135177) (lf 868363) (lf 13490135177) (lf 13490135177)) (node (lf 26941055082509) (lf 9150593966940080570422) (lf 26941055082509) (lf 26941055082509)) (node (lf 12175328513094792527882) (lf 134701315129382) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2040053) (lf 882806693175001126) (lf 2040053) (lf 2040053))) (node (node (lf 3422740499) (lf 9150593950447406153752) (lf 3422740499) (lf 3422740499)) (node (lf 3959873587) (lf 7822338331533634011208) (lf 3959873587) (lf 3959873587)) (node (lf 14564368595) (lf 7969732104954111623176) (lf 14564368595) (lf 14564368595)) (node (lf 3162391) (lf 130854232637520) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 1080949679992946716) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 116555346788436) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101321423) (lf 7969786150348663422988) (lf 15101321423) (lf 15101321423)) (lf 3187075))) (node (node (node (lf 1204359) (lf 1117004866834595916) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 954862084163272756) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 1103489669972656136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175177901) (lf 101166210138144) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000834017453136398098442) (lf 94568200896536) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719403) (lf 9150449853951027707962) (lf 3288719403) (lf 3288719403)) (node (lf 130305886871693) (lf 16443179088) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121139288) (lf 7969786166841337839658) (lf 8121139288) (lf 8121139288))) (node (node (lf 12147990681) (lf 8412490002516081475612) (lf 12147990681) (lf 12147990681)) (node (lf 3557179428) (lf 109958277021768) (lf 3557179428) (lf 3557179428)) (node (lf 48934106603545) (lf 7969786148149640167432) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195173) (lf 891820483728162884) (lf 3195173) (lf 3195173))) (node (node (lf 17594132414476) (lf 9150422824656682041388) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691405471) (lf 126458065109076) (lf 106115691405471) (lf 106115691405471)) (node (lf 17181712600) (lf 972854491232206860) (lf 17181712600) (lf 17181712600)) (lf 10201653272))) (node (node (node (lf 4630814725) (lf 123154631229526) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 131953475846196) (lf 127005875298467) (lf 127005875298467)) (node (lf 927851487757353094) (lf 1103478675795738646) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131957436039342) (lf 108857020432416) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1187979) (lf 105563317338136) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 9150611983537613340730) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 6493884492663606050824) (lf 7449731143) (lf 7449731143)) (node (lf 17249018097) (lf 7231979457584931782704) (lf 17249018097) (lf 17249018097))) (node (node (lf 30238247673875) (lf 7379562406379015110684) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322647) (lf 9150666034429723279432) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426767385) (lf 7453367386077380771848) (lf 66526426767385) (lf 66526426767385)) (lf 3326257)) (node (node (lf 10671579287) (lf 112161729380396) (lf 10671579287) (lf 10671579287)) (node (lf 4362469408) (lf 1117019159478976598) (lf 4362469408) (lf 4362469408)) (node (lf 55531914428452) (lf 6493992586751244533782) (lf 55531914428452) (lf 55531914428452)) (lf 1116987274916986924))) (node (node (node (lf 1122439) (lf 15033524320) (lf 1122439) (lf 1122439)) (node (lf 1400875) (lf 9150503894947532996662) (lf 1400875) (lf 1400875)) (node (lf 396360752573235268) (lf 134706147213344) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 974899) (lf 7305766427282834440228) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 954846689658306584) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 8412670166292385923136) (lf 132504104607919) (lf 132504104607919)) (node (lf 101553901283135817486237712) (lf 828747002958528520) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227913) (lf 1071961177267748926) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 1008892084881113116) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 8486529206778466173004) (lf 12953526453) (lf 12953526453)) (node (lf 1117012018828214424) (lf 828744804203675660) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 3342667)) (node (node (lf 1335331) (lf 123156845821996) (lf 1335331) (lf 1335331)) (node (lf 15235326147) (lf 131956428636256) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 891813891356016662) (lf 16040911047) (lf 16040911047)) (lf 1035927978913873974)))) (node (node (node (node (lf 155659) (lf 1008916276754251848) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 900818887292551220) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182403) (lf 16643981418) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081609) (lf 999881586957221910) (lf 16712081609) (lf 16712081609))) (node (node (lf 352267) (lf 16644104312) (lf 352267) (lf 352267)) (node (lf 97318390292621) (lf 8855464076158700388406) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 134702523826218) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023543) (lf 972878685722574886) (lf 2023543) (lf 2023543))) (node (node (lf 1466515) (lf 9150611964845915668504) (lf 1466515) (lf 1466515)) (node (lf 12550840499) (lf 8855355999663247949896) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 7305658325498614562824) (lf 48934106587207) (lf 48934106587207)) (node (lf 3326231) (lf 7305793463174249873470) (lf 3326231) (lf 3326231))) (node (node (lf 102815008792731) (lf 131951865233436) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454618) (lf 8412724220483030745172) (lf 104466155454618) (lf 104466155454618)) (node (lf 53332690018385) (lf 909828289194442764) (lf 53332690018385) (lf 53332690018385)) (lf 9060401163))) (node (node (node (lf 1335435) (lf 116557561380948) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 1116991671688151092) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 1103500665089097736) (lf 1630279) (lf 1630279)) (node (lf 1080994217999302828) (lf 104465953177632) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 95118293049477) (lf 98966247473176) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 109963645616186) (lf 3154468903) (lf 3154468903)) (node (lf 129756131049612) (lf 134702925742142) (lf 129756131049612) (lf 129756131049612)) (node (lf 17249018103) (lf 1071957877793341482) (lf 17249018103) (lf 17249018103))) (node (node (lf 14295670937) (lf 94568469331996) (lf 14295670937) (lf 14295670937)) (node (lf 12416622757) (lf 1008916274808094792) (lf 12416622757) (lf 12416622757)) (node (lf 66526426882121) (lf 909828288926007304) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 972885277557784644) (lf 3211559) (lf 3211559))) (node (node (lf 10537353356) (lf 105564659515436) (lf 10537353356) (lf 10537353356)) (node (lf 105015911309471) (lf 9150666041026793046100) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 7010456384819777716246) (lf 6778806339) (lf 6778806339)) (lf 954848891969896476))) (node (node (node (lf 13221568645) (lf 136348502523990) (lf 13221568645) (lf 13221568645)) (node (lf 11879637129) (lf 7379562420672666271798) (lf 11879637129) (lf 11879637129)) (node (lf 1035941177349128326) (lf 1103512760656707606) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856716849) (lf 122052099571744) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 8265042148516679974936) (lf 1695889) (lf 1695889)) (node (lf 62126769446959) (lf 1116994970223198266) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714443) (lf 7305541231908302716936) (lf 16040714443) (lf 16040714443)) (node (lf 17248952513) (lf 882802289357127728) (lf 17248952513) (lf 17248952513))) (node (node (lf 47832447049751) (lf 105563585773596) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 8486457149184428113996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930389) (lf 8781532959386884407304) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 14966579351) (lf 954857686116761644) (lf 14966579351) (lf 14966579351)) (node (lf 106115624272048) (lf 1117024657037197398) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676901) (lf 7969732112650693017622) (lf 15906676901) (lf 15906676901)) (lf 1026919677798285323))) (node (node (node (lf 1122313) (lf 1117018060974129252) (lf 1122313) (lf 1122313)) (node (lf 102816082665643) (lf 8412670160794827784246) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270279) (lf 1103486373316771876) (lf 14564270279) (lf 14564270279)) (node (lf 64877763379250) (lf 7305793448880598712356) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 2214731785) (lf 954846691000483864) (lf 2214731785) (lf 2214731785)) (node (lf 132504104607917) (lf 12885606464) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839167571) (lf 855758700152094728) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 972885284000301124) (lf 3178765) (lf 3178765))) (node (node (lf 48930482233353) (lf 10469687324) (lf 48930482233353) (lf 48930482233353)) (node (lf 16711622837) (lf 125358016593996) (lf 16711622837) (lf 16711622837)) (node (lf 14967005339) (lf 7969669056758351577100) (lf 14967005339) (lf 14967005339)) (lf 3260753)) (node (node (lf 2886000675) (lf 8855473077860397006892) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 9150621013826612281444) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 1071957876451164182) (lf 135805726941383) (lf 135805726941383)) (lf 1116994971498381370)))) (node (node (node (node (lf 548899) (lf 1080973870792310856) (lf 548899) (lf 548899)) (node (lf 125905692565667) (lf 109963242962996) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377215173) (lf 1103466580228128776) (lf 125908377215173) (lf 125908377215173)) (node (lf 1117024664420122824) (lf 828753601236353050) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 1400971) (lf 8486204919017992585240) (lf 1400971) (lf 1400971)) (node (lf 130304007577741) (lf 9150620988537844842550) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 1103490772168654896) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798679) (lf 7969849215037097885734) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161207443) (lf 1116976278525526040) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 8265096218100487585864) (lf 12282388643) (lf 12282388643)) (node (lf 47834326425623) (lf 7010528434717234380808) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277083) (lf 8781532989073698357310) (lf 3277083) (lf 3277083))) (node (node (lf 12550643867) (lf 810742498040643628) (lf 12550643867) (lf 12550643867)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 53332622901328) (lf 1071957875780075532) (lf 53332622901328) (lf 53332622901328)) (lf 918817895927611416))) (node (node (node (lf 1597603) (lf 1035944471588290644) (lf 1597603) (lf 1597603)) (node (lf 10847144907794593103878) (lf 9150593965840568942644) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 1103472078054785036) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856929839) (lf 118759604551712) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 6346382602072256233604) (lf 100065759117336) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 8412670162993851039802) (lf 7449468967) (lf 7449468967)) (node (lf 5436465227) (lf 1103492972668338246) (lf 5436465227) (lf 5436465227)) (node (lf 17249018041) (lf 8781505956480817807402) (lf 17249018041) (lf 17249018041))) (node (node (lf 14295670917) (lf 98966515908636) (lf 14295670917) (lf 14295670917)) (node (lf 531458844581576742) (lf 1026930673317609544) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 66526963769429) (lf 1071957875511640072) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326247) (lf 972886377069412422) (lf 3326247) (lf 3326247))) (node (node (lf 4228128799) (lf 8265042159511796252716) (lf 4228128799) (lf 4228128799)) (node (lf 864796144299262110) (lf 123152416637014) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789635) (lf 101165136347158) (lf 15369789635) (lf 15369789635)) (lf 1116978478555529244))) (node (node (node (lf 1351813) (lf 1026943869403299936) (lf 1351813) (lf 1351813)) (node (lf 11879620745) (lf 900819986804178998) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 134701314785312) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194349) (lf 7969786163542802956324) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302663) (lf 8855337958876459368472) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681342992) (lf 7822320312737077985344) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843434569) (lf 6493929528659879837704) (lf 62127843434569) (lf 62127843434569)) (node (lf 3187075) (lf 972874282441506864) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279781031942) (lf 109961632350236) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107974297) (lf 116561923440716) (lf 101717107974297) (lf 101717107974297)) (node (lf 136903762026649) (lf 909801896888844296) (lf 136903762026649) (lf 136903762026649)) (lf 3211591)) (node (node (lf 35736342732825) (lf 1008900880974135340) (lf 35736342732825) (lf 35736342732825)) (node (lf 140750441873584) (lf 8855464099248444571744) (lf 140750441873584) (lf 140750441873584)) (node (lf 56631493189671) (lf 6494019608349008805910) (lf 56631493189671) (lf 56631493189671)) (lf 1116991672963498036))) (node (node (node (lf 79791760533807327459983364) (lf 15301959780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 783720904639398026) (lf 116560447045686) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502109321) (lf 1103503965503078436) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007219) (lf 891802891542118436) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 1008889885857857560) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 9150611986836148224064) (lf 16174686353) (lf 16174686353)) (node (lf 1728707) (lf 972852292208558088) (lf 1728707) (lf 1728707)) (node (lf 3293453) (lf 108863999836230) (lf 3293453) (lf 3293453))) (node (node (lf 14563877015) (lf 9150593952646429409308) (lf 14563877015) (lf 14563877015)) (node (lf 16711622809) (lf 1080976068272013388) (lf 16711622809) (lf 16711622809)) (node (lf 14899888282) (lf 855760899175350284) (lf 14899888282) (lf 14899888282)) (lf 3162463)) (node (node (lf 11476983971) (lf 11543593004) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 15301689444) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712081639) (lf 7969849206241004863510) (lf 16712081639) (lf 16712081639)) (lf 900825483422728203)))) (node (node (node (node (lf 1204357) (lf 13422911560) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 9150503893848021368884) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 1103475376321282056) (lf 125907840311429) (lf 125907840311429)) (node (lf 60480320782378) (lf 999900282681540634) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 42334217805837) (lf 7822194189957278826520) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 9150666024534118629430) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 42336164282380) (lf 134702926594110) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130743) (lf 891803991053746214) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147990675) (lf 136349643374616) (lf 12147990675) (lf 12147990675)) (node (lf 6863008549520194945170) (lf 9150539933640156676168) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 828759097586614280) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 7969903271426765963326) (lf 3244321) (lf 3244321))) (node (node (lf 6862900449933387776138) (lf 7379517379178834346028) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893667069982) (lf 125358553464916) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 140752589668568) (lf 8781505939988143390732) (lf 140752589668568) (lf 140752589668568)) (lf 1035911486239457304))) (node (node (node (lf 2483101701) (lf 1117009264881107028) (lf 2483101701) (lf 2483101701)) (node (lf 15503515811) (lf 125356405981236) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768226848774) (lf 134699570298892) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192058031) (lf 972881979022753824) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 385055) (lf 7822284261949826400280) (lf 385055) (lf 385055)) (node (lf 16040468655) (lf 1026922976333447226) (lf 16040468655) (lf 16040468655)) (node (lf 5302214727) (lf 134704670638160) (lf 5302214727) (lf 5302214727)) (node (lf 2105589) (lf 101166881570864) (lf 2105589) (lf 2105589))) (node (node (lf 954862087250788484) (lf 8264979100320919928860) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 105015642841255) (lf 126457259802696) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426865689) (lf 855758701360300040) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178801) (lf 1071967769371213898) (lf 3178801) (lf 3178801))) (node (node (lf 6375596059) (lf 109962706092076) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 125351439925334) (lf 35738356162593) (lf 35738356162593)) (node (lf 1035953273856082082) (lf 972859988789952534) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1035922481624170540))) (node (node (node (lf 73735) (lf 1117015861950873696) (lf 73735) (lf 73735)) (node (lf 1515697) (lf 9150485880549023481910) (lf 1515697) (lf 1515697)) (node (lf 48933703852101) (lf 134703730999328) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248952497) (lf 101166076264484) (lf 17248952497) (lf 17248952497))) (node (node (lf 1695903) (lf 8265060162915189489688) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 8412634137495366893632) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192781) (lf 7305586267904576503816) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326211) (lf 909831590682116158) (lf 3326211) (lf 3326211))) (node (node (lf 711652314142883974) (lf 8412670146501176623132) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136902151184567) (lf 8486511192379956658252) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903761928345) (lf 8781623031379431981064) (lf 136903761928345) (lf 136903761928345)) (lf 3342663)) (node (node (lf 87045020344130017658339344) (lf 11543429164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5033746499) (lf 126458870415456) (lf 5033746499) (lf 5033746499)) (node (lf 531485236082262054) (lf 7969786155846221561878) (lf 531485236082262054) (lf 531485236082262054)) (lf 900819990092513334))) (node (node (node (lf 9731907717) (lf 15436177510) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 1116992771199778870) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1103486373450989606) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 999889283538616356) (lf 1859795) (lf 1859795))) (node (node (lf 11879456905) (lf 1116976278525362200) (lf 11879456905) (lf 11879456905)) (node (lf 3691421747) (lf 1116998268758081600) (lf 3691421747) (lf 3691421747)) (node (lf 5906276434) (lf 7010501413119470108680) (lf 5906276434) (lf 5906276434)) (node (lf 3244303) (lf 111063023091786) (lf 3244303) (lf 3244303))) (node (node (lf 14564139161) (lf 9150611967044938924060) (lf 14564139161) (lf 14564139161)) (node (lf 34088820293674) (lf 136353133035596) (lf 34088820293674) (lf 34088820293674)) (node (lf 1826911) (lf 7969732107153134878732) (lf 1826911) (lf 1826911)) (lf 3342687)) (node (node (lf 8338730055520019054755) (lf 9150404814656219037748) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042054213) (lf 1080990361923174502) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040039) (lf 882787995705966614) (lf 2040039) (lf 2040039)) (lf 1080969472745799744))))) (node (node (node (node (node (lf 155653) (lf 954873081225707592) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 864790091615698996) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111478853827) (lf 136354877866086) (lf 117111478853827) (lf 117111478853827)) (node (lf 16711983305) (lf 8191246163922941165590) (lf 16711983305) (lf 16711983305))) (node (node (lf 7379382255801213173892) (lf 16107233392) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26391299309580) (lf 123157516910646) (lf 26391299309580) (lf 26391299309580)) (node (lf 13893214411) (lf 1103500667102363686) (lf 13893214411) (lf 13893214411)) (node (lf 2007269) (lf 891813892429758502) (lf 2007269) (lf 2007269))) (node (node (lf 5570224147) (lf 123155503644696) (lf 5570224147) (lf 5570224147)) (node (lf 3691405347) (lf 8265060189303468556360) (lf 3691405347) (lf 3691405347)) (node (lf 14295916741) (lf 8191093033839028895752) (lf 14295916741) (lf 14295916741)) (node (lf 3227927) (lf 999917876880851032) (lf 3227927) (lf 3227927))) (node (node (lf 10404098780955983101962) (lf 1116978477548781596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015911211163) (lf 1080980466318360660) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321375) (lf 855785093665898508) (lf 15101321375) (lf 15101321375)) (lf 3219847))) (node (node (node (lf 1335431) (lf 13691314252) (lf 1335431) (lf 1335431)) (node (lf 125905692565637) (lf 9150539922645040398388) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 1103490769484300296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676941) (lf 91264834125856) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293082253) (lf 7379508360984463310872) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 900822185827434554) (lf 3288719399) (lf 3288719399)) (node (lf 130305886822541) (lf 134704671424600) (lf 130305886822541) (lf 130305886822541)) (node (lf 991350) (lf 891813892698193962) (lf 991350) (lf 991350))) (node (node (lf 14295474329) (lf 8486276978811053899804) (lf 14295474329) (lf 14295474329)) (node (lf 434212) (lf 1080973869248593992) (lf 434212) (lf 434212)) (node (lf 53332287348809) (lf 855785093397463048) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227941) (lf 7969885260326791331908) (lf 3227941) (lf 3227941))) (node (node (lf 1946370060) (lf 102266124582956) (lf 1946370060) (lf 1946370060)) (node (lf 106115691372719) (lf 1080980466318524500) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 999876089399083020) (lf 1859683) (lf 1859683)) (lf 10201686040))) (node (node (node (lf 9463472261) (lf 125353386082390) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 136351522422836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486430125394151096454) (lf 134702523662358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080995317645164718) (lf 972886377069330464) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 7527172385566955733016) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 125356808634426) (lf 16040583343) (lf 16040583343)) (node (lf 7449862223) (lf 828739306377019400) (lf 7449862223) (lf 7449862223)) (node (lf 17249018081) (lf 7969849220534656024624) (lf 17249018081) (lf 17249018081))) (node (node (lf 47830433718291) (lf 864776896133988380) (lf 47830433718291) (lf 47830433718291)) (node (lf 7010591510958326464662) (lf 131954818023496) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103971162662587912732344344) (lf 882780299124572168) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3211583)) (node (node (lf 12819095707) (lf 954857684774584364) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744825) (lf 15435874390) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778552356) (lf 828752501456273430) (lf 6778552356) (lf 6778552356)) (lf 11543085067))) (node (node (node (lf 1237127) (lf 1035953267681312868) (lf 1237127) (lf 1237127)) (node (lf 58827831877675) (lf 112162400469046) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125765) (lf 1103473179177041956) (lf 119310502125765) (lf 119310502125765)) (node (lf 811091) (lf 855774094523088932) (lf 811091) (lf 811091))) (node (node (lf 2214731789) (lf 8265096191712208519192) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 9150539929242110165056) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461298487312) (lf 7305604282303086018568) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260681) (lf 891820490707484740) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768329) (lf 1026906483659030556) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115288703129) (lf 1026932872340865100) (lf 106115288703129) (lf 106115288703129)) (node (lf 1117015867454455960) (lf 7231799293808627335180) (lf 1117015867454455960) (lf 1117015867454455960)) (lf 3178833)) (node (node (lf 2617548835) (lf 1026915280154820652) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 136354475212896) (lf 13624729795) (lf 13624729795)) (node (lf 16577781959) (lf 101165136740374) (lf 16577781959) (lf 16577781959)) (lf 1116992772206690358)))) (node (node (node (node (lf 548875) (lf 1026930675263766600) (lf 548875) (lf 548875)) (node (lf 12148056227) (lf 8412616116499787612212) (lf 12148056227) (lf 12148056227)) (node (lf 117111747322053) (lf 136355548954736) (lf 117111747322053) (lf 117111747322053)) (node (lf 2040049) (lf 747682203089240090) (lf 2040049) (lf 2040049))) (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 95119232770189) (lf 9150611981338590085174) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 134701583564842) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 999900283486847014) (lf 8121147495) (lf 8121147495))) (node (node (lf 1728659) (lf 125354526933016) (lf 1728659) (lf 1728659)) (node (lf 12148170915) (lf 9150503904843137646664) (lf 12148170915) (lf 12148170915)) (node (lf 52232775721031) (lf 747672310303211528) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162395) (lf 7453367415764194721854) (lf 3162395) (lf 3162395))) (node (node (lf 10671595675) (lf 136349911810076) (lf 10671595675) (lf 10671595675)) (node (lf 104466155389082) (lf 1008922871877861460) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690018337) (lf 101164465651724) (lf 53332690018337) (lf 53332690018337)) (lf 123154362793995))) (node (node (node (lf 1597579) (lf 1008922873824018516) (lf 1597579) (lf 1597579)) (node (lf 56628540137507) (lf 12080300084) (lf 56628540137507) (lf 56628540137507)) (node (lf 56629748359235) (lf 1103503963624030216) (lf 56629748359235) (lf 56629748359235)) (node (lf 1957999) (lf 107764488110112) (lf 1957999) (lf 1957999))) (node (node (lf 112710479093893) (lf 819738702179123224) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243499) (lf 7822338323837052616762) (lf 4228243499) (lf 4228243499)) (node (lf 1062962225558880396) (lf 1103490773510832196) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 141303956299993) (lf 7231979454286396899370) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 12147990661) (lf 8486313007608072929308) (lf 12147990661) (lf 12147990661)) (node (lf 1098979476296319140) (lf 9150593976835685220424) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48934106505241) (lf 101164197216264) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227943) (lf 999906875724660804) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 7527172396562072010796) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 131955623329876) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 7181492323) (lf 8781343815899115896854) (lf 7181492323) (lf 7181492323)) (lf 1008892087498440732))) (node (node (node (lf 1155205) (lf 136348770959446) (lf 1155205) (lf 1155205)) (node (lf 1450151) (lf 9150449851752004452406) (lf 1450151) (lf 1450151)) (node (lf 1646665) (lf 1103473178505953306) (lf 1646665) (lf 1646665)) (node (lf 7584202832) (lf 828753601907441700) (lf 7584202832) (lf 7584202832))) (node (node (lf 1302667) (lf 8412616101106624823320) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 12483117114) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 630578719991365640) (lf 14966972615) (lf 14966972615)) (node (lf 17248821441) (lf 7969876242132420296752) (lf 17248821441) (lf 17248821441))) (node (node (lf 84022336846697872777953286) (lf 7822320292945868685340) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 954875278302806092) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622493337) (lf 891787498379329544) (lf 123709622493337) (lf 123709622493337)) (lf 3195205)) (node (node (lf 14966841503) (lf 8855392013067104190508) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231119024) (lf 16107044950) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369543845) (lf 8781388851895389683734) (lf 15369543845) (lf 15369543845)) (lf 98963160465419))) (node (node (node (lf 40133852209157) (lf 1117018061242564708) (lf 40133852209157) (lf 40133852209157)) (node (lf 102815948431523) (lf 8486457137089800208438) (lf 102815948431523) (lf 102815948431523)) (node (lf 119310502125705) (lf 1103489671851704356) (lf 119310502125705) (lf 119310502125705)) (node (lf 2023669) (lf 882795692287361060) (lf 2023669) (lf 2023669))) (node (node (lf 3288473609) (lf 8855392002071987912728) (lf 3288473609) (lf 3288473609)) (node (lf 132503030833297) (lf 9150593972437638709312) (lf 132503030833297) (lf 132503030833297)) (node (lf 1745107) (lf 882780298318970888) (lf 1745107) (lf 1745107)) (node (lf 3195149) (lf 999906881764573252) (lf 3195149) (lf 3195149))) (node (node (lf 48380659310614) (lf 8412724189696705167388) (lf 48380659310614) (lf 48380659310614)) (node (lf 12953526425) (lf 1035940071595622476) (lf 12953526425) (lf 12953526425)) (node (lf 14966939803) (lf 8781325796003048243212) (lf 14966939803) (lf 14966939803)) (lf 3293521)) (node (node (lf 11476967587) (lf 126455380754476) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 126459138850916) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 7231979443291280621590) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 12483354682)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117002667811340360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 8265060178308352278580) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111478853765) (lf 134699301470216) (lf 117111478853765) (lf 117111478853765)) (node (lf 61030076604459) (lf 891813891624452122) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1663115) (lf 9150287705672744402968) (lf 1663115) (lf 1663115)) (node (lf 130303739076749) (lf 126456051843126) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 134701986218032) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798647) (lf 8781505954281794551846) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 10201415704) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 8486457146985404858440) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 7231889363602151653384) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326235) (lf 891817185193279550) (lf 3326235) (lf 3326235))) (node (node (lf 10671579283) (lf 9150395803058917769260) (lf 10671579283) (lf 10671579283)) (node (lf 35738356244535) (lf 1026937270387376212) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332622901280) (lf 7231979437793722482700) (lf 53332622901280) (lf 53332622901280)) (lf 954846692946640920))) (node (node (node (lf 7158066364012550996100) (lf 116557293109332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192639614982) (lf 123157382692916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56630687948871) (lf 1103473177566429196) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129856897071) (lf 122058139484192) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7526974222789667537028) (lf 7822257240352062128152) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 8486457139288823463994) (lf 7449600047) (lf 7449600047)) (node (lf 5436465223) (lf 134703462613062) (lf 5436465223) (lf 5436465223)) (node (lf 141303956054201) (lf 8781541985277836836906) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 810733705035399300) (lf 7084369465202851627036) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 531458844581576726) (lf 8855464086054305038408) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 53332287332377) (lf 7231979435594699227144) (lf 53332287332377) (lf 53332287332377)) (node (lf 3195179) (lf 8191327255104513048646) (lf 3195179) (lf 3195179))) (node (node (lf 6375612447) (lf 8412616112101741101100) (lf 6375612447) (lf 6375612447)) (node (lf 864796144030826654) (lf 1080987063388209238) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789603) (lf 855766396733489174) (lf 15369789603) (lf 15369789603)) (lf 10469212171))) (node (node (node (lf 1613957) (lf 1035951068658057312) (lf 1613957) (lf 1613957)) (node (lf 1450149) (lf 8265042165009354391606) (lf 1450149) (lf 1450149)) (node (lf 48933703852103) (lf 134701583253536) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192107185) (lf 855785095276511268) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1433735) (lf 9150485864056349065240) (lf 1433735) (lf 1433735)) (node (lf 11216124826914795126800) (lf 9150485886046581620800) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192783) (lf 828744803935240200) (lf 62128917192783) (lf 62128917192783)) (node (lf 3195139) (lf 8781623053369664536624) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834835) (lf 918820093004709916) (lf 100615582834835) (lf 100615582834835)) (node (lf 136901614297269) (lf 1026932871938097228) (lf 136901614297269) (lf 136901614297269)) (node (lf 136904298930377) (lf 972852292208951304) (lf 136904298930377) (lf 136904298930377)) (lf 3227975)) (node (node (lf 53328528777241) (lf 1026915279752052780) (lf 53328528777241) (lf 53328528777241)) (node (lf 1597507) (lf 9150612004428334268512) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 828755799991205910) (lf 61029808136231) (lf 61029808136231)) (lf 12080021511))) (node (node (node (lf 9740205138888510980100) (lf 1117019160485757030) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 837765199746654346) (lf 1008906378532274230) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 13490495625) (lf 1103512761596231716) (lf 13490495625) (lf 13490495625)) (node (lf 2023651) (lf 7969885242734605287460) (lf 2023651) (lf 2023651))) (node (node (lf 5436219409) (lf 1035911484024733720) (lf 5436219409) (lf 5436219409)) (node (lf 132504104607889) (lf 125357211287616) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728659) (lf 6272631650169745866760) (lf 1728659) (lf 1728659)) (node (lf 3326221) (lf 972886383511928902) (lf 3326221) (lf 3326221))) (node (node (lf 119307280507017) (lf 123155772080156) (lf 119307280507017) (lf 119307280507017)) (node (lf 9150449853405433594008) (lf 1117004865827848268) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 14899822746) (lf 891789696731185164) (lf 14899822746) (lf 14899822746)) (lf 3244383)) (node (node (lf 12013854883) (lf 9150666019036560490540) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 9150666049822886068324) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175128777) (lf 8781505945485701529622) (lf 16175128777) (lf 16175128777)) (lf 918839886160166976)))) (node (node (node (node (lf 1335429) (lf 112159246434380) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 112162266251316) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 1103478674856214536) (lf 125908377182341) (lf 125908377182341)) (node (lf 58830449360938) (lf 1071957876719599642) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 80999653353768227677749252) (lf 774702704563159064) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 131953610063926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 43985633050636) (lf 134703329247300) (lf 43985633050636) (lf 43985633050636)) (node (lf 16577781943) (lf 7969885243834116915238) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474323) (lf 6641602571436743295004) (lf 14295474323) (lf 14295474323)) (node (lf 1482805) (lf 116561655005256) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 7231916385199915925512) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 972881979022901310) (lf 3277089) (lf 3277089))) (node (node (lf 1286173) (lf 8855256905078282829868) (lf 1286173) (lf 1286173)) (node (lf 11732412989545260630046) (lf 1035944469642133588) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101313240) (lf 7969876222341210996748) (lf 15101313240) (lf 15101313240)) (lf 83569997447179))) (node (node (node (lf 4630585349) (lf 1117009265149542484) (lf 4630585349) (lf 4630585349)) (node (lf 12282355879) (lf 126455917625396) (lf 12282355879) (lf 12282355879)) (node (lf 98531217821735768159698950) (lf 134700240994326) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235982) (lf 891820483057057824) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647199) (lf 864774697110732824) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1116994970223034426) (lf 11745452199) (lf 11745452199)) (node (lf 6375989323) (lf 1103503968992739416) (lf 6375989323) (lf 6375989323)) (node (lf 2105581) (lf 972878686393663536) (lf 2105581) (lf 2105581))) (node (node (lf 954862087519223940) (lf 8412553052910864777244) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 105015642841239) (lf 1080973869248757832) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769417) (lf 7969849198544423469064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211569) (lf 1071975465952673872) (lf 3211569) (lf 3211569))) (node (node (lf 4228112407) (lf 7822338316140471222316) (lf 4228112407) (lf 4228112407)) (node (lf 4362584112) (lf 1080989262411497558) (lf 4362584112) (lf 4362584112)) (node (lf 1876069) (lf 999881586956828694) (lf 1876069) (lf 1876069)) (lf 94565113888779))) (node (node (node (lf 188423) (lf 1117015862219309152) (lf 188423) (lf 188423)) (node (lf 1450121) (lf 109963377180726) (lf 1450121) (lf 1450121)) (node (lf 44535120437257) (lf 16442327072) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731837104) (lf 972878685588357156) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1695919) (lf 8412634115505134338072) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 9150503900445091135552) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 675614716265152520) (lf 62128917192777) (lf 62128917192777)) (node (lf 3350935) (lf 104465953325118) (lf 3350935) (lf 3350935))) (node (node (lf 819738705199775878) (lf 954848890023739420) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12416639129) (lf 1008918473831350348) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454554312) (lf 6051207673089068548108) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162443)) (node (node (lf 87046200935750735069642768) (lf 8412724198492798189612) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277955) (lf 1117015860944126048) (lf 13356277955) (lf 13356277955)) (node (lf 16040911075) (lf 8781442895090918227990) (lf 16040911075) (lf 16040911075)) (lf 954863185889493046))) (node (node (node (lf 13490004101) (lf 131948912394251) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 12214517814) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175202411205714526218) (lf 1103489671985922086) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859763) (lf 828755801064947750) (lf 1859763) (lf 1859763))) (node (node (lf 96766755176584) (lf 10201251864) (lf 96766755176584) (lf 96766755176584)) (node (lf 3959857203) (lf 12885770304) (lf 3959857203) (lf 3959857203)) (node (lf 5704925252) (lf 7231862342004387381256) (lf 5704925252) (lf 5704925252)) (node (lf 3260687) (lf 972888582535184458) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007049) (lf 125354795368476) (lf 119309428007049) (lf 119309428007049)) (node (lf 34088820293658) (lf 1008922871206690900) (lf 34088820293658) (lf 34088820293658)) (node (lf 12913153249393488019486) (lf 828753600296828940) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3285391)) (node (node (lf 1351717) (lf 100067638165556) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 1117019159479009382) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892553) (lf 7969876227838769135638) (lf 1892553) (lf 1892553)) (lf 1116998269764829248))))) (node (node (node (node (node (lf 286725) (lf 109960223178824) (lf 286725) (lf 286725)) (node (lf 10773348927598900822020) (lf 9150449850652492824628) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 117111747289283) (lf 1117024657037197418) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040037) (lf 909809593470238742) (lf 2040037) (lf 2040037))) (node (node (lf 106507) (lf 16107044875) (lf 106507) (lf 106507)) (node (lf 24741830492172) (lf 8486529194683838267446) (lf 24741830492172) (lf 24741830492172)) (node (lf 13758980291) (lf 1103503965637296166) (lf 13758980291) (lf 13758980291)) (node (lf 2007253) (lf 909828290939273254) (lf 2007253) (lf 2007253))) (node (node (lf 1237139) (lf 1026904285038542872) (lf 1237139) (lf 1237139)) (node (lf 3691405331) (lf 8486421118188385828936) (lf 3691405331) (lf 3691405331)) (node (lf 14564368581) (lf 828753600028393480) (lf 14564368581) (lf 14564368581)) (node (lf 3277079) (lf 1071975470918910040) (lf 3277079) (lf 3277079))) (node (node (lf 10404224882845128286218) (lf 10469851164) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 102816351084699) (lf 1117009263874195540) (lf 102816351084699) (lf 102816351084699)) (node (lf 123160269275294) (lf 882806691430170636) (lf 123160269275294) (lf 123160269275294)) (lf 83571943604235))) (node (node (node (lf 1597575) (lf 13690830859) (lf 1597575) (lf 1597575)) (node (lf 125906229436549) (lf 116560312827956) (lf 125906229436549) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 1103492968507588616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676909) (lf 1071950177184858144) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479126669) (lf 810731501582188568) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228259887) (lf 8412616119798322495546) (lf 4228259887) (lf 4228259887)) (node (lf 129756131049668) (lf 134705074077790) (lf 129756131049668) (lf 129756131049668)) (node (lf 8121139288) (lf 101166478917674) (lf 8121139288) (lf 8121139288))) (node (node (lf 12147957893) (lf 774704904928591900) (lf 12147957893) (lf 12147957893)) (node (lf 12416622771) (lf 1117002666804428872) (lf 12416622771) (lf 12416622771)) (node (lf 66526963769431) (lf 882806691161735176) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309861) (lf 8191246189211708604484) (lf 3309861) (lf 3309861))) (node (node (lf 2147721228) (lf 8412580083304722071596) (lf 2147721228) (lf 2147721228)) (node (lf 106115691372703) (lf 1117009263874359380) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 693636808134836246) (lf 6913040483) (lf 6913040483)) (lf 810733703893778460))) (node (node (node (lf 1122437) (lf 126452897726550) (lf 1122437) (lf 1122437)) (node (lf 11879637157) (lf 8855274924974350483510) (lf 11879637157) (lf 11879637157)) (node (lf 1035937878814244998) (lf 134700241387542) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407076245678) (lf 999907975236206624) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1302673) (lf 7822320290746845429784) (lf 1302673) (lf 1302673)) (node (lf 8781505959783715651750) (lf 8855473085556978401338) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 7010393326728413020168) (lf 13893198023) (lf 13893198023)) (node (lf 17249018049) (lf 8781505959779352690736) (lf 17249018049) (lf 17249018049))) (node (node (lf 30238650343447) (lf 8486367050803601473564) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 136352864600136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103972048137830297584074776) (lf 7969876220142187741192) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3277119)) (node (node (lf 14966579355) (lf 8265096202707324796972) (lf 14966579355) (lf 14966579355)) (node (lf 141300197744817) (lf 136347495776342) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789637) (lf 7231862349700968775702) (lf 15369789637) (lf 15369789637)) (lf 864790093561856052))) (node (node (node (lf 1368199) (lf 125351439925259) (lf 1368199) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 954863182332723254) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490512069) (lf 1103478676735262756) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 7969849213937586257956) (lf 811059) (lf 811059))) (node (node (lf 3288473613) (lf 8412670144302153367576) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 116561118134336) (lf 11879686289) (lf 11879686289)) (node (lf 101553901350691461298454544) (lf 792708304429383688) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293449) (lf 909834889216999492) (lf 3293449) (lf 3293449))) (node (node (lf 48930482233367) (lf 85769021210652) (lf 48930482233367) (lf 48930482233367)) (node (lf 136902151184565) (lf 8855464088253328293964) (lf 136902151184565) (lf 136902151184565)) (node (lf 9150593986187708924056) (lf 7453160222693544607756) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3211601)) (node (node (lf 2885984291) (lf 9150611975841031946284) (lf 2885984291) (lf 2885984291)) (node (lf 14161600707) (lf 1035953265735155812) (lf 14161600707) (lf 14161600707)) (node (lf 15503777959) (lf 972878684648833046) (lf 15503777959) (lf 15503777959)) (lf 12214919222)))) (node (node (node (node (lf 286739) (lf 1035937874518523976) (lf 286739) (lf 286739)) (node (lf 15369281699) (lf 900818888634728500) (lf 15369281699) (lf 15369281699)) (node (lf 125907840344261) (lf 1103458883646619656) (lf 125907840344261) (lf 125907840344261)) (node (lf 1974473) (lf 855768595756744730) (lf 1974473) (lf 1974473))) (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 130303739125901) (lf 125356540198966) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 134702523875376) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147479) (lf 1071957877524906022) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 9150620972045170425880) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 112163608428616) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 7969741112153366380552) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 882809985938522174) (lf 3195163) (lf 3195163))) (node (node (lf 102814874558611) (lf 7527082324569524437036) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 8855446078252865290324) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332689952801) (lf 972878683977744396) (lf 53332689952801) (lf 53332689952801)) (lf 1105931))) (node (node (node (lf 1335443) (lf 1008922874092453972) (lf 1335443) (lf 1335443)) (node (lf 56628540203047) (lf 8412724202890844700724) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 1103512759717183496) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129856929895) (lf 108863999754272) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552835717) (lf 8855256894083166552088) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 9150503897146556252218) (lf 7449468971) (lf 7449468971)) (node (lf 129756131000460) (lf 134703328395332) (lf 129756131000460) (lf 129756131000460)) (node (lf 16712130777) (lf 855777393057972266) (lf 16712130777) (lf 16712130777))) (node (node (lf 14295474309) (lf 810733701947621404) (lf 14295474309) (lf 14295474309)) (node (lf 1499191) (lf 123158724870216) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 972878683709308936) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260711) (lf 8781623064364780814404) (lf 3260711) (lf 3260711))) (node (node (lf 2214846491) (lf 7822320301741961707564) (lf 2214846491) (lf 2214846491)) (node (lf 864796144299327662) (lf 136353669906516) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6913024035) (lf 747680004065984534) (lf 6913024035) (lf 6913024035)) (lf 1026906486007955484))) (node (node (node (lf 11074117765) (lf 1106006) (lf 11074117765) (lf 11074117765)) (node (lf 1515687) (lf 105565330604086) (lf 1515687) (lf 1515687)) (node (lf 44535120453701) (lf 134702523695130) (lf 44535120453701) (lf 44535120453701)) (node (lf 7584202800) (lf 828755800930730020) (lf 7584202800) (lf 7584202800))) (node (node (lf 1433739) (lf 8486403077401597247512) (lf 1433739) (lf 1433739)) (node (lf 62125695672337) (lf 9150666026733141884986) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 7969624018563054534664) (lf 16040714439) (lf 16040714439)) (node (lf 1157561459784024256) (lf 891809488611885104) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 84023517438318590189256710) (lf 8412616103305648078876) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719541) (lf 8855392030659290234956) (lf 106115288719541) (lf 106115288719541)) (node (lf 136903762026697) (lf 7969885227341442498568) (lf 136903762026697) (lf 136903762026697)) (lf 3342661)) (node (node (lf 35736342749213) (lf 9150539918246993887276) (lf 35736342749213) (lf 35736342749213)) (node (lf 140750441922744) (lf 16643981398) (lf 140750441922744) (lf 140750441922744)) (node (lf 9003074083391570215076) (lf 828753600967917590) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1080962874132037643))) (node (node (node (lf 40133852274697) (lf 15301927012) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816082649251) (lf 8855392018564662329398) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490512009) (lf 1103490771363348516) (lf 13490512009) (lf 13490512009)) (node (lf 2007267) (lf 7969876235535350530084) (lf 2007267) (lf 2007267))) (node (node (lf 5435957257) (lf 9150539907251877609496) (lf 5435957257) (lf 5435957257)) (node (lf 12953460881) (lf 123158187999296) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 891787497707929608) (lf 14295916739) (lf 14295916739)) (node (lf 3244301) (lf 1071964475802632260) (lf 3244301) (lf 3244301))) (node (node (lf 10268893321) (lf 8486511165991677591580) (lf 10268893321) (lf 10268893321)) (node (lf 16711688377) (lf 9150621000632472748108) (lf 16711688377) (lf 16711688377)) (node (lf 14161633435) (lf 6272586616372495335436) (lf 14161633435) (lf 14161633435)) (lf 3342673)) (node (node (lf 12013838499) (lf 1080958476085968940) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1080989262411546724) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16711999717) (lf 7305766419586253045782) (lf 16711999717) (lf 16711999717)) (lf 12483387450)))) (node (node (node (node (lf 1106053) (lf 1117002666804314123) (lf 1106053) (lf 1106053)) (node (lf 12148121765) (lf 8412634130898297126964) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 1103472077786349576) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320979018) (lf 101165405175834) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1155085) (lf 85772107743256) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 1116992771199942710) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 43985633099844) (lf 1103500667773452336) (lf 43985633099844) (lf 43985633099844)) (node (lf 7986667575) (lf 882796791798988838) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147957907) (lf 9150666008041444212760) (lf 12147957907) (lf 12147957907)) (node (lf 12550824099) (lf 954873079279550536) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 765686708812726280) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178785) (lf 7969885257028256448574) (lf 3178785) (lf 3178785))) (node (node (lf 12550660251) (lf 98967589650476) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244527) (lf 8855464092651374805076) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332220182560) (lf 855760900383555596) (lf 53332220182560) (lf 53332220182560)) (lf 83571944112152))) (node (node (node (lf 1089541) (lf 116555346771979) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109417990) (lf 1026919678201331764) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98530627489893313900199942) (lf 1103478675124649996) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110620845065368920025317422) (lf 130854232637472) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7527046280383705464964) (lf 9150422813661565763608) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 9150539925943575281722) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 1103500669249847366) (lf 6376005711) (lf 6376005711)) (node (lf 16711884985) (lf 855785096081817648) (lf 16711884985) (lf 16711884985))) (node (node (lf 954848893111255172) (lf 9150404801462079504412) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 105015777091763) (lf 9150611991234194735176) (lf 105015777091763) (lf 105015777091763)) (node (lf 66526426865737) (lf 7305766411889671651336) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244331) (lf 8781623065464292442182) (lf 3244331) (lf 3244331))) (node (node (lf 2080595991) (lf 8486403088396713525292) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 1117015860944044118) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007363) (lf 882787994900365334) (lf 15504007363) (lf 15504007363)) (lf 918828891043889196))) (node (node (node (lf 13221798021) (lf 123152416636939) (lf 13221798021) (lf 13221798021)) (node (lf 1515685) (lf 8412616117599299239990) (lf 1515685) (lf 1515685)) (node (lf 44535120453641) (lf 134701985955872) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248952559) (lf 882806693040783396) (lf 17248952559) (lf 17248952559))) (node (node (lf 1695879) (lf 109961363914776) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491191824) (lf 109964048269376) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750395977) (lf 7010438362724686807048) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 882809992917844030) (lf 3227907) (lf 3227907))) (node (node (lf 100615985504407) (lf 9150503880653881835548) (lf 100615985504407) (lf 100615985504407)) (node (lf 12953526455) (lf 1117004865827684428) (lf 12953526455) (lf 12953526455)) (node (lf 123709622395033) (lf 999873890375827464) (lf 123709622395033) (lf 123709622395033)) (lf 3260743)) (node (node (lf 53330676293661) (lf 94565114232876) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 65427854647335) (lf 7010528442413815775254) (lf 65427854647335) (lf 65427854647335)) (lf 12080701492))) (node (node (node (lf 9740205143286557491204) (lf 15436144742) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 837764100167843978) (lf 1026920777310191670) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14564270217) (lf 1103478676869480486) (lf 14564270217) (lf 14564270217)) (node (lf 2023635) (lf 8191246171619522560036) (lf 2023635) (lf 2023635))) (node (node (lf 9731940489) (lf 83569997955096) (lf 9731940489) (lf 9731940489)) (node (lf 8855301943827497320592) (lf 8855473088855513284672) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1744981) (lf 6493992579054663139336) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 999907981276201030) (lf 3162383) (lf 3162383))) (node (node (lf 119309428007063) (lf 8486529180390187106332) (lf 119309428007063) (lf 119309428007063)) (node (lf 1531963) (lf 13691076684) (lf 1531963) (lf 1531963)) (node (lf 14094516378) (lf 76971182915596) (lf 14094516378) (lf 14094516378)) (lf 3277151)) (node (node (lf 12013887651) (lf 131952938975276) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 131956697071716) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974503) (lf 7305793441184017317910) (lf 1974503) (lf 1974503)) (lf 954868683179196480)))) (node (node (node (node (lf 1597573) (lf 112157300195339) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 954862082821095476) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172896167502018) (lf 134702523547656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175177957) (lf 101166075904032) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000833945388945089052676) (lf 8264916047727113371672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 136351656640566) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871749) (lf 134703463465030) (lf 130305886871749) (lf 130305886871749)) (node (lf 136356019617974) (lf 972868784883367974) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14295670931) (lf 7527046286976412385308) (lf 14295670931) (lf 14295670931)) (node (lf 3557179428) (lf 1008916274136924232) (lf 3557179428) (lf 3557179428)) (node (lf 48934106603593) (lf 7305703361494888349704) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326241) (lf 1071961172301447230) (lf 3326241) (lf 3326241))) (node (node (lf 18143888236557) (lf 9150404810258172526636) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691405495) (lf 8855473099850629562452) (lf 106115691405495) (lf 106115691405495)) (node (lf 140752589668568) (lf 891789697402585100) (lf 140752589668568) (lf 140752589668568)) (lf 1080947482513244184))) (node (node (node (lf 2483134469) (lf 14228185172) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 12080463924) (lf 15503581351) (lf 15503581351)) (node (lf 113812943986883) (lf 1103472078725873686) (lf 113812943986883) (lf 113812943986883)) (node (lf 131957436235950) (lf 107757508788256) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 647215) (lf 8855301930079440338968) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 12482953274) (lf 12819226795) (lf 12819226795)) (node (lf 7449731147) (lf 6051162634893771505672) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 999900284157935664) (lf 2007277) (lf 2007277))) (node (node (lf 954862087519273092) (lf 837755299711893532) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 100617327796375) (lf 1117002666804592712) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287234073) (lf 8781505937789120135176) (lf 53332287234073) (lf 53332287234073)) (lf 3244337)) (node (node (lf 6375596055) (lf 918828889097732140) (lf 6375596055) (lf 6375596055)) (node (lf 4362584096) (lf 1117018059967332438) (lf 4362584096) (lf 4362584096)) (node (lf 6778798148) (lf 1071939182068498454) (lf 6778798148) (lf 6778798148)) (lf 1116987273641295879))) (node (node (node (lf 319495) (lf 15033171975) (lf 319495) (lf 319495)) (node (lf 1515657) (lf 7822338321638029361206) (lf 1515657) (lf 1515657)) (node (lf 48933166948361) (lf 134704670638112) (lf 48933166948361) (lf 48933166948361)) (node (lf 974947) (lf 1071957877390688292) (lf 974947) (lf 974947))) (node (node (lf 7600842271574581133446) (lf 8855355973274968883224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460911) (lf 112163071557696) (lf 12953460911) (lf 12953460911)) (node (lf 62128917192721) (lf 7969669054559328321544) (lf 62128917192721) (lf 62128917192721)) (node (lf 3178761) (lf 972881985465417790) (lf 3178761) (lf 3178761))) (node (node (lf 819742003801809030) (lf 8855392004271011168284) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 16711622839) (lf 9150593979034708475980) (lf 16711622839) (lf 16711622839)) (node (lf 1008925627771322520) (lf 6272568601973985820684) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3195211)) (node (node (lf 87046201075363972919820304) (lf 1008900881645305900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 15033253984) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 855785094336987158) (lf 15504007367) (lf 15504007367)) (lf 100064618528822))) (node (node (node (lf 110511187435657) (lf 136348770959466) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 1008906379203444790) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 1103490771497566246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1728691) (lf 828759099599880230) (lf 1728691) (lf 1728691))) (node (node (lf 1204243) (lf 8486511163792654336024) (lf 1204243) (lf 1204243)) (node (lf 3557187619) (lf 9150666030031676768320) (lf 3557187619) (lf 3557187619)) (node (lf 5906276420) (lf 7305649318299359805448) (lf 5906276420) (lf 5906276420)) (node (lf 3293455) (lf 118759604551760) (lf 3293455) (lf 3293455))) (node (node (lf 972878684850667656) (lf 1035913683316555804) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 32438948806682) (lf 1026937269984608340) (lf 32438948806682) (lf 32438948806682)) (node (lf 1576312652513787934) (lf 828755799320117260) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3342703)) (node (node (lf 55528894341157) (lf 9150422829054728552500) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021381) (lf 15435907174) (lf 55531042021381) (lf 55531042021381)) (node (lf 16712081637) (lf 8781532967083465801750) (lf 16712081637) (lf 16712081637)) (lf 12886007872))))))
set_option maxRecDepth 524288 in
private def p31808 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10f221dc0610875061e0448186846b017c11a423780be08da0a7c05d029d054602e8150829b01740a6447d811a11f2240c08d0901027e043809e8147021c051477b89b6125a36bc7810dad1c963c087248ef31e0c80b46d18f061b423aec7830eb91d2e3a5877e8eef1d2c3bd476f8e961dba3a7c74b0e9d1c9e3bc87268ee31df43bb474d8efa1dc238ec77d0e391b563c286d48e471e143a646db8f0a1c8a00ac6db00291b5e36b80148dab1b5400a46d18da20052800c0eb00b640021ccc37903720ab41cc4fc3820201747e14f8181263e0205cc08f017102de04780b689170254245424580ce091213cc09304f109c6049827084e7024c1394275812609d27a8c0931ea109de0498276888b01a4222415980ca05620b0c06502c102160318084816b023c05a40b3811e02ca0adc06502b5173e34285ce8a131a1c284432d8d120cb235cc6830d71066e048819a888f01a4223444980d211227f3c1711fcd3d9e3448f669ec70f947b14f4180ce3d0282cc17120a5415e0b581dca0ab058c8295001a00201c203cc59108c201e2829c10702bb01940ae415f80ca057a828c62905313f3e15380f107760b4a39acfcf0e693ff631484a68def06e402f83311ff9030606084b70b1e1bdc3c187170eca078416684e4889701a4225504f85060802826c44d0d6e1592825c0cb0b0d1d263bc87488ec71d2c3b1470d8f061c32824c08701ce0a0c01f809ca08f00c42135045821200d2821c2c10c8d410626685ec8467017c11940c181ea12dc06046fd8dfa030281fc063020e05bc0ad503d8aae168a81dc925014140e616f80dea06f0b8406f50358c96138a819c7510dbd1b7602d808d0dba407a818c35d068d40be2d6861889070f6c2414fc79f8e0302816c7530ebf1e143af502b81260adc06f502985da037a7e6c0c11f9a053a813c341076d409622e84e080f301e47f181e092870eec4a1470986621c224c0c62f1301408e3718736a03f12cc02d83db203d408602d901f88ae10e2380c7010181407606086f70f061b7c03a501b80b605940a744838c2a120a7adc58f1eb5406637187689fef05947fb50178dee030280acfb10465402e02d900aa0271b8c39f501182ca403e075900d80b601e2805c03b00e140260b280eb054a1c227eac05b1f513eee1dd82d88e63163c273470980b61c243bc87310462003c0038fba8e13016c37387091fa93f1e7e382368e8f1df43a3500785723fa27dec01501823ef436a47398ef21ce2802c107200701940e5815a9fcf041c7f3475b8e961d6a492c92501811be637c80c09eb703042738f5b0ded40067f181da9fff1b8c3774ffd82020532133c37904cd3fee15c83b29ff3022c1334ff780b603ac0d881db029a1c1438d459f8a36167a7fac76f0e961bd27edc7390ef21bca148c08f01f20a447ed46d98db21dba7f9c53b09f51bfe37f80c09fe30bf41904fef8bee191a7f6c2fd06fd3fae12383469fd307141db437d85fa0df27d2c0c7019a3e927f3c06503920ce40ac4fe585fa0c7a396c7810e593f8e38d86e38f021b8a7f0c16503b5054e02e80c11f9a054a7efc0db076d3f7639a8fcf05a91bb63c286ec9f573eac16a4fdb809e02ca7ebc08b00be07ac7eb82690e563f2e3c287349f8f3f2c396497780be3f5a496c1af033e030404f89258dee1e0c375475981ce0a0c16a4729924a24b40ff89768dbb1d6c36cc0c10dba1c02369c7290e621b4c36c86df0eb23f1a37dc6fb01813f1e7e380748eab1e043aa4fd98e621de43ac4fd783d608ca563c265158d3f260808fc89fab01c4002814c9fa702741698fd18dda3f3e3c2873c9f933f2406047058f021c127e6c7051f971e0437d4fc98dfa3db40a647418db21d027e3c00908711c0e3c187029f8b017401d80eb02ca3ea603880c11f521b7a389c77d0e253ede7db87289f8706dc0a64fc18f061ca2387c7850e1d1d463c187509f7f0614060870f1f7b1e1437c47078e0e1df43974fbb829a01c47dcc7031f6f1e0c36f4faf81263eba7dac6d90e613ece2d486169f631cc406086d90dfd3ebe15f82749f5b0b4c7d5c0c10e763ea63c186f69f4f09541e94fa5809a02ca7d1c21f1ee53e864f689db8d1a1a921d8c52b13b50ebe1d880d9075d3e7e06d83b29f3b1a1c20685089f370bbc1e94f99814e12ba7cbc68d0d451a9e29386a69f2b13ac27d45198d2610cc28c4f93839a0ecc7c8c0dd0b0d3e3e34d86830d8e0d6c35c4f8d83e200d27c5c1d9077d3e260eb83be9f0f0e2c1c6831704e50bd67c2868085c70bd417180de9f0b00bc01885ba9f07029c0d54f81857a09ca7bfc51f1efb13ac27c4f7b803600c42104f799b3a0a0c7664f7787160e3c7bac09303da0afc1394f738d120d8c1964f71820e04d2221c06908853dbe3ab8f6d8efa1c1a7b5c4451ed3177c2f286809ecf0c2c1964f6581a2035c01a41f183de07c43404f6380d2131c2214f6189a2037a7afc4b309c91dce3c187729ebb041c09b4f5b8f061d927acc117042200d27abc2bb0c89089e36686c0842b089c10a80349eab1a442a086a69ea719c43604f5183e609c27a7c6290d812ed6347852f0d4d2e3e7a78b8f0a422ed27a7c5270a662e127a6c6910d4d3d2e27784f100693d263538f478cc60c7a7a2c2cd0ca13d0e181839506f53d060f982bd04893cfe26c84dd16bd) (ReplayFast.packedGroup 6 0x409a8f1c0cb0192191a8f0c27b04fe09cc68b51df80ba06fc37f51dd87da1a028edc0c501860f7c02a80348c6f06a409f42cf8baa023430a81eb1fae08cc3be8733059e1d2c31b51d989960fb424551d786ae0f3a8eac09b034d474e2a78f9ca3a30fec8e7c5a90b7d47361fc85bea397170432f86a4a39306ac02680b6a38f169c2df51c58d7a12ba8e1c62f0b5a185a823c01b208d470602880b8a37f3bbc69984531df146f66838e8308a63a128ddce7d1d0e185474751b9811e024c313822305391f8610b82968fbb1f743f0888ea36f1a542d6866a9aff0a0c6bf51b5812a02442ba4d65a36a35a42478d64a36b12442498dfaa367136c2c951b18c22157a3f0c6c7232a033c06683b7079d1f768d2919b0fba1f848d7c68f220d46b6041817ea3570ff42df51a98c3e1b028d3c5490a11469634886a4a3470bec1905195a31a46528d0c1ff1fc9467e04a808f095546762999112a33702540489196a33313ac29184faa32f13b42bb5195805200641b683630269200e2ee86808fd31fa41ca8802a32716a42e0519184a60f4a8c7c6890d814636047918b812206aa8c4c029019a05828c3c5331e990dee132837aa30b07dc0fc8680a3071a040fc838ea303022c15186fe8da3017c0f286d0a2ff04047e6517d811a12f43bc517b83ca08028bcc0f9051602da8bbc1c5070a066a8baceeb08ba3bfa8b9c4cf089145c6018915f1e9604da8b7c5a90b8545b68b280df01220e3a8b5c2cd0779438e8718436802b1d8c00a4fdd8c2a3f728b4c0390922027a6fec46108ba37f28b3c0530275060e0db81010305456e01f915aa2cb024c15f80dea2c71b543704fcd80ba3f328b0c1e705023fe28afc5b722bb1a74340473585460b4c39a8ff8a2b7124414180a11fa20b528acc64b05b1455e0e1810f02c144ce2639132875b07141c282bf0759455634d83550d71454e04d849ca2a30ecc1c190b4a29f0a4c07c80b6a29b0e7c188838885730ae41db4f5789a23d5a8a5c4eb0a3a13ea8a4c5a70cd5451e2d385c0a28b0b941e95143842e0cb28a0c6c70d8104fe084819a827304fc00d8138a27f13b47ce513d857e0ed289dc4ed0a1144e62688644a26f1b1c89ac3710d7144ce1f28444a26313ac27e512f8d861b02896c53109fd44ae043808b085307fc143441f883e007c214512989ba1942893c05109420f7c21051258cfa173a891c30b071d448617883caa23f1b24360511d8d92168a88dc4170b9d446629084faa22f064c2b951158d960bc41e9511389f61984351511183b2165a887c3f10b7d44362da85b30069442e2768570a0530b748145109859a0a12883c5210d45441610f832ca2071a1436051018d1e1a8a87fc6870d8143f60f68272a1eb023404390f4a1f7023404590eea1f31a2c35150f785ca0f3287ac4db093143ce044808721e3075c0d150ef8b5218727f4c2bf070a3fa2876c08d097e1de2875c3dd08ca110a874c05101690e761bc839c8ea71bb43a950e7887240cc03a50e5807a114c21c90e3a06601ca870c0450169437e0e1810f0335437631484aca1b7032c0648642a1b3155c2ce50a3813a428c0ee50d7822a0c2c0cd50d5877606cc80050d3837a0cc40a6502381da0aac0f59022a1a303a4020849501413f7613e81e71fb9433e0e4815a8bd700ec03a45e98062042c086844b0bd217ac34047478b761a021f4c3e907ce1a0237bc3310dee1c1c11843998e8e0e62866c1e52016432e7db8230a1930c2419650c788da0212862c4b70ef1430e03281c901bd430601c845d092a01cc7ffcfff013d42fe3b784e6a17b072c0ac50bb8b4e170a85cc0e3007201c285bc6210d8142d61d983b521670c441c750b18746037a857c1cd1ec142b609b813f02160cb2855c59109c142a61eb8436a14f041c0b050a58062110a851c6ed0e31428682e8424a13f134483d509d899a112a7b0c2c51ec1426e2668448a133403480c84e0a12f072480d509588c2164480690939fc60772848c3dd211f1334221505f8502417a846c495013d422e2c881dca1130bf41bd50878192031c1d94295852a1b02842c3dd0885420e0198422a1031adc2b1507f805e08a283ec19d027941ee1628644a0f30f74225502384fe00e4811507783e208a283ac6e300e941ce1ee8444a0e31a243418374a0df0f5c21c506d8392057a7eec2a31fba09a2835c2c5076541a61ee84670849419e3b284e0a0cb173421250638dc64032830c3dd0849408e134902300e1417e01f81e7013a3f6c134505d87c60f84340505b83761de27dcc0711f723f0a81dc2c50769409617d831e8e6f08043928736a0430a947e9c0e7007e0a0c7e9449787f2136424b501b820e056a1a5c1651f850d161a286790695405e13d848d016d405611b8fd99fb210e2060c0f5018101e602d80789fa7021c7e95009810e40ea7ebc05f20293f1e02f8fc6925b03944964f6b80d23daa36ec4bb0db91b4e03086d29f8b06c47e24f59824e3d62133c08b04cd3eee07790248e6312dc3984785854e3eea241c08d09051e0e0d8901a8f0306c4804477f896a40823bec2ab1fad01d602d807480e3016c038407780b601da039c05b00e5060e04481828463017c11840a1810e0282134c08b04d106160448184831302240c4443980c210e204ec087013911fe046847e886f018421b443d80c2)) (q (ReplayFast.packedGroup 6 0xeec0f28d3704620ecc395837703261c3c0c48ce490a7018c03483571a51175e28d91008ba7146c3cc85d700d201942e9845d08a6214c2a6854b1c02390c0b28f3490a7114c22e83f100d201940118017243a38040bd813b026e390c195819d01d605940d888591ce5174e3cc85d7089a01a4013801710aa16642e9817b0a9a214c212920f2205081e0138017089a10942de80eb00d2019c032802308ae378c74281b11ab2396401d81e520161b8437286db0e3a081c0ee831d20f9174e3cc85d710aa16642268069004e005c2e98e0510a7485c77445d38f32175c42a85990ba6214c28d8e0b01d6113403480650046005c09d81370d120cac0ce86c1241e392c22b8df71c8e39aa725c0eb00ca37ec7368e47836221622e9c44d00d2009c00b88651c7e141c212842102f6174a71fce3108ae38ba432ce3d08ae38fa42ac06910ca2152702c507084a10842e9c6250ba52196429806900ca008c00b80eb10ca3c9c77b8e050a0e05ec0d8813b026e0cac0ce88591ced2196429844d08ae2192705c54b1e69219607580650046005c7968f011c16141c0bd81b11ab204dc73d819d10b3424c8054853889a01a40328027002e214c283842508421a1431286c10b3221540b28e0508ae382a42ace4b08ae391a429c06900ca214c22b92131bed214e6fd81651c7d1e662eb88530f32216442a4799a1ce051c226921b0bae214c873879900c621948b1cd27089e34b2432d0e7028e11344324799889a009c00b87990a0e48c23ccc45308ae11340348065243a37ec0bd879902ca48a2873c8530bae051c42d90e708b248d2873c8530bae051c42d806500c648cc66f922b10812166219884090a7175c0a3885b00d2018c4298859105a14dc8b18dbb9a9e3c9422e8f3290b3216428d85d7028e48da42cd13b10a7175c3c680d300d2019403190e710a6141c90492331a9e3bd4701825701de48ec12d8ed1054a39146dd81b10f023f143cc8709065e12e41b68f1720763cda429c14710b6113406b80d500d2009c00b882d084a14dc4298ef50c0617c412d88591da2192c3228f36a1cf175c0a390e6a473198c19052338bae051c919885aa1cf216c22680691de6439c91c520980d2019c74e92091d3548ee73a84611ce548e69198f32a46f216c91ad101108148ce2958840a46317c4212522f82ce14443cb522da41e1b02915c5170d4535463ab87551eda1bec005814e8baf16246a845d38046005c8c7813a820b0a9402c86f923f21b542eb85d302060414335492d811224b2914c14721ce38fa913c2b10e11489612d8ed2a40b1b2c3604d519aa2051c90285929c1b06c470652239bc2059471652219bce0594719521f8a7a1aa290ecef320cb114c7744d59804e005c8324d51889a051c03480631ab235446948461242e3bd490dc5070ab93cd635487a09aa3035c0698d5108c2486c0bd8f34a4373544230844d028e035c06985651e6b161c79a521382ca38f2902c53d0a4a212a6a8cd5900c601a49098d50a36f18a405884aea363184c12d82570ba2347467e917f83ca47e28b1c44d028e1572873c17b0a0e159a6acc45708aa11340a380d701a6018c2c38d591a6221960bd8564901b035c013880c90a711342ae484587b611f241cc1b722fd204e0ff85c4901b188424547f1a42e34a23cfd16300e51e1e009800721cd146617d91b6828f204c3f88787028e154c3cf41478c0e17ec3f886110a36051c4068865108a146441841478c22214c0a388532362183441c51b18fe2146c7dec3fb09fd214e3c387f10c22146c7de880b105a214c1fd8f7d10813ef630884dd100b20148a588068f3f1844306879f0f21204e0b1881323621fc2409c7f10d6e1e1c06b80d30a9e161c40c920500c6115c69841478c1a204a0a1c14702863ef290bc45708ba3b92908c6df0ea210da907c027002e17242124ce18c4e1b023f8cce10f0e1fc49098f3580d2018c6ac84571e6936ee034806508ae380c0b28e448f3f1e6426e879e8fe318449088ce100ca1e44907836f06be1fc43ed8dbb0292201a908cce106e6484290ad00b0dbe08bc3bc4ce18f0e48541b992130c22485c67084611031485e403845524094856308921aa1cb0f5c872520980d2019c031845508c2342a3c3d21506e6482490b921500d2019c03280630c22096c12b85fb243635547048e9f1e6639e47248ed302ca1fc415287870f3610c47e24e219b96340c0b28e20a437486c90e88410a7e201a90ec5290a5a202a90dc7990f2214943cb52198e46100290bc36f24293386034806500c6356467085111aa1485603192131a624824909806500d23c1477b8de908b214443088806a427035c0698586a41f035c0698065241e48440b485871bd1484606b80d30b0e3c12907c0d701a6018c2c38d30a41b34bc0b38cd4a417059471a520981a6035c2c386b71e01481e77b85d51e1148160348ef68fe3202c3c881d90fe1480e034806500c6378c69481651c5d48063138223224b449419651ff80ce01941848348a3fb01940318de51a5a0594718451989d614628fdc6e50eae115c21b800900e547e61528fd68da71b4c11951f78cf619fc0fd51f586220e2a8f9c1c323e305d40ad51ef87ae114421b51ed92ca149c4b651eb83ca47a61598232a0eb138483a8768a3cf011407b8084a3cb133c22250278586) (ReplayFast.packedGroup 6 0x79415285d71a6e214c1d9832f06a20ddc118878d0e56067438781a903063392082c0150af6041435e85a0820b005400580590e121454082470980ca018c66c86b5889e3372082c42f0e121b0435a851b02091c2601180170d121a1c0bd813a80df0164005806900ce018c6858d09089e343202cc06900ce0164037845d0e123a6a3c6c023002e04f42a681348e1301bc22e8059085e00542bd844d00d201947798e0102f606fc35b825b1d9e1c242b2478b86621e02384c2a501da01940348e0101aa034c72185a102ca1e0436687090f7110b60b2909300e108b614180a080df0164005842f00d238f40348ee502f601946fb81650f450166005806508a608b4911822d00de115c22980150982002c03380651bf63a5c0df85150f16095c12d8058845b115c0058069243a10bc0bd8015085e002c229822d0a2a1e5a116c51b00ca378435b817b1e6901667368ecb03ca016421691f882a7141c21041058d52212a036c6c90b41002e005842f089a141c0bd908080b30a9407680590ffa1bec0368755020a10f4007822d02a51b6636c84e48f130794118420784ca3d0a005c42f0a0e018c00a844d00ce019402c820709821e246968de51d1206fc28a8d591cb647f4718803b01d601c436f87510e0605443c1800b0022485421e4789802a081c031806508ae1fec66a4207802a01a47798e2f0b1e018c0348d292406081c71745d388a63baa217c0150af6019c0328063085e174c3c6881d09821e246918d5519be343c07a82a50a2a1e2c12b91df1a063ed40f28231065e0cc469e879310a6166a3c4c81d0af6018c22a850d0b3a1e24420481d80d2018c2bd80651a9a353c66d858b0a1e1674420478d8ba615ec0348065103a1e342308e0102d2143c3cb83731096167429e88408f1b01a4904857b00ca3ccc7688e03096e0a9412b923b0b3a39142c7878d1f8920762e9806700ca130422c84571d3e38247698257037e1454076881d1cf21e2c03681e523f210b4082485381aa034c36683b4903b130402c81bf0a2a1e2c3fec0ed054a1de47e686df000a01c23fdc515109d1e262c68cf0885f0054034806500c6096c217806900ca018c3c48ef51bc6143c0b4817f0f2d1e26032806308b2379c28a817f24421e5a2e9c0690ba61e2422c879988ae3bfa3c9c06500c633cc6aa8cdf0b1e1454420473d83d63f5a013c1ff064900563cc8015004e1cf42d1478f855625da39ec0690e7a1e3c3c4806904b63b3c2308ed08f1f115c22c92251dfd1cf6033873d08ae116474f86cd01aa034c0328e491c121e041978331076a3c7239ec0690f121cf490447899dea1184779473d8e7a0a943c480ed00d21e3c12b8e748f1f05a4230878f037a1c223c7c6cd01aa034c0348f15076a0d743d1473d854a1e2407686cd01aa034c034873d0f1e39140b48461219a0cbc19883b51e291e3e152878f1f891e2603480651c061184700473d854a03b436680bd0e7a1e4c3c487fe8f271b3406a80d300d21e4c72281690e1243343dccf15065e0ed23c9c06900ca36e23c4c2a501da1b3406a80d300d201941dd8f15076a0cbc3c090cd02d6380a39ec6c909a62212013c0150f3201a403280630ba6009c6a792091a9a336c12b8cff03ca168c36686c904b633bc68f816701e61e8c39e83bb0bae134c3fd473d80c601a406a80d31a6e0d741da40278ba6018c0138d55096a095c68185a300ce018c68781e500ca337c06a80d300b21b3412d8cf31a4606c407982a50bae34f41da832f04621cb43c786fa8baf0a940d8805906620eec11887891f61009e2e98063089a019422a845119ba351428880270d9a096c6788d2102ce1e8c06a80d300c61ffc1dd835d076a34ea013c063185203540138017004a1b042e4825b0846348425286290f72478466645d380d2018c6948d2f08aa34b2217cd2919aa34bc674817f245d0b3e36d873c83130a0c7d541458c461b0200ac5d3089a018c0c480151aae34c4227817b0d6e35242838562802b1e642e98189089a018c2cc8015089e05140bd854d183e48b4693414580c6009c00b82cf028a381469342cf80ce018c01380171c0a34220a2c793028a000c25a80c500ca018c00b842f19b233b435b81b101e6175c68a82cf2362189431385cb016e33f401f8cc8859f0aac03182ce8f2701940318145085e336467681b101e61adc25a806300b2175c68a808b05561de4375879323620b3e329880d0cb2352c6a182cf1a391e4e06b80c500c6009c00b86250c4e172c05b848b19fa33246a18281092202822ebc0d500c6009413986270c460a3c8d88087199110be283920e828b463c011801721fe04ea00ac7990b32174c0318c290d8206242e980631a5a175c2838d4507ae019466e8cf10362019c68680d5004a0054314827304b6095c68b8d211a02022c0f5827d01e2010c082842f0f7100560c485d300c634b42eb85071a8a140c0bd806519ba019c68680d7018a009c00b87fd02620cac05a8d01199a010c0f280150916354a00ac08707ae016425d84930f26207423e814500291ff60318023002e04d441287fd0ada06a46a9849319991ff606b8027091615da2ebc6b702f611342b14189909e018c2e9806900ca336c0338d0b1a5205ec67781b10d6e1e8c06a80d3028a05242eb87e510a61ff40e987b304b6095c68f8cff054a))) (q (q (ReplayFast.packedGroup 6 0x106c0fcc2250b9d0656131847b030206540fc82bd1446098c50242bd88f6098c1bf41f983f209b40cc8485090e025423d82bd04c61eb65118880857b1eb401a80a90f6107e6242848704c6025423d87d70f5a02a4257907507e207e42ce82bd0a36199427c4a01818a02a482b803486ff28fc30e866706fe2802664c2eb199141d61368199006a106c257505785da12bc02b829ea0771ebc62fc1fd06492b368778bd6944718743338320944314745e34a059fda2b323e4c00b0f9125068778b9a927f43bc57a465b8cb6173414f493b83ae13742cb483583ae068215ec61d0b7e28da0d1c525170506560d18835032907ce0f982bd04f120d600e801b04f203640cd4833821204f2418c1d715fd1fde29885330a3a2c9a3e3c5310a3a23220cac19503461f1a3fac52711c51f1e3fa82b70f8d1fd614f81ed04f2036409f47c784f200bc09e41a3832a12142438095033209b40d187ad006a1ec625780570f5f0b9c14f41a3802e04f20cac181090a121c1318095012e128405780a9032a068c3d68a35034a3fb449d47ad84d6065c06f41a3834a1eb20cac28d012e060413181950346289c7f68ab88f570b047f746ab98be162c2c88c6083f328848778a2283470604131809508f606641368035106a1eac87788310d0a173c36085b1106620a434981a321e21fda0d1c6c710761fd43514195851a025c0c082630d561a142e786c1032a068c0d287b08347173c0fc85a504c6025423d8199006a1874440419583f219d433e85a50d0a15bc0c08263012a11ec3eb80350332043c0ca882d22ca0af43e3861d03451aae04b87af0d5524f627d86698cd20c823d8cfed12811ebe0c0826308f61ebc0d28fed127e43bc49e47af8302098c04a847b04d6065c06f87b1034a43bc3d747b1834a1ec23d3c2c10c851aae04b856f03021aac01780230332043c0ca811522ca09e415e87a70f8e28248788932834724bc50281d703451f1e3638a4520761f1a0d1c1a3125d40ee348868b069a27f23d3c6c10d0619b482b46ab812e025483a86bb0f4e1f5c01a91850d161f1c35586ce8f8f1b1c826903a8f4f1aec0c08263012a11ec36586c30f4e00d48c2868b209a28fc351861d0b5228e23d3c7a721e21f1a83ac6c10cda19cc3419177012a1f5c01a81f304da437c82bc34d209a291465ecf4d13f9317e62f858f197941362998a44a0771a8c522502783ae165a800c0ef20e93fe607290a29fa7072c0b04fc581de425203cc0ef00f133f60778cfc9f6b03bc8fd4fb187f2471a7c0c0f522b13d860759056873b0ab41ce46f785621bda2f4c4cf0bd11b7607786dc9a03023c680422d807e08b27a8c03b22f53cd6074908c9e5b03a48604267855a099a398c0f30e611e160788784890712ec2414977896625da793c1c9204d3a6e08791f29cef073481d4e0b86160e22702c2bd1ea121f602680b490d310a442480b690cf013c1144857891600cc1f5911704ed212600e801f106f09cc06e848a8da717543694817832615d23e5c1930f7b15cc33f838e8f3b013472580b88853032406582730066122a142c2850f96021c04587bd10fa1e7430f842910cd1ef63e58285102e1ef240fc4d10582037a40bc08d011617dc43c85ad0c391ef640f87bd091a18ac046808b0c3a16b47054811899a43aa3dec6270c4643ec434479d90fa188c3de42858f960a1440f86bd21ea215c3ce85a28f9f07fc8e5479d850a207c3e788371c0a20442ab879d23322122404c3fd09351f3e28d881f011a021c2a4854b0f9e205c88088089c97064c6724285903e0a1487d87c50c4e21c2142c08d0116186c046808701160a143258498903f207c3128826903f21c48958e4b0c52207a736c311068d392e87d87bc8f9b1af43e6481fa1f6207a723c54b0d71382e2f888789c0b023404387cf89b212623e6c5090cee1ae23e5ce050f9e187c3e690fb0f9538163e68e0510f243ec2f887ca9c0b1f3404691c29ab303b43694d578cfe0d226a9c30b07153526265878785821902369c7870da5350e029813c9a2f0ff48b74d15a28e17042d48b6c9a172cec3178b4096e32cec1fc8b7096df2e841fe8b6e9a03018c07b8f6099fb11842c884e68e0f1c1c0a84ced81ee4382490c047020e05bc09b491f923e248c1fe892099cb13b42b94cdd838e04fa666c68120ba332e2dc803499931b2c32e497787b22166247847c90ab178c8f2485383e63e02416d18504f1051636481448c7f07241da463d8c7a037431f48218db61caa40ec05101651ff629185290a5e2e423fdc04b08ea02123fac7f5105a149c41447f58a66148442047b985f619aa3dbc5d523d11e4e36286c08f1b1cac11847399ff21ce48c04725837e14540a74709850607941528fd30e120ee437787250e5a45ec118831d065e0dd2384c2830139175e28d86a8885f0b341e1442d837a489a037c1b1200101660d880eb08590056310911e80170164005806900c60054037410599da33c42278cee802b10bc0bd904d00b2002c0348063002a33bc0318ced089e018c678401580b2002c0348063002a01be8b18d28802b01bc02c800b085e005408285d70af6018c0348ccb1a8216846a686bd0d9a1b2424a8257095e096c41087f5053e347c16687b68baf018c034806519b615ec06a80d30b42353436684b701e6095c12d8cff1a3e) (ReplayFast.packedGroup 6 0x48ba4adc02716c91cde4df89e507fa13fc29089d6893311ec50c899301361f5c24d83f70c02283a0d3c6030e6e186c0ca8a0d12b611ec5af8a290136490c0d28499034e06042b985a109d213ec2c8860d17a92d7e36486cb0d861ef40c081a501362b7441a8b5e941b256c23d8a0d1452026c24d83fd0b4228e68ce8bd69453009c5b54a0d8d921ef40c081a50136467419281ff16b1256e4f4924313851cde3018737032a256c2d491ab1439256e23d8a39142e264404d849b07ee182c5064099813243ba39bc47b14520ddc51d8a1d01330ff47d982af0936345c04d809903ce1cdc8b042bd90d20af241bcf530ae5186e0ca86030c3620dc5d4826308f643bc43482bd12b53fbe0ff9024946f0c441cf838a92af1a74736461b832a180c4298263244a11ec306883712ae186c4c28b7517e2064c1fe857309d213f230dd0ef0c3a186c4bd85a50b5a18b40c98beb0bda19dc2b94837832a20dc424907c9463026c14349578c06444c131851b08f6488a41bc02f006220da3ebc993146e28641fe809b0935065630681951fde255c4b081951fde255c3eb8a31144e2b9c036921ca46b075c50a83c305f20b2491d831ea43b487417c831f03fa0a6416483c303ae2e4a90eca15172533261648298945f468c541459f8b3e1aa24abc06d032a3fbc3eb8a31145e255a518c6cb05d648d414c829b009e02d40648cc8945f0ba49104a1583ae0e3c1c48181072643c41e0809705920a6a4abc7d7032a3fbc23d8957142a2f445ae8a3107fa440a50aca1517aa48fc5af4a15942a48743544a15942a0c9419081fd05f20a741c78097144306040d24a15945e48fc50a4957832a255c8ce8bf116ea0ff451084fe92af1f5c0ca8fef08f64674920897b247e255a920d24115e648fc56e524183ae20d40d38181012e0e3414d8393248148fe1fe849b247e45ba921c5a92355490616483c0a47f07f404b829ca47b0ba491dc1fd053148de1f685ba8faf180c3eb523589961972919c4f5033215ca918c47b21dd44c60fe85c4a20719a427e47d784c611ec3eb841b04c6065423d910321de48c49198b75178e0ff489852338a36488e88c9222a46343bc889922d96ea0ff427f510388f6440c364859f245925968808964a45b444c7ca8bbea207098c916922322062f52917cbf1235e2eea916d11324572f548a58bbea45313ac883c3fd09f128a6877861d1452197c88352278622457a912c3e5098e122a911c5330a422ecc8778bb09fdf064c2b987bd09ea0fac136848b1eca02ac0d54195832a1f2c7f7522184360a6290ec52112c5202e005880a9fdf06543de8fef002e20ca7f7c095032a12143de81970332121c8148299053602bc105803499933fbc664521b922614b459f52158bda184a909c6990bd9483e04a8f4b0a120f7c904c11d006947f63488a7ca3f71ac436051f383aa165a8f4c0a901f9479606d83b4a08b025428483df208947861ab8344a3bf14242a98109026946060849180a363002c40c5187801620528c0cf9d0aa204d28bdc2bf22ef07141d951758062007c09d51639f2e28f28acc5210a662ec23c9c6830f2544be2938b7ea257098c87751198d92166a881c51d177d43ee20d8c0aa1cf0ba414f50e187e2473a866c51b09f5430628f8bc6a147132c32149678a42259a84ad2390d491ee62d387b8a127075c0d3508d8d6e33a2840c371079d41d60a48dea8f8f14d43e350578a4e14f4588503b8062007c09e459583ae165253cd1751a5d106e341912e832b065405881ab06fe12142438191031a106a4a0d0a702fd106e058841b12820a7a20dc095083525063d682e720551eb601280d504f1106e0f68219083517e6341914086ff02c415ec193035506560ca85730ce219dc33d84f506fe17e43d68ba9090a1e9c0f9848704c6025423d8941057a106c0f685cf081e110c2f68bad0c3628163178ba28faf25045d447ad890e098c04a847b17521b0436486c30f5a0af453c841a8f5b43bc3d68b9917161a9e34786a68f5b43bc5bf465b886617622fcc19506fe07cc2b984f50cf619dc33884e9090a121c04a847b0f5a196c3d385f9057a106c0f685cf07e213f22fcc263140a17e48778bf717da18bc30d465b890e02543eb82bd083607b42e784a10cb61b023ebc26308f61b0487786c30d921f5c88c8bf88faf2efc3eb8bb0959b1a8c53fc68f145929e60f685cf0942196a440c3fb1efd1eb60ca857309d23d4c3d686c5110117e62f685f90885288e60484dd16811eb65e4914b17bd106e13c80d500690dfe2b984f50cfe19ec33b867109d2121c131809508f609b41c586c106fe106c3628a23090e025423d88810f5a00d415e8a05940a46bc8778bf891032f2488c8c0a883709b4135848504c6106c3d38487012a11ec4408a239752250415e883f006922062428487012a11ec4408a23057a00d403380690bda18742d6887694472b348a58a05a1de2f02440c881006a02bc502903b01be0eac8d18a7e940b02bc20884fb140314c428e8b228823104425747b1a296468c53c441b8d86121404a8487140211ec20d803522da0af41d587b121de2e6c5fc8bd7230e2a3a3d8c7b117511f5e29984fa8f63302c5ef91871531106e23d800b110243bc40c860110dd0dfe2b9826d09ea19ec1318487012a11ec3eb8035057a28fc8778a3a857b)) (q (ReplayFast.packedGroup 6 0x253e605921f16810e46306839092730d34736836102b524ce0928564864724cc191893783fe27e2499c2fb153d24c634e85b90d0124be026891d81f202ca406c8530711187e33d86770c3d20261c7838b0faf0afc13947298d1a1a3c5e2461f848617b230ec5090a3618722fac1d707850e4604c868709da392c2b981810722481431186210bea187c4988a1b127e265230fc5f501320e4434392050c3e188c725847b0e5224a44bd81ff21de0c8c13182fb229a24da394c5f501320e443948687240a188c4fc472981320e442fa849b09da15cc34392050c42187c311818113ce24fc5b445f58132392c2fa89330bea0e4404c84ed0ae61a1c90286210c3e188c0c087290c4228742d491cd10111ca649c81a48beb0e4404c85f50d0e481430f86231c961f5a2fac391013213b42b98687240a188430f880d0c460604919892f129e24742d48729093647342fa89ba929f1a1c902862309363e82497cb6b127e27a2495c4ed0a1221261ef87a980aa108a394d1a514c9187691c86a28723180c04c8e4b072213b42b9861d0e521ea4497884909da15cc0368181106a009c4f047a98c3a2fe2394c18100da24c45038835146518761c88099132225ac30e80991c9613b42b989c308f61ea44a7892b21de276c28d82630a120fc420c916f208a07f43948317047616e40fd494f929e259428d853d223225b230ec61d15ea126c4d5461d89da11ec30e86a90a36263a30ec06d09da15cc0c081a5106a0c9419089dd0cce0a0430e496b8132392c1c8899100da25ac4d3892b0a36285a495cf4903fe24aa4d3d1ed12c925ae1c88991013213b42b9818100da25ac4d385a9131e272c56f91cd15ad272e2a888c3176a2baa4d3cadb127e269a4b5c09909da15cc0c0896b106a285c28d89ca942f13b44c749cb9e9207fc4f1496b89da15cc0c0896b16b224fc4ee49918132392c4998099132228224e1c621081a460402684ae932325ac0368a34931f4384284496b89da15cc4aec181106924fe04d81a49273285c04d89908f53005c00591810f510e4631180990d0e447c27685730302392c1c88b0117ca20d44c6439192ba02644c7839108f6188c527893f05f6098c91e831e8723188c04c8687223e392c23d839121de276c13189390bee2f6a49cd23512723d34293896a931f11ec4c7862315ea43bc131923d2325263e3118687223e13b42b981811c960c4423d898f21de098c1c48393077a0b2462f8298931f2f5c41a897c92bb026472586870c46447c311847b148a28244998a3b146a43bc1318a15062217dc4fe89231479256e34183110d361a024acc3b50711255e1fe83fb161124be494849b12f5212624d89a88faf25644be45f380ae109224cc24112ad0a1e2908bb8832b0ff427e409981320654310861f0c46286424c85f3169a25744e5809b172a07fc143826314421ef22f9c4990132065430f8b9b0936188c4e84499944e02660ca86210c3e188c23d8a19013212644bc892f124e17cc4aa44998c42187c31184990fae009c4ad44999776452c0368bd0813311ec4c780990932065430f86230c4228644be8099131e065431186211432026c91981a503021ef4424813c813302644c781950c42187c514498f832a263c92189c2941b0c448a6839f0d360d6c42983469387188431189c2931f187c31189e8923b1a7404a8a37229a15bc4249185244e00d204cca0d032a188c3108a19032a188c23d83770c3e188448e89910132263a50cc2bd0f95283e34d835b068d283623d81950c42187c50e8499147506563018194834f44bc5c54195832a069c51389e58c362ea24dfc1930ae619ec33f8f770b9e12840d541a78c06069a4b1c69d0691167e298851d16510b8e2908537163d069e17190fb05c6069c0ca847b0b3e258c4998959893624aa2cfc41b17f10b8e17181a712b21b242cf495988f628e44ac8963a2561f2a4acc6a90a4214cc4b148098c1e284a0d3c19512b2069c1718809004e18344f8497f90a639b2171d19d2226146c29091191765069e0ca81a712b225fc17189bf004e468c4d049bf85c60e468d18a8e85c711ec17190ef04c645341c880270c1a26a21c8c311072218344fc42e3890a02544df89e5141a28dc1cf841b032e21ac17183d0941b183457949e5862211ec4f28391864a0c84333861d04c60a0413e81a5077a06041c9839093cb18344f349bf8d921b0c915497f832a42544acca3f12b226fc4bf49d785820e224dfc6c90d8626fa179c2f3206d26fe5228a350a6632f24acc95912ff28ec4bf860d148925fe4bf85f523a2284a4bfc97f146a166c28d916292ff14cc8b14967848240c24acc6cb141211ec51d90ef04c61ef40c0831104c60e241c986c9132e28d40eb90f104fe0f02491c6950d49247e0ff90ba901318345f841a7834e2ea430181a7032a1cda027c04f01711cde513861b93a22e6c24dc1ff2325069e30d87cb032a069c499849b12aa249c2f9860312f117ce0ff83fd0e6e26142e185a70be625fa39bc5c30cca259c27c449b8c06065430d87cb034e126c23d8959093225f224dc923123e473a24cc3fd21de126c1408d16834f180c0ca81a7093211ec39b847b12b626fc04d880917e2126c1fb860b166526fe3068b7493270fac8ee495b937e27941fe84fd09d6275a39bc6a10e6e256c04d849b07fa) (q (ReplayFast.packedGroup 6 0x13a433b867b0cfe13b427a838b071e0dc4739842887eb19641e9437183262024012838f10a60e2c1d186830d8e1b04506862b1f064594242881709a21334909837117922a643dc8bfe86e31b1c18e8a2906e21ae428d84fb0c350c1e0d08a0d20ae27f45168697147e16a43ec87d503263d24274867f09da0e3c4048a2704c6078c28e84f921de19ac1fe83f507fe0c1c6e486d7097e1d8423e50578342064c56f50458632202281bc05320fd3f2628e92289f430fec5a94f5382b639ee12483489ce7188420d41a1834233fe0c98f490cfe33fa588d183101106863088193078a39cc33b867f09da13cc404838f003a214c2128b1103422e2c2c3898316ee0d8473d8173069106860c98e730cfe13b45888123071e098c2748611078a15d40d08fa11ea62e6c298851d16413e860c98f7fa46215d27a9c4fb173506860d08a3e9623064c739867f101200747bb84f509da2c4409d42bd83260af42ba4f498326445c2bb8b8b142d39ee33f86770d7a39c41b086b89ce3064c7384e73832615dc88b84851716161a738cadb130625542ba8e6b894606aa18fc31f0cce17021e1c2cd078537262d486189b8f064c8cb4d698c1a18aa58fc62b0d812c461b58f6695bf0c2c1b38d68945306ac49fc04d0275103e5148b110a52231a1e2c40f03260c2c7bb8f671b8e24fc3598d53078a2b7a519ca33163e148c4654dc78616064c67fc38f19fe15d443481aa9b4b285c2bb442983260e8c8e480cb0852161c40b4d699eee0cb2519c51f0a7223ca514c5250a7e238a512c4db09ae2c624c1c38f227a0e2a3dec62f1159187600e8a288c0318bc5ed440f8c0e260c20786030c02187450d8a251466290426d904d0f79187630e89830c0246745134d058d7a0f4a67fcb8b1273412c8e4461d946a180620789830c0618045f28baf181a2dec26d8d050f791806300861d032628dc4c1919d234629ca30ec1930c0228dc49c46018c02187467f47bd8326164c2bd81ab0f7a21a42ba461d881e180c6b4861c9b3f0ed47c34d6993062ebc2bd8c0d16f6136c2c98d058a3a2f3a67fc60117c932f6264848a98bf0fdc7bf4601881e260c30e8c5f0c0232f467f8393233a2744573916b175933fe0c98b8b071a024c7c88f86997b064c300886315de278c5f182cd077a0e4c7c380c92391317e2078c5f233a32f230ec1930c3a15d265ec60316c22cbc57789e317c613647a24c5f9306317c3018b53163a27445738bad09ae3d1262fc98317250f0e0ec83c297231a142d8915c95072a0c2988a5a937f29a429b8a54881f18944c189bf03262e2c2c38b77090a15dc20784e907e22cf435484f9175d2e2e066895496ef121425349bf8c4a26fc40b4b73942e02625afc00b0f212d76048802113bd2d66031817e8fef00940fd826f01bd0b8e17187f7138623bc3fe8b86967b0b8c3fb9057175d0b8e59e82e317c92cf65be8b910a562c4a56fc6030d9d2b6e048802b101129963518a398d221a3454a4a29805e04ea511ca37073e062c510c15b068928762da820f0b9d27be09289ef146628ac29488a8943316b43178618926724cc2844a178992161a4f7ca350a82149c45349df87160e34049898e93bb228429489d893970244049838c93871504293853d1191269e0c78808932326442978543163d2646465852b11e5263e18b83190069261e1f78034930713b48cd8e4b032615dc26489550b0d25e602e8fc892db136c326496b8c5e19324b3c69d12cd25964b88bb892ab03640e68f86927f1a1431286c09273469454247b18d360c441c4838b10a6062c0c78938834328645ef81a11752064c3e584850ae619fc1c58809057e00947c1916d07561ec2493c09b212517d616685f4920f0e4c8fa48ad859a193a3cec4db0ca118763e582bd0c4a26fa24fc1ff228d0e4601a83171999068672584ed0ae60604343809908f618743ce896b03420fc424f862b115a24fc3bd839116e922b64aa877b1305127e1f88687093e22b44b28391a2820e42456c927102625e20d0c4ed0a1225ac3ce861d0ae606044b689870722154c50689f3034207544838fef1159261e4f8802717e125fe8a6839f12fd25b6725898692d71e7430e8e4b09da15cc0c089df17ba2f444b681ff12d60fc4409496b89da474c5958e4b0ae6065c919850923be154c029804717663d8c0ad896b1cf639c422e8d0492d725ac4c7845d089e33fa4c7cdc90a2a39ca4b5ce6b0a2a371a3cec61d0132392c4b5879d07e2105c2098b7713e6261c51191528f3b026472584ed0ae618744b58197246614244c792250f3a302c5bb8c0913e6261c2a984db0136056c5e48da51ad214546cf498f89da142428d80991c9618744b586251816261c8e98a23204e17e457e496b8c0e2f7230ec4ed12d6263c30e493f96e627bc49f8982931f0fc45f9881313e525ae04c8e4b09da15cc0c0847b131e25b44c883f1082625ac3bd8b7692d72dcc4f7898312d62cf24c8c4ed0c39263e27684170c3925c634786a492bb013405947b98d2e1ee204cc06d0131253e0ea81a08133183404c4391906a2bf204cc0990722253c4ae8e4b130e13b42b981810d0e48143118b77127e27ca4aec391013213b42b98e4b130e2f7c4ae8afc92db2d744b8893f13bd25ae26b9152929f0e4404c84ed1c9615cc4e1894f17bd25965f8881313e1) (ReplayFast.packedGroup 6 0x3fb61328feca19f0f7c01a4a558692433c1a349bf937e14f452a5161858a191a222c4cd088943c687889f8a2bb145441c515395a20e5454f5141890e129a767cd211d96114c7674e3f9c7e33a2897c4f5032244bc89eccbd0aed44be2b88573091606447b2512b831a15ca3c0cde71a5e3af474587811c6529565288a550a66296a10ac11b0429270e34e907d0d0126464e18990a2333b14733827d1d61444e1a4811382261a0287dcebd1cba09f475450f19816099456850e1823600d285dc9b30a6626ba858c30d061e00d283ec31320f92e0e03380d51705424e4dc89e10a62273a83fc1cb02fd41f618a8034a0af13b47e2c1a90aed3afe7468d311d7e37a43c08e34864705ac7e2426f84de0c8a826c0b109553e2e33f834695072a0c5384f7f9dbe3af41dd8e328f8f0e5445c440f8f8e103a7bcc18d0aed3d5634d8e729e93042c08686809ce70c541a34e71821206aa6b4c6b71dd12e2e26c86509417135c5054b8380ca034c1d9834495d302940d54ae589ea15ca570c7290d49282e1fb85311e5523de1d090b0917b22f447b85390a3e23f245ecb8911e214b458e432386462b92137c26f0a4209bc29d88bc91ef2ca429188d6804b0af428d8d690049048690d8bc6804b0af428d812106220092475c8eb0a4214ec47e48ed8a5e23b2475c8f10a5e2e22137cae10a5e22ea012c193071e20245c5826f004922965c188ea87632eac48b852317950c8e57485231181048615e851b0646048489f88a5076226ea452c2bd06460484098851b227e04944524121857a146c09048a7914e23dc471c5370a86238a47bc8a7163a14ec46448a78a4214ac58e48a5914a229c591854311ed229e5058543114d2296295852f11a2126c4524a0b94a63fbc5054d9f9b3e148429d889c9b3f2714297889a959b25c48d28a66914f126c4534323959a39c4191412183262e2c4c1867f126e02546cf80d502412e2e0d08b8b0b3939c615e851b034233fe67f87929cd719fc2844b83970623dc28f88d09bf739ac7368dfa970714e42918b2291d72e0c475852d162d39b629c8523165139ae5c388ef0a5a2c6a6fdc8d50a3e23ea566c2bd0a360c2c0d0859d159a064c4c14df7939e276429188a099b337ec66c84571bed35a60d08b738d9a168a15ec6a9057924de0c98576857b2dcc15e893699ff1af42d142bd83421b1415e85a2926f291449b8324901b032406383b4857b0af40d0854b16e6302c0d0854b101a27e2665c48f20012f261ee844696e704c415e4adb8d9a0e7c8eb4a4186c6445215ec6a9057924e61ff832c8fab0ff43ea42bd857a24e4520412186160c6433f81930aee04845144a4186220c2c191493995b606843c9867f032639ac2bb465b8c5e196a42bcff509c918764fa81ff14810e8e7bc8e6e857b0e8c56d82bd032606843668f7710120e3c0d5801d22f20f4c2d1817b1ee6187215ec193071e215c4c181a116e61b2449c81a1032620241c788530066187415e85830b46122c0b9817b0aee19dc1a44b7383260e2c1c98b0b93f22c048b58c0c90af068406d858510ae205a56dc1a11ad21e4a1d1c3a3134d2b360c58b8a934f2f3c7ca8bae92cb0d9c1e747b18ebe1d9a1d1c7b103260e2c1d083a300491ec64b287b107520eac0124965834239c43c9402595b606840c988091f06009406f84850b06205a3eac3fb16191b5e36b8388878b18bc33541a183420f145eb87d503420f143538bc0860f3d3454c41a1934e06841838964943f16dc66541a183420c1c5f24931926200d24f7c19307151cde2978904860f1f544f785410a4e1cdc1838027024a22724f7c6a90fa91cde5668737034227bc3ea8acd0e6e068450f4acd8faa1cdc566497f86ae25fa50fc527209a287a582c5270a662712191c32314892b7e7c58125123525560a48db28e6f04c418343ff841a087401a4307860e46743ea4307860e1f541e28ba90e6e048c1ff8954944707f47b94a0d8a4e2e224aaca731eaa23c2183c7d5233a0c1a49cc19312a90c1e0c98f7713a22ea41838a731272126c51343079752064c1c7826315b60cbc18389828fab06841e28bf903421f544fc49a78cfe3d223eac1a1181606843ea880d893629123eac1a10faa2f923fbc621095d0ffe185812307fe1fda3eac80d06161f524aacf7712730d447b3480d824606840c98d530726246c7c58b008fef45341a7885314451f560c98f771ee51ee67fa84e08e731d7437546d784c63722335d1930c9e09f46e4461f85461ce230dc0f50c960aa47d546018a761484479451987fa0fec585437187fa0fec58241a186e206841e28bd686e306841b88bde897f0c444068e6c87ff00bc4d34121890e04844c743718326068434183c507fe1b1c56f86c106e23d24315867b0cfe3e0c56d838b071e20241d183a104c6214c01280df090a205c26884cd242612fa1ffc19303423d2467f867b0cfe39cc56d838b071e20247bb826310a60afc7c183ff1b3e1fdc242881709a2133430f84bf9b9210a63008be287ff064c7a4867f071e098c56d830792aa3dfa0d0c30720ae068450686c70d060f140c98f4906e21b04274867b0cfe18ac56d838b1eee0e3c4048f830746214c3fb8485102e1344266921317e628ec547851917d90dc60c98f490cfe0e2c1d18b731ce624e440b4307860e06841e281931e92))))) (q (q (q (ReplayFast.packedGroup 6 0x13409e529580a21a143439294a593015409e529587be4a52926c48f2499394e729829ca58f06dc38981848def079437b52c581de1184273901900e54a3e028928e9aa7065c6a94fcd9f9a3544961c011086d4b061c781c507112afe08a819a957329cc55c839515cd210e55f8a7d072a2baa417c01d00661092415c82b0a4214cc421482b9056149c41752bf8c4a105c2564e53803200ac95f4021a3360084047802d0052006401581371ca604ea95fc2e90451460606880cd012a02448c052bd84ca3722859c08f01261af414e4e2b99ea1f7267bce2b02ca377a661c625233d33060498091216532fe6608cf7197e09f46614cf784fe0a0467b51cd833e0772891c5070849344606891cc99eb024c04891229983330467a82831a214aee89984aaa57300cc018831aa057188c20d47ad853a0a7c3d6902aa56f00c4279925d8aee49742b852b5806a06644ef441d890a160c2b841f98c4e10740fc52b3853a4ac607c80b4a55f085c14c430186020c82956c4cb20f531be22b8c6ea55719cc72887dca553115c65b52a781de03b464a5013a0260b62952c1e504694a8e12683cca54313342c3529f84ba0f4a94ec45f08c232ba64cc2b3054a326294dc1e525330a94119529784ae307a819d03300ed4a562508426a5271bb404f4fb581de3ed2948c60f0d061a1c59e528f8d0a1a1c83048a9915207fc4854cc9872a3d0c1de826319914a36087834ca5170b249135113868e0d240e4911302b54a262bb8cdd0ae135a66b48f2aa50f09b41c75083803a420a942c0ed20154a0e02680b8a50311747664dbd882e14226c0c1c71b0106ee0db81af037636f293fc0ed24fd0bfe17f8320a4ff03c407a8cf0a4fb06dc0d78cd0859f03b415181e7007609f416982cf040149ee2c781dea3bf016c07682a30df9011602291dea4f3015428445ab89a2190a1f9c2830026002439586ed0db608b410285ab07e616fa572c10915c949de1a890c8921f2f0c4878523174108de15882369f1719dc7c546d389861b4a93ac0e300e91c060d980f30e0149ce16082788fa721b43e181ff0fa549c601d80728c870b14321520da41a05ac0b28de699a7334c0b581651bb5334e66981671a4549be0178134a4db04040a7526b9e9204d2934c1010309499e8c28270a4cb06c40b29234a4c71b341e84dab836636aa930c3db097610e292fc03900e5294e348868f14a5496e00d925aa4bb071c0cd4d6f811602246b7473583ce09f439a525b8062108a7d6c08b054609f47d6496f8ba207941194947833e00fc04f474f8e9e1bd2449c96f112607644a3508b81e6422a8b6c291051607ea087c10f22d93dc60238f70a4b3011c09d525782be0574063801b0109252e26383e50895225e44b8aef118607544a54897912e25d40e98904912f07640eb8896a157115485552558d7a0a62929d1e704c149463118298a49f160c2cd4e0b91ee382c81583cca49b12cc271524b80ae08a26fbc1170069197e351865f0b81367e6cf8df69d431a2475052499e961422923c21f248149161ac83caa4830d3c86452278b52489c2e0523f80ae360a79dc4bd096e131479d4d59854a356281ac0f52069407602d901c8e8703d416a84e30ede1d0a8f7c4c123dd48f625a851123dd48e625d83db086d3d862c681b51ec1221674583311dbd0cd61818334904b03b403a477b90ea451c4354397872e0ef2305c5fd0fc5051e305877b02c6051c01180170276222c2a791b08ef71e8c3bd888a90330c441a4477b828e156c8d8460b909e1a9c405414781ae034c2c3880b109e48e40058819028e48ec445860b110a13b489d910b1f3a0fc423d877b104948ee880884e828f202c03480650a4e222c0a3850f0a1a16346dc5239909e202c8a5883ea4170d741a24de99bd2482c6984fd9898607947ec523581d6076c7f18072a46318448d8522f8016222c308881890830db40bf480b90162102915c1fd228d216e33e86750691202e405885b0d1e202c352885aa453341c2ea8d289017184440552279b9207f41318298a4471a1c2818680a43f1a748ff50818d8e42027c0c2a91f010e760dc839ca1bb02c486e52058d9a168288dc625223534060e68d00845b039c11651718d361b141b09204a1c700cc8b8470981c61c220a1c05d028503060da80c09aa301746a84fd98baa3f643db4fb588ba00f4039478382ca3ed422b8f6d0f06004400290e29073022441c404980923e3290ec0551ef604da90dc047010919461648650a40b156435c51f580aa10828f6c26b07190f0616683c0a0433af472e8d8f20423a2a256c08f012a12b285ac091012a15da0aac15506912d760488093019a033c85a8b5ca3bf03dc05b51dd979e2d1c28f8baea3a716d41078239062607ea8e6c0cd0b0d46762908b28950707341d949bf937e2a0a31dc63b04f1465e0d5810922cd457e02a813aa2a7454c58050cf806a063c4ef4ea3a3c6197216ec29d053e0b7413c4e538356046c7294ea18612457a4eec9dd13c1394e04880349ca30244049838e9aff3a846bf8e4e9b0702548674d81839a0e2a6bdcd7b1d46360c1408e529af735ec13e82831b0135ee6bd827f1ca1460e0c88ae4856f0adc13a51818b0e15d28bcc2b704e145be72e8d8f05063af28b6c1c302b5395675b8d850506395279ac0411e69458e0e1810f02b1) (ReplayFast.packedGroup 6 0x19bc9b051358d8e44d2928c4b525d947be314918ea18f05e48634f7182de3dc28e6c0e324bd45761759250a2b700e493a512f8a1a47ba5aec02d16b935be0438d6ea1c700b4871404980c60122869c4c122b90b7631182dc8c3712e430d40e781ce456a837c54d16e537ee00d912e80f305ac03c4b5d80322d72453c8a71bf5405e7b184aa9f1b014c7c6501581ca4732791c1350272015489d47b1836e49b225ec4bd091e163c4bb87b11f7521e6018815c801f1c14396800f21a508ae02e81bd0dfd0036115800d1b1d08ae0f287b71f821b7c01f93031a5e0fcc12e8ebc801b07943db87330eb617548378eeb0e5a1cfc15981fd0456003477e84a11e463af413080f50c964c14022400d83ca1edc399875b0baa41bc7758051001a1cb439f876f0566130c1ed901f202a34bc75e80f701ea3e0480b8fd703a238ca006c1e50f6e1ccc3ad85d5010e023400688791b1e3bf47ec85f1089a3bfc8378eeb26c701441ef84a108453c8e2ea91eb1f821b7c80a800926063c8a80ac5d523d61ccc3ad877f1e470974697418981ce06221cdc2b5073536ee0e291649aaf0f1c3604d4d856640526a3c6771aad35066a08d4708b211542288d449a8336ec6a0845f08b635326a0cf2308c235023f8c7f11de54d8633a867d26494d163639344a6bf0b2c31a864ea6bb3d3c0d0535b829238228d4c68523514d6635b8e308487090c0fd53579ec63ff28f0c24123c1194632883d2a26b1a6489a4ce18d0a338219ac69702920cd288fc687223d488631382e524414d5620f842526a7014425551239d56364c13f8ec09f533014606862f181533de67b8d24887b38dc6f581651a6508be071803900e21b7c3818751010e016c0df84c10e4a14547d4801102a208bc21e43f383ca017c141803f010e1cac1f986db0daa0c0410050158986175480a4b7d824e37da144c09b051128ce366918e91c714ac471440f881e28cc58988e50a5a2df26e0c5071ba5357e02a91229abb37046ae8d5ea5734ae41f4416d829205b29a8c19310114d3e1d78edea69b388c6e781651a0d4d2e1309349858609129a3c1c507690d561aa90c8a68b0d9c9a0c32d0cf21ae2887d10f0a11462e2d391aa960b2c14299918b268214744ec53418c2226ea582d18b135e184458289cea31714c429289c4969f276430889b08e9f0104200874f013d1956239841e866f0cdc35d934723164d040d581cd058a064c1db83571f350cde16281cd03560cdc9a245198a322c641fc8b4e866f4d1c8c581ab2682042404884d10ad64c3c36691610d821a7432a8681066e3e6a4c3c12f0a0e261a9a3d1610bfa46c29a2c193076d4d0e2978806a6830b140e681ab03260eca8b0c4d122c1195650f90db008e195407e533f82ca059c6674783896a1e0a99ec1b103b9462e8c590ae80df0594037533b8ffa16ec7c2801d0269259636389649bf335946fc4dd380aa45d42124dc1812e35746e082831ba535fe04b827f1afd4ce61f48442a66f00740178136a66b04b408d8a1ea667015485053318656459a997c39515ad1cd607883bb06f21cd27f1c45f1ec33d847f192f6a65b0ac4975532b897a11f2908d303096a4842994c04d03554c9e1328a18a087410c8b083889d430dac8a1493186123a84498449d87f21272992c3e9088d4c8e2fd8564a643225c719531f8b0a44aa98ec03304ed4b5631192d4a1cf188c10c90e6a637085c93b4feb8c520a7a1a7c30924820d3c7f583cca63319347d9848f239d1ff6018801f02691fd64fa89e109b6270229ac7fd0a6a14ec2a08b7c8a6b1ff45db87fd0a6a2e1a300c601120623bc28e88fa8c031fd430088e48feb14cc3fa52a384ca10cc752520d8d9a0f3a890d1210c25283e36392a3141d1cf6155873c9b8748346e1531786224c4298ac6270b9d4c4e365918ea623445c49b8d81142d4c3e0e68586a61b1af4253504d8c524132985c4b703821de27e6c0f11f99431e02390c6a18b03cc862530980a2360a867c08f015a433a2c0c58f0b014b7601e845d25b94c1e2f19172a60b09ec16a52db85464b6a981c45725b94c060f2803b25ba0814393c7270dcd3ede01d8fb69f9b0aa437d4d51896a06c40b384550a2235440068fcc9aa3059c22a81b10a223542837c4b5089e41ba0fac1f5067e091297fc5e30c814bf60d992fc90ab0f7442a52fd8776078297dc33104613d6e0da8f5aa5f312e415a86faa5ef03ac97ac16b00e54bce3998fc10eb61b7c21c800900ed35466a88436a5e3007c04252ef8ede1382976c44f215110ee28a843aa5d703bc80e52e983920582973c3d908fd044e08881129f6f3edc03a4f5b896e3d6a972c1b3054e1de2971c08b055a1bea970c5e312954b7e1188fb72019003e0078230a5bb03bc03a52db84fa0b5239ec08b0e791b4e07a82b308ae1b4a96cc27d0ef9405e07a84b90c96139480b82d490071784401485588ce215296bc125027d4b5631091c89a8f4b546a384571e554b5622784531aa93f861968053026d2b2631182e9255d26ae57c8ac9072a2a524d2ca8f15ea0e5456249a1935626841ca89a48f8f22cc3e388c29b8738cc67481691b6530ce6388c6d092a30ca6b0c0eb1fc135766ae828104fa35826aecd5d04fe370a969c177183d4b465b78beaa59f06c42888150a59b12d42c8845509cd4aa69548cbaa597)) (q (ReplayFast.packedGroup 6 0x438a41dc00b22c920a600590289047002c857480b80163d6206fc00b01bd00d60058034900f002c7a54805828a0af23f3c3fd11891f96185836922851f465a18b0d0cb61f4459647df8246157a3e8c4db1e551f2e34480148f8318a4058829c8f674a2c32747a1944a2c4a3cfcb3d0d451e567e48b288f230da47b3475389a2161a32dcb1b0faa2cda305c319061604d2133c117028d034e09680d2828f002c49c4113a6f64dd206ac03d01d61e7a069c00b0f96445c13684f4818b101c2844067807e0a040f3809d1fb6099a032c5150ea5018e005812d21c1008e089815a801746c4308800a802f16b432d400b80ce096c033800b002e095403280631b8a33e40b28e1e802f008c00b400b801603143e8856103fa005c06a80671ece490406982b92419031600b802300c601946e14023a362002c3e887a10c161e5200bc0170fa2002c011813a801746c406a800b0fce2dcc0a3400b8262005c01187d1026a0354033800b00d30954920400b8fa2008c00b813709ee03541b180c500ce0b94059806900ca018c00587910f421f043d9884b0fca461c0a48de319aa358c01c915b01361b844118723081a37843cdc3d708011e463e887df0f2220144ed85fd0f3520163e887910a5e276c2fe88468fdb0f5c7ec47d1900a1f443f6851b24752016403883b109613ac8668804900f201c40287e7230d201e402851b025620ec7ca884a900b019406a806310811f8e1b2920c8fa30db406a479784460a7a3cac7950d45182e34591ff0c151dee39486a28c171a44346860a80cf1dec3cb87d101aa019c03187e306ae098430481fd239621ba3f1c5fd0fc51f468d2877b8f2e035440287d10ef60d5c8d187e48ef7019c03182610c1217f40fe877a900b18242fe886b10ea03541b1806700c648ac1304797a30e201406a86cd0d52146c2d147918f22150c29587968f234d0c3c8480581aa20141b18146900b2014005814700ca018c0958ff50f2120168c388071052202c0058804900f0354005836d100e2d7a414c0d5104b1b341e9481588a6390a3cad0d30f2e14843ca480f99ce36c40b48e288fb73f0436f88248f9312d421b40d58016035440a880f0f921f6a403cbb5100d205606a86110bfa1f2443a47db8bf617f440a47c9801603544b888470bfa201a06ac9db111618444ed80d50016461c1b5835f0fb6468c3e447a381623faa06ac0d50f4620fc917884f101621dc353882890ef46c403280630aa205fa427d1b100ca018c2ab817e8fc7276c3f1483fa462222c8d7884e8fff06d40ee47ed80ca2d6206ac023002e058c06a87ed09ee04ea3f6c0d523620194031883f1b861f9e2a4814681af22146f340d580c601945c18de902c6008c06b8017026e480c033934d0ffe035406987e719ee0ed490f88770baa458421e47e780ce01941c9834507261f9c1ca87ed13df0c2c4f74b83a1f201940318dc30a361f7c2bd81630046035c00b813700ca019c6a39117170543e691880d71076466442550d38a7614bc41440d7a36248c43ff80d701a601940318dc32406152440581d91b66434c42585150b0e37a2869c06500c6370c28d87df21f247fa868c5a707f616fa6dcc6990d71334666884531b713fd62b28dc29e631a041c392668fbf1a8c34786910fbd386e1b68f9a9c230afc9b34e0f81ba0eda706c6bb07a5381e1ee84690196110a4bcc08912f137e60488d669b2338d46c8819f1c351d160668cf50765180634791fc8a6b12cc24884e11fea02821cec5350c010de604490d2837306e41ce83790e8a1c3c0c34df183e60a6a6b3c68109eb13d427980349acb35946fc8d67092a381a0ddc141036206ec0df8e109baf0d941e54db58362422a241cdf51bde375c2418df09b5f12d425c84b31e6136ae25c864b09cd350e6a192c90b9d2e3e5c78be1179614745d542698aca24aa0f5c1eb055609a26d4cda9035e06dc6d74da99c1a36a26d3cda7036e06c40de8e0e9b4f369c0d781b91b69369e6d58da691db1484476505b8996122a3a9d2510ea64342383c1bd06621c1c976481f8126207a7dfc08920b52d8e0448fbe969707141c18abe960f2c1c5a583fb16c5356622b8d58a71b123c30b538b8132442a4d9c5370a6626ca9c4c51f179d4e1e2378f62a70b011c9c1c25921594e061d7898f13054dfe8d2891a9edf096469647b19ede1ec29bbc45326ed4df604582a30df54dee4c88b2d0a522352006cf071cba3bfc77a800d1d154de658289c6a6ef42a401e9032a05b21148169238a6eb264447d8b270a7e2eda40ec4ab103a129a98ac21b26294dce99c85eca6e336f433d911aa6df154489f41a5852e025c0d24fd189ba25aa3acc22d1fa21d629b6c5b126294dae9b5871aa0d3015c2e690688433082c10c8034a6d71c143d8512d87ee44b29b4cedd1d6e192c7714989849a07cc14b42ad85620ab473e483197c220c44c453678cf219cc33f882ca6cb044497453618aa23d8c22184cd2215440688091fd0d454c1634390b6a5f7046409480349f0f272c7c35015835e40521cdc1c107353f8e01e8fe2a5db0ac497d443b898210ea6a8c0f31aa14b3e0b392cea59b03cc96652b7890e4ada6b0c1b11ac1477e04591de928f03944a3527581da403281ac4b9206937ee0178dfa804b16f401242bd8b7a0af2936c549227d211625d8844a4bf) (ReplayFast.packedGroup 6 0x450c00a8127053e0bb405a50e180660ba410c862321c14abe2048874a27b13b489e8ce4a4f704bc08e89de85db188c06482ed26ce0a62929cb9d169a3ec458b5211a33a04da8c2c63d1e0d456617486231511446e3a28a6495130a6414f8f4124a516d688d92bf0b692a1e84d85a094ef2a2c5438a89002e29da88bc44707ce1422133c30b04cd3846364865c9b5703d46d54581896e16024e3c0f3138d26ce07989b28f0703ac3c14a0d8a0a28326fdc0311bf50e061c08e10941f0cf49b249878a06261a1adc35b141d431601d932c8e1300e438449318d1224c285dc4cf25fd3f861848fe0a1570404963493999ea24e2849c457242135fe1648d7e944b03c497249cb836a43122c0c1b50b01243e4e58a2491eb23d448749c7896a42aa4d9c1b524f514f629e9092802f1a4c00b4215842a4bb22e9c5d31a5d14f685d89b30a7a271a873c255104941ae02a90ac8fc327bc3f04ff39ec6129a11fc23f05b60982797c25b0f451ebe31480a90f5d3b861fc8b4c92b34b044ac4989809a011c4c482608fc30b941b181330fc207cc68292ae9d9b0a7c6edcdd105391f063e087a31ba30b6c13c47e1a286085c13091e7010a1f8406493669b9737cc6e58ddb1ba2337c15381e510423d426fbcf2b1d9a192c7974db1a21a122c06d813f23092ab682e842780aa109a410c821046523661fd83f911b11d163a2931b11f11d162f88744937f46944df4aa19bee469a511c3fb07f22ab24eac6892665062604381888e8b17f4511869d061209041a8834707263b843a29241093204ac0fe852b13a91d16184869d06a209041a3834903921d147b38ffb02de09823a2c3510d3a090418483471542033e067874495430d4410683090d3a09041a3834903920554093868920520ffc50f8db107ce202483585ec8a5714ac5504ee194460c2434e8351157709041a390970691288e2fe8a531576288a295c52b0a6e2e2255dc6010d4614ac29b812b1711288e2fe8a530d5214ac2a188fc93ab197c35186630d1e2aec4ea837b17751a4628d85a3073916962d2867d14461702330c6a30cc21a444598ff314e538d67c68f6691ef0da443a88f689e30d8c33f84f11c5b13bc0a34df7880a40e247cc6010d4908ee11d88f89b6727bc0d04d85818e445a47bc8f7005e051a534c17f1b664ba2133c36904cd21061b487e3128207244204a678ad61a0247cc26d03f523b66c288068a6723b45c2853b11f11486299852114d114ce2998a6685130b341444a678a4e299a6efc2e51eb136ce083817e9b0b09b46fb41699bbe05a46924b958d3e3d22032ce351c6235c47168e2f00ca36ca53acedd1db2377c76b8d8500ca3b8247fc40d095d14862908a74850f23fc299828695c702ac8734575832e2b8c2ba867f1b012b8e0cb857694d729ac55941a7a2b2069a535ca6b172a27241038ae2a08b06648225309838a04fa20ac415080a21d297dd2ed041a018a976c32d025a21d295ac30b1ece4ad49a38f76a56b0c2c7b390fd07114a2e0298034a4d7154489d52498106158291fc40b24770c3481c5231838e161a917c3f716d548ae0bd83cea43f032c17b520f9e9204da904c0d90045480e2788220a3ff0e7c1e551fd89ea15c28fbc0cb016546c610f9276a35f0b9441242218442083c01a4a0d821a457a3cbc6270f2d16d62d985b520710d661ac83a702ae0d1247fca0d1725224e44981d303ae23fa8cecf851e9123d647a8b810a5e23a247ac53b0a4223d28c3d04b1039461667284c92219459699d926aa22f06348e4510d89da4a2287cd01b0691026e4be89e901362daa825c0c72095438e34384ed0d0143861368298a1a70ea41d580de907f007c41f5039826640e2867d0cd0a12101c6b150cd89de358a858c587038e15da857c0a701bd41f66f281651a591cde39b8bb90a8223f239bc5270e6d3f6e2768fdaa073047c01a50298d3a09041ae81550d12049c4984155862a05527fac58324093f6e343805320ed12661cf835709313f66083834890170ffc920435386120d4c405832c9ee70c2c7b98f8d843a3ddc581c109026d1e863d08b029eb30db441249ef86160d8c8a140d383260c2c4f780d3039a260a7a5c0b103552aae5298b469543467458e4a4b95562a845254ee7875e29745508ede80b300ec02c4aa195564cbc5504aab95560e5452e4e299be634f40b28e3a9c3f461413b49b79fde26da0b6c1d50a5205b2529ca530d490b9e16d82e701bd362e70f8d879b1612442478d869b173b9c24a8d8a9c3f363477d84931dd1371e4958dc69c17334c7144aa990de0d22508caa91fe228426fcc92b221537de11d91f6931f263c5084de981f602126e2c67b0cfe4dca6ddc3f10b4a16fa4c7c1ff1371207e177898e8017002c40f4db1801637e26b3c00b1acd13d600584f49b07002c7c64219801608626b1c00b25f5339e0059380999b002c6dd4b7d80162df2179c00b05e5261e0058986943f002c50f4bb580164cd2498c00b12612e0e00590ce96bf002c9844b59801648fa4e1c00b1385289600592b493bf002c886498f801640e24b8c00b249124e60058e0a91ef002c6fb488b8016360a10ac00b0429221600588f690ef002c9044875801642c2437c00b20f90ffe00583fe90d7002c4c7484f8016277a1c8c00b0721212e005920e908f002c666483f8016))) (q (q (ReplayFast.packedGroup 6 0x94c1b1834e923b18ac48e84a88da704cc04245cb8d9a3e6a1a7c6d30d9a4a7c36986cd231e26042e58d2f1dfe184c22b834f1de9260636986cd231e04ac3f086890a0e1fc47b18981095218ac10f8fa30be2140c7b3867922e6387c7d489691a66117477749818d9a04cc059cf9b01651fc63f88e3f20ca34b2369c12b0da623ee4c0853f0a4a23ea4c0c9030a5a2eda4b4cf031df61854753496589e21424203811f0f3348ec0a346d386c604ac2b28a010ba204ac1a78ef50f3234bc8f3825904a209746c78e5d1d163af4214c1e507e64a621a7c12b0fc23d8c2f185e51dfa3c1c30a8ea901261a241a784f10d020c2c70f43798c4a43fa129c12b04a6146c62f42538d8e0d9c1bc825308521ae434c863d1e0e19466858b4488530de42fd863d02564ccc7158429168a342c594836720a637ac4b28bb31c1e3c2422485151df10de6095854b18bd094e363836704a64d1435c86990c7a0964783824904aa34bc53c8eff1d163af43698bc91de9094e129812b0bf618f49998e2b085204ac999837912c910a6278812b0fc2181c1b38f67043a083428390390bf218ac24385710952412c05943798bf6383c22483670d8e17ec1e9825d0a0e46fc328842884a72f344b2812b0fc217ec363836726660de47d7812b20a6383c22482531231174e33e83ee869f16dc2dc903884a70d3c0a48dd51bc610cc129434f948e2a44951899c84a72b1c4f5401784a622f400b896906c6174c00b85630d9a28042f8898106121a741a783a7048243e24c0d0531bce22d44c08b87029229c245ac8b511dd26064c08149131526068e88a8c92132f4477540178bf6005c4848367255e414c31e8d0b1bd6342c1b3860713de3dcc467898102922c8455292bd136126064cd866b14ad233e4678899078a233200bc017121122d68e8890c802f181c00b8f9523a22f0200bc36713de3dcc2fd92af20a622d44e289810292005a4e2c63d140a37aa45ac36713de3dcc45a498195620d9c2fd89ef17024c9c4e248e9956609944e44017802e29b245ac8b506ce17ec4f788e9264e226a484c90911a62c948cc8b1892132eb4484860723a22ef2484cbad2332181c8e889088ba70d8c2e9496992d22c9a2e9c9810ba6103c2af8e331647246c5f281d51319174e207855f0d8e1ae49a086990c7a174c6858f069303260448b8bcb23322eaa4c0c40f0abe1b1c35c93410d32174c5a249699f2a2c6a155c8fb176e07544b442538556094c5a3825313024e245d7498ba3a22efa4c0c253134d25f627d84eb179d137e13289ce84a70d9441286cd22e215649a0825310810aae15584df168e17c45d791d117f1254e26b8b7889bf0d942ae8b3d14010aae1b286c705564d1489a863d2322137c2148f071a662cbc22f84591dde2f2477c44df86ca1b1c1559345226a18f426f89531a163c1c09383651c36085c12a80b3160a0f447ba912292a7137477f85310a4a2e2226fc3650d8e4d148c88127168a0d940b189531c36085c12a82490166137a4a9c5310a4a2e1226fcf071a5e3af47458d8f056603b480990b885571b1c1b282ab1f4e4902155c2ab09be17bc4a9896123a225f226fc2ab12ea18f415583651316260478184dd12a50aae2fd9081055618f4363836506f20d942148e0f08923be4597836502f23c0c22b8d3285571b1c1b282ab06f33e9c7b342ab8d8e2cac9158e0f08920d949848d910c7a1b1c0b181271c56451470d88f71f5e02cc019803116464d2497484dd09be342c6f58e8f1c3a3be47558f0905560de271fd217089e349a595c6c724560d943639145168a049c70d80b31b224c24707844916460d945954e0f81ba3f7a6c8c6c724562ece0e68e0f261d2cae1e98d9104ba163c71f4b23a6b2385c0cf8d8c95fb28fc3ebcafd0fad2c5e19680531eb92bf63088c0a94033ea48c247d795fa048409587d714022cfc8608ba69403146c09583650d8e3e3c9a291911082068e0d18b23162e147459541a38346280428f8bb28347068c5c647d78fae2fee5d38f95178d2fbe4408bc68faf04ac5d287d697a334bc2298ef48faf0d9489b8679024e4d1436381631c363a8412a824904b208340598ebd07a23a2c6978d8f20461f5c7544ba59682181c1b286c70bf615641e982c917a22fec5f790d117492f468948bb3171a22045e8412195fa39ac090851b18be2292735cafd1776302a6afc0551abe00c409b45cb8b961724604ce6b06592eee6048bbb16814cce34d830924821b1c1b3834f074e092487c506ba1360fba5ddc3670d8e2eec5ef865189ba1942111d201044641aa4f7c2e513de085c4c490aca65f13e433285be97771b1c1b38bbb268a1ae434c8c5f0ba62d0262fc3670d8e1ae433b93451f1e14248c785cd1c561f841069039080e18aa2e9c053026e00c42238ef50c0e096421285d29777152c95783670d8e0f4c1e782551ece0ae615c81cd0b412d965b28bbb18be2cca957c367248244f6184869b1fc2041c73d508da11a33ca176c4ed227a0f7c2bb4191832200d216ec2ed016a0b728dcd1b9044648041968127255d14868d28520a65b28e435245218a421aa297fc55d1d154b962df866509f90a76049808f0539394e3118093011e394c14d52c186d24b023c8c21f0f214b1e179865ca19b189495f84171b7a287486652c18d12188c3f2821705d2) (ReplayFast.packedGroup 6 0x490471582f91ece0b7c17782e5125e04c497685fd20a6158452b894b08ce10fc06f8dc31b0a129c35e83cf0726228c48a837b1171295e00b892f02620d8c1969241061a18441ce856105be17f41228a478c7a0032497c0170c2224ba51bc5fd002d24be1b18f67065a49041269053125e04cc2b08dc3073a158433f88b301ae2d2c5d98572925f0d8c19692411c56005c856841510ea1824172892f20a63d9c33e867f146e0f3c5a58bb319c928de2fe82c90d7a18f4284851b08d612bc1f7847b14ca3ea451b8fb317ea2f543ce8b6a946f2f1c54b9075122519ae3358bf8946720b414b49eb82f202124dec651224626ea1b8c3711625266e1fc83fb137925961fc83fb169124762f382609203129c35e8629123a0f4a46fc347048f091c1e548db9bca3b741988e8891a74d241e54661970a1982129c2531b45210642088d308be118476548d39a42116c68e48419082348a464c50724390ede78e845d1e2102ce1db80b308a6117478a43b79e1e34d422b8f0a86cf117422b8ec880d300c4212401786c601a400b8123025a021406480c705de0f2c12c8365a4823d9c1db4069802e0d94464806902460d9c098855f21ce0d9c9068825231a1b1c92092ed1ece0cb433f867d0f26401c0d584a5094617ec83585a080d323241b388d3104a01a400b812d1192234c1b390e706ce48344128f670f26453c80381aa91a7005c09183650262157a464c365002e048c098856286cb0d945d29344916b38246fe8cde86cb0d9400b8363119222d42e6840919864bb245ac8c9002e048c1b18a410c2623448298e2b12ca048c5558dc314e222d448948cb948e27c2464c01702460d8c5b9811306ca015452087dd026217347bd8421248205741ee88cb11a6231c7ca88c891a706741dc8ac702423554704803b00de3922465c365002e04c409192411ef605746e147dd8262107a2d9cd231da6115c76843cd9ad64cfc6bc427584ea23521b2c8cb2362232c00b83631c5608542d983650d7a087c2e743659196234c465801706c648047158215003e00cc0988b73167a16f41b2821f0be244941e687dd229e09346978eff1cba3aa46c78e8b05024c021b2c01706c604c45b9836491a718948c74275964e296c41f935a83f71a2408d812d064e4ce44f580dd04ea07ea3e8ca530fa1232e00b81310246229c520861306c6234453c8aaa907f2d0c58684db1659005e1b1801688474c1421147e1a3d608cc1528ed48cb3234c46284db1195051e2779038816734dc2278d3a802f005c09580b30da6030c08f865900660c340a34659802e04ac05986d3018e0bbc06183cb019240e432c83b70faf09647b34659802e04ac05986d305de030c27885cb164a1594284840b14821a24184883f0c2516d651b839f069f043c1a2425388c2115c6d0412191be240426c88da8167005c3f082530d9a1f5c920832d1c560c3451990390166101c91f8afd0c5502ce12987d71466266c130865905be048485182530fc21f5c00b8133065a266c13081211ec628cc32c86cd016619fc284854b0cfa19e42f686130b6a1fc43288b0f1dde364c24a8f028243266c3eb826105be094c00b832d1466196436687e1026602cc33f85090a364904715830d20723d9c13b867d02560ee41f7891d217617c41a786a902410d3e25489691b0e2c3c3bd834e9337094c366824d07a524e65958d068d6b33644cd86b491f719dc33d8249222523461208a568fbb09cc13b80c901b2037449c47d7a1ce094a1fac7f115550a4614883d284a7094c98986cb07e9094e00b8253065a0c349208f670fba40e43eb83df22191f5e12987d71812005a35ac6b519b5094e52088fb04a62ef2467c8cf11a123ee3a287d717a22d1c00b812b0fae2f440898745069d044e47d81128fc3005c09587e08faf005c095856504a71a8400b83b904a61f5a46fc4d709ba237a5e8c6c71b7123ee4c888fa869f0ee41a787d6977b087c3094bbba5d640740718d8c976f35045554ba584aa2c925c2cb851a1a117c74b4b8588c2116c6844b819e7e2de45d58a0b17c11c9e3938f5096573a1422b8e88964b0d9c4c54afd85e217dc1e64ac79a0639e422b8e74914b01542124841a5023b4a00bca41002d19866878e9908ba3a7a1b2cb3d14f1068e6878e9d08ae3a7a00bc1a3002e0d8c9c241a3802e0d940d1825d10490c1e5d383f716e9005e00b8afd24820c1c4528661060e005c4528bba860f2bf492081a31082146c59285f114ca2b1a0d1cafd2482005c0d18b2b268a0c1a3cbc6270f2d2cae00b8ba50ab92c965388ac695fb0ee418e8017043e2bf2330c66118150c1e1838bfa963329a41e74afd94e22bf2563c31d002e0ee457e4a918062007c09b4017802e1a8454888a714e21d149238a649567179499c4a9195220d9400b86a1156643243a2825d14723d643cf4ab384b22a42558c62508124492548c01706ca2a448648ab11082146c88d4ab186ca43243508b3d22012a963448cf50616359a548c21f002e29c635087450c25005e1dc801694db1a748184a5786121a741a383a706121a7487c4a47939e47444f34797824e3d9c34491b90f2e0a6405a80c9105927be2f289eb87d23d9499c49c99a3a113c68f48cf919e234a4e2c0eb03c1266e22e84531c010f369a583cc93171b1c1e949819aee115c6ba434f802e)) (q (ReplayFast.packedGroup 6 0x181c6af886d0c1a21b42fd90530c0e018c1d7884d149633dc467484d8d5a21b436285fb1099234e4688cf7121a3ef447848d1934a26ac2d385bf1f620fec5118a5f072a2b6245cd15311633ea4771486d87ea158a300c6a922a5150e8a986010a861a8a3f7c6c526811e6678e8d3d08ae3c5a1fac3f5023e1fbc284879910f248fc88247ef8cfe38b23ccc4070f310fd635685070266152c3f7821f065a21d488683e507e9213654387f08fdf1ab4829854b00c61fbc0fe88f9075e302c3f491931349202e2f2869e8fdf1ab42a58aab0a0e04cc196880b10e91fa667b891a8d5b018c35680c319ea033c90d87a5a3121e9467b87e90fdd1ab603186ad2286085c33c830d06162134856804d116221b435c89890d7a376a458c55f109b1ab48a1867f06160c3481c884d107a21ee062887992564432426c6ad22860c3481c82170cfe0c2c33c877b00c60c3c283815d0b4a202e3f883e522191ab6356880b061638d2405c6ad10164e14426486d85c64c82426c063075e414c6e187c7081e225c71d480b8d5a157a3f1c28113351ab603188f90d5a202c1858f671eee4ad415c818101921b4c3f1860d1b8622544818835118120ae3f88b469017047c03186ad10161834426882b02ba29c2426c6ad1016213490d80c7027e412c672482b91f222dc45883031055213608f8063065a0be4306882b1b86458c85e8ce4905723e43e388a1116e0dec489480b8d5a1f8e30685648d5b018c34487e306163d9c95a820d043e087481c80d901ba201c35680c50b0e37e2356c80b1326121c31590ff0d5a1b3a405c58722151f8e40582591016083481c87e30062083410e880710551f8e031880b043e083410e884d0b4a1a24283886d10f2184c35686c10c561fc43f191f7089121e634c856490db141c405832900c6083442685a520721a241f487f0909b21e481c480b865a047c099867f061a202c415483d8cfe48fc284482b8a12222c88643c18f8e23e44508895122e240c46081d70781202e196880b243619fc06390d7018e2402405c06320a6202c2d2c3af0b49202e1968507061a202c130882b048a037422487f0905724743f8480b80c6141c3f893230892037490f43b7876e34f23f1c4a922661fc23bdc6892436479c07d80c9146516965258cf711ad112e12c8d4086cb2d1c59d892314b90d8e06c80c705ed0ae68b1906d07150a468c9914717f9069e225847880c7005c1b180630106069c2ab87e3104a05fc16f81c904aa0d920d3c36305723d9c3bd8a41034e0ae46d9806306c6005c67a82671ece0a443c88611025628dc7b381fd1015069e03182b90f22049c67a8267025600cc35087450d3e2a9488d85a5034d202e7d4864f10162f544b68b688c9f301c8c98bf48523121c14842b980c6193c091931b024e49dc10681170e5228dc00b8611057204ac0fe92470c1e20aa394d2b7230200d215cc0630c9e49dc0fe80170c22048c923812b024e1d1439486a30572069c47b92b71015193e32782e5042e20f2327ca3700c6290400b8e2b0c12049c47b8123256e04ac308864f03fa4cb4415cc0d1f5220aa327ca3700c6290400b812b0c2220f4164864f050e299241eca371c56018c09388f70066005c041836304c24d246eb482b8c9a202c3fa8ac317d64c9c5f8480ba326171468a914707fa2e72327cc0d1f52193a3bdc39f11bd0f4e0418a6907a50a46201829087a70c2c1c5915702fd0ae6415883d10ba1474426406386c6018c36682b907a513c62fe932c887f24544fc42b984aa018c1b192771ece1b3490682b91049018e00b860f00c5091e6058b7b175e345c5fc4063917221b403180d1261e46d2031c8b900c6091c08d813106c6234400b86110ac20e7443683a7042e0e9410f880b087e13c400b824706c6018c468861102620e743bd443f88061cdc4a5843f215e12a2436c36311bd1cde12c847889e3296c7d489f90cd62fea123c8b900c6091c1b18329162e3f84084810d09e21a2e1d3890089e30d8c57e88b8848f13c4031839f11720d8c12385b489e30d8c03188b90652005c34488d309e223ec7ce44f1802e234c308811f06c6018c46888b9043a087c10684f10cee1a2c28483f1080a00d443d8737238e21b2345c063023e22e410b84f10d16005c3088b2289e30d8c27848d3823e018c469919b256e202a278c4f11171234e00b854f0a36047c45c821711a61a2c591c6a314ad2bf6124834491bf09541e548d391720d8c03184f18652237c1d38f5280c7005c30788b91c560ca410e820d09e2018c27a931080c722e4715820d09e2018c51b88d3065208741b1868909ea0f2c5928bb30d3e264c2b84a978c5e2fb2480cda50ae513c671588b90652083410f821d0d1213c409b8a3712021a7c7c28d6685234c3414884a894e309646e149018c22005a278ce2b1172083400b84f1207210142848a371c5622e410683632072005c2028329043e085c10e854f0d3e29c487183ed1202295a538ca370a36299252bca5713f1296e5bc8bf51802462c5d54a57931a2c8c8ea8b7a925f0ff45d549159f52448a469c2551173005c307801711a604c41b18611073a158445c85fd04a211bc52348d3802e0d8c19692411c5622e403e867f215a105423b85089173005c307801706c60cb4920830d117209842fe88d29173005c1b1832d0c22) (q (ReplayFast.packedGroup 6 0x848a1830d024e234c03d42dd934a2ae408b8fbc80f7008400a82170256450c186827b00c60ebc0938163063a23e416e915300f61134041830700ef3ea431e8e691a7e00ec03b86e10db608047a881e71d2a3d0475943078042018c1d78015042e04ac47c9143061a049c16e91530bfa01ee20f8aab00f602e643d88b1173101ee7878f3f106238e200ac0b90c1a180c05c807b0d12005418340b98042018c093872911f202e4303821f1562454c19688f705f221fc3f5837b0f8502e6010807b0256018c05c87e30ab21fbc30881fd0b8a1fa45988b33154e26d49938b348fd329dc57a8bf3158a081c4f445c5a32617142e08b4107f6169c5ce47e380c60c0e47c8fa913f230344568b00817317ec031802111f2454c2fe8303025623e48a98aab017207f42d2d19317de2e9a05cc32d05f202e42d2472980c60ebc3948607043e0cb418688f904ee454c2f8880a8f4b3ea43f4472980f60c1c36284f18d122c7a183c307092f2fe48d28a8e860f008403d812b060e125c27887ef0c2207f429bd1930b8a255c92944f191f2302c5d7924316f5125e010812b00c617ec2fe88f922a62aac43d9131065a0be497285a4860f008403d812b0a36155c2ac8aab11f221ec8e784f0822f454c29b8acc81730fec972409b89ba193454b8bf280f70084183861100f6026c106821d11a5026e18380210c2201ec1968117024e0c34394407b860e181c03d8063075e107c05c81fd013618342fd863d0f7e125c5fb8bd714d62dac50584db0ca23c7a24bc49723262d0224bc5c1228e16a45ec9253225a2db204dc3070c1a0c1c28d80b9009e07f4303807b00c60ebc3f187a50c7a125c5fb8a6b17da2d94317809b1b35125e31e87e3083e0ebc24b865116823c7c78985a9271a2c3a3f1ca4b134a125e2e085a90b8a3ef477040b9860e181c03d841f00c60ebc0108689065a049c33f82f90cf202e470f860d11a217ec3df88e9092e2fdc5eb84dd1cca3c746cb8eaf05022c1224bc7e3092e237c9bc9253175a0dec7e88ab491d318f432889bb1cd23acc1408d9a91bf1f8c298849797c6259424b8d95238e3c3c8e7849116d91f8e7338d991d621f8c78848d1860e183441ec6070d121ac458f47bf91a2292a3d2c5fb060d197e2e2914716e1125e24b8965238e2d6a183c0210f7e083410e88d3060d13c69168ba686072b0c5468bf10606197a183c7bf00f60c1c10f81fd09e217f43cfcbf90b8a451c5b744f189e20c1e3df821d041a008446987bf041a09dc3cf806322a601ec10f8aab075e107c3d28b3d1e220c1c758479f907a17dc51c807b0f3d20f603187bf043e2aac03d821d041a0ebc01088f922a6303413b883d11a7045c394483d883e3cfc7878eaf060f0c1c43d88b111d11efe3df860f0f7e018c1d788f922a60cb418682770bfa202e7d4863d0fd343c475947bf8f7e0cb418682f90042049c08b806300f60ebc4058603155620f48a982770b4a1ca420f80b9116239846ca8f110fd23ab2458c3f707f62da243dc3f907f62d4241ec5f7147226fc351480b8f7e0cb41868021024e045c03d88f9101509963e182650fd5202e0319153075e2aac60682770e5202e479f8e651e3a365c75787e9850214f23dfc32d00f6146c17c910100c6454c4be85a48f4b01ec2ae465f95860dec4f345a58b4a273a137cf3f107d01ee095802180f600841858f6722863e32010c0210c22202c010807b0c2209bc10b90ad00fa018c3d2426f8042183c031807b0f7e07f410f865f11f2269c6cf826f22d60ec232fc9a522a623ac32f47d78c7a22c20b4c1691dbd1efe4058063004201ec856807d0f4b0ebc829886d19ed19ae0ea81d315d910161ce8ede8447201c550407b8042183c03d82590cd601ec106802100c6088c67a84048d5b036495a42238446101681c8405227519ae010854f00f6085c10f80210bfa23e46058fa9181a19ac4fc441588ea142203dc021065a01ec20a8475227510560318f670446105489d4223875e1e9203dc0210a9e414c0318f67075e23e48a984770fd10086010921b00f64e0c010921b044601ec0618259065a3d9c33f883d10f621d2111c021243601ec11193828ca71944771422380421f5c1114601953605245e542238042486c8f380c901f61a241119143042e19fc33c8a328447008411182590659088e010921b018e04fc35692570a96018c40691e7019203ec344867f0cf2499c6b78223223e23e48a983291b4e3b743298e551d6e3b8c3df861a8447008490d867f00c620348f38689018601ec43a86ad24ae152c07d8329044617c447c90db1171088e95b822307ca4a22111c5070a96146c40682230b322c7a111c6011caa29d2010c6ad044633fc010830b1ece087435682230a9604dc08491431eed22f63f888d68447088c405c8f91235088e010822306160ae46e142238ac62aac01085070fe233d47b3820d20720c2c344880b07d1008601082228a87150c3e343f58d8a1ae2111c22307ea018c1d788bd0c0e180c2f888f90c7a454c7d488a71e4122f61fa8a9100c6088c45288d30bf6111c46f88bd269d237e52588bd1211234e03183f504460ebc467c8a711f2454c76f484d9e363ac430a8f208b4b2e9c1bd8ab684470fd442682230a36018c1d786ad0ac61b142fd905323de234c2d2486d91f2454a426c3f510da) (ReplayFast.packedGroup 6 0x454c7d48f2102460e72104c01500f6045c1ee8131072a018c1d783e70412181c17c87bf0496048c10b91430cf21dec30381310abe2ce41db8b9b0a722432125c063002a045c1f383dd026201ec1ca82090c0e0be409187bf075e085c8a186790ef609ec019837b26821af45448ecd049a0a2c32983dd075e092c33081e707f6474475691c70ef90dee3df83af0a36194c1d7824b1f7a079a17cc015022e0a241ee8131072a0f9c019827707a6018c1d7801500f6082430381310f7e0be40fe82590a6e2ce45eb8a6b0a620eda17cc3af02620cb409182f908820dec5fb8bd709ba3c742988a6a88830ebc7e288e886f70dec7898f0f1e223c3475681210a7e185429c8b8c87a7005403d811702620e5441e820886f70fec51183f913360dec5a6439587ba018c1d784410bf62cf42ae8aab11f2454c5c08f1c82b32ae442187c70a460e5208bc06311f201ec1d781170c2217f445c411780f600540ac82090c0e1f7400a807b02b208243038117026213c419683d303fa09646a084fa89e319fc2e9420980c623e41d791531f5204c4091856705c63c820acc5fb0b6e17c4278411782b2184408b42038406001c104411780f605642fd801507be04c41f58063075e045c8a18217024619e43bd840f0abe350452586511e41045e03d81590bf6181c00a83df026211ec0198063075e09dc1e985130b4a048c2029053022d16961d78651163a2ce47d98f1307fa2c22289c0150262018c4d08a4b1a82097412c8045080a35ea27dc5c5167105661ef83ed002a01ec0ac806311f2454c09883af0bfa3ea40918561073a3c820acc06311f2454c1d781591f523c6478f8f13089e20fa278c7dd02b11016091840e87a7005409887df0029056609885f1155605642f6812304a2159c6a041598cf20cb42ae815880f7005403d830da31a4bea0b4c217024605a203dc01500f60f9c1e98289812a0f9497d407b80f60a24310830c85130a2403183af11f2454c00a8123002a04c42b08404861b195c8c7407b80f6183418643d38ae215dc2689230872b2ae47be884286cb2b04577839515090c3603d82898bf618f2133c0c9019619120acc7dd04cd01ee00a812302b2450c10b830d00f62b2431d81698c1e456203dc159228619e433f821706ca005403d82890ef501ee0318131073a05a414483af1dce107c3cc85f100f505a623c8bb682b3018c00a8365075e05a409886890c1e180c171841f15563504133921b065a0324063811b0cfe19e49338159022d0aee15d82f682d30a241e940d781ae05a445943d380c600541b2813105c63b9c1e990db24350f4e03183af10da1e621b2c01502621582144c5fd0c79099e39b844b1555049e00f8033012a359a08bc0631a82479c12e825104b23dfc06b8d7b133100866c08586802b005467a802104ce00c40938161022e3d9c12c817e83cf2eb45028ba8822f045c00a80211ece07f43c8812b0aae156447c8bf90b4a2d1a08bc117002a33d401082670fca018c09384f30ae2161c06e92b4824f005401087e500c61ab208bc117002a33d4010848704cd045e010801503ce045c2ab83d2822f079c08b801506161a2467a802104ce0fa42f281270d3e1b149278448824f156434f41178042045c30680150f2204ac7b385f704b2107c3904117804200543c8812b083e079c7b381fd04b2045c2ac85fb0a25045e00a8f6704b200843c8812b083e1f9409381fd19ea099c01880330616018c344861306ca045c52989b912a22c3456a828916850d9628d841f09e21fc452984fa83cf079c30681e70c1e005467a802104ce0c2c0f385f70f2204ac7b3868904b20d9434f83e886cb0d9420f855d1a811c863f8836489f72cdc3ea84fe89e3107c3f88b1b1e9a29420f3c021002a079c27880630c223d9c3c88cf504ce0c2c344825909f60fa4357844901b6250227dc12b083e3d9c0fe84fb0a27350458e85130cca13f459c914707fa2c1a289c5c1167113ee0958f6703fa146c20f85130fe213ec33284eb0b822c82289c41f0fe21e84569894d204e2c4a278c063004200543c887e5061f1b3c27841e78bf617f400a8cf50042099c3c88127006200cc7b3812b06161a2420f855d167a01dc08bc25913de350203bc41f0fa10056010801500ee049c10b91b90c4e0c1c8a1830d0cf219fc6e8879680f7454c525811714c901de0108015042e450c186812700ee079c469807a847f0fec4d291c7135501ee0108015042e01dc8a1830d024e01ec9a086bd060e09e406480d901ba21f43d6407b80c6008400a82170256450c03b860d03ce184409385fb00f6107c187867f075e146c0bc81730a2602cc11f881b07aa23da289cf6324b9092e69f8f1308ba3c7a11fc63d016619447348d3f1e3e3c646fa803b0f42424c28984fa83cf15643f7407b934a2ae452590d1135501de0108015042e01dc8f7812721664adc47b407780f6005401092c1002a085c13d8063075e00840b1831d03ce113404188f922a617f403b41e780f60054010812b00c60ebc20f8aab05ba23e405c861322860c3433c867f042e049c0b18689063a174411f81e71cc108fe3f1823f0e5228ca11fc6bd047e05e42d141e784f60b6c95882791b2a3ab401f81e704021c8436d8fc10dc21e3c85c8e91049634d23f1c29f0e5333b448e80b2860f4acc14c407b802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c0a340e781ce0054031836b06d20c9c2b1850720a6045c1d78aab11f2454c0d185df0bca488a08bc01506d2039c031836b0ac6414c283811f02660c9c67a8a1f2446179447c81171555068e0ca8ded19ae114c6f741179236068c08b898d03a62c020d1c8f9032b2f3c129891a828f110c266859c81cf018c0a3801506d60da403b8257049e0c9c12d80e715560ebc099811f0d1223e48a98209143e44ec28286810bca08cc3cc414780c600541b5836900ee096c12b824f01ce0c9c0ca8147210644ea0a3c8f90266047c67a85d10d120c740a3807b13de200c0d18aaa84a7052454f41a38466094c0d18ac70b66470487481e50fc209ec406872b0e5a1e6436d873f1ea23f3c67942538466094a11fc3cd1c420a0c705419580c600541b5836900ee096c12b824f064e039c47c8133023e33d42e88689063a065401981e3227614141c888030bca2d1c24685890466068c1298ac70b664d8c3f0927f0e561ccc3af876f047e3ccc4228f38847f36bc272864b1ab6356479b4233923614b45e74195828e031481c40e781ce2aac16388a70571039e99b83270d1208fc555823301720b1c33088411a820a942ef85e30bca48949078681009a13a4073830f121623bc0ca88e081cf3cac7378d9d1bee039c794423395560b1c119439591960b7413a83a2861f14e45d742dd9c420f34705828313f109d648583fb11dd08ce6a085df0bca08cc90786bd0c5201342cd88090ada12a211fca5311c61aa2119cff31a8101de00a836b00ee184a100c65f17f101de00a825f002a0dac03186cf06d21a2412d8257049e01dc7a786cf0d12174413a820126ba4cdc18586cf26ba0b1c54882e30ace23e44048b03009a08cc11f83ad1af6232c4dc423f871236647498ec51cce09cc1f981e5047e1f82119c80907262aac1c4827301ba3504254856f1ed5080617185670d9e0c741d78aab040206748c788f922a63a4c7628e671a7a1c246cc84a5076d08061d782dd1d263b1471d8e671a7a0a940f2803b04661cac7e083f30db61b7c6cc8201250a09ec0b28fa502be37ca13ac1310ba21b3c344831d04ea33d418590ff023e04cc47c8565022644ec1f88505094a211c40185e504a62cfc8e78b3684eb1b3c8f78565075e23e41e091530226414c7144077802a0dac1b4827505c6159c20f80770d522e0405c8f2a85730ebc16e83b684eb04c4187801504ae047c127825b0ba20dac03186cf06d21a2418e839519ea0c2c15c813311f223b450f88030aca044c34082750bca094c43e86c101920a3c4ac439584f6047c2e8831d075e2aac2a18565022605746e58d3d1e3a38ec0b28120861f0054031836b061d094e56385b3034607943f0872b0db6094c01f904e84a7094c6674329965e2c7459c8795161d0c3646387e711990b1e54888a48513012c042420791f227e447c8c0b15a22c041038a9e80f704cc4b84059a0fe250200ac01500f60164091860d026244743078562849746d427a857282b3037c12a80fc80b301641858f67041a00548a19350822f33446db4059802a0c3403188f900b218448a983af022e1f5a02cc063022e100c303807b002a048c098815909e60a24018931f02c200cc1d780592286085c1258679083e1dec67b88bc85130a2417c405980c6045c201860700f61a2436286c1002a048c0988159006213cc98f816107aa00cc31e83af0b1209dc315848d090e10742bb84490352016412e921b01c23b746d78edb08fa1d743b293691ebd016622486070c5600b431e8589033a33dc02c832d04aa092416380fd01bd0166246863d065223a402c8e651cc6115c67d4059872a01646898d3919d634ec66382af0c2a03cc82f405980b203ac0718d7280b300ec03886df0dc21d743768483013e01644c04403822e18f403188f907a70ebc45c41599572269452583fb02b10dee23b85a2822f005408b830b1ece450c1069350847f037432189d6822f00540918116841323e4447416991f22a7a08bc0150bfa17ec0318131075e158c467407b802a01ec18591430341026e06e91e480f70054186809b0c1a17dc30188f900f60fc406bc20917f101ee04d823f0c420054019811700c601ec307827711f2035c301860d155617dc1d7813117f20dec5d783fb094e0f9478580b302d217541288e9086f73c4c75983fb06f508fe00a809b0c1e180c3068aab0bee08fa1cacf191e3e115c69f423f91f204c45fc887b0413471c0b4d1cf17f9045e2fb816881af018c306886c8137045c10480d70806102404d807b022e005406b8209080604c411f8063075e3b8c32881e7080a3ef206bc23f022e0054019807b04964c74104806311f20ebc06b86110f490dee5d384df156d026e5fb8bd701362ce206bc0d707ce0054144820905f3426c2b840d780c60ebc00a8131047e00c417c84f1065a048c12c824902ba157c20780d685f3121c08b423f80c6005447c91530c22292c30389a5041204c411f8ab88497085c3e04209822e17c400a806300f623e41d785fb0bfa2aac8a9820905120f7486e8131167a157498e8bf9109a3c441fd8ba68413018c00a807b022e23e42fd91530bfa2aac36783af0d12082409883df1e9e4c746068b3d0aba213478e84dd17b908262db801f005a00cc24384f507dd045e00a8117026201ec03183af072a0824308846b11f2) (ReplayFast.packedGroup 6 0xcb41089038809f013c53d86931525013e34a86971785009601285410a4e2272012c89f0a5e274a00ac063002a013c67a830b004a0d44120896324ee041c106821d047e24c2027c0d3002a018c344804f004a0c2434e824112c629b40ab80cf076640a406e82c50329013e0698015004a0c2434e8aba802b013c1b58015004a0c2434d812306aa046c1194015804a047c095807b009e1a6c308830906d6181c00a80630d1243241a48347041a05cc0678b7d13aa45544c9930c8257009408f8147009d047e027869b06120dac08f812b14aa09241aa41478d360dac03d839082673b3c1b389c8826310cc46a404f842e07ec0fe821f05222fe200fc0c301090056027801f01a6085c00a83092362048c93b811b03fa1e7c34d823280f7092493b404f8262007e03d804f003e034c7b3830b22863ddc10e8b0319ea06641ff8015043e07f410b8689048e1a6c3088aad07d209d2027c01f01a63d9c18591431eee087403d8cf503320ffc00a82b9041a13d4027821f0266183c20f82c68267085c069801f1ece01ec00a81a3043e018c18591431eee08745818cf50572013c0fe8fa90c26020c0998389075243642c181588267098c09992d10c9e451c0a3407b81a6007c7b3830b2286087c00a82b9042e018c095901b040201ec306860f05ba09a42b28dc32216412c369407b80c6007c0698f6719ea0c2c8a18015043e083431590ff0d9e1a6c358807a8403034c00f8f670616450c67a821f043a08340fe821704460b8c306820085c718ac3c9861284eb0da42258328834745c489e413385e62da44bd8a3113cd007e0998611042e034c00a83090d12007c17181fb03fa087c3cf401f842e04cc0fd860903fa1e7c09986770346007c01990b5042e034c00a931b02560c3a0d1d289091632f406d813f0ae504ce069801502661a6c30383090d120b8c0fd820d043a48448b8918109ea068c6b341338266085c0698015025646c4193423f89ea033c7c54133842e04cc4538563072a107c1a78a91088e3c9427f8b87174210cc58d413380c6034c00a8217047e047c099839510f207ec124850709da09d4064808510550e5606991b100290e4600a8309162e0d221b4c1731cf50d3e05c865a864f07ec0fe879e861f088c52b4303925e2de2179c5c30cca169c27e8ba085c736c44c9910c85bb230445088e1112a249c481412182421962167c03b26050b1e7bb806d213615b42c183ef05e619d425f825901fa434a15ec34f07150ae61d58d5284eb094c51083450396437c6724253a2ee2a0c2b9407b823e04cc344803520ba01ea119c24914a9085e3a28ae083f749dc01241a3a46e4a220cac5fd1b89045e4c886a881a70d4401240b583b2074c4b94025802a0dac05a88f9004a068c0698263159243c2069cad11e862a7a05ac0250c06045c0318cf501a6045c10b80250c460ba414f804d03f606543e580b523c638420cac117042e009431182e9053e025c47c801506d606543078497168e2f945bd84d70939065608b823319ea065481c8407004a188c8a04195822e085c012862305d20a7c026823303f600541b4836b0d122a4409b85bb1729045e0128603022e04c401281170d12068400a836b092e20141b4860f114d04b69178b38822f07ec031801506d20c2c096802506d61a24307860311f2045c36487cb2506094c2d185030a0e1a7c588806d0ada0652129c6c906161a245489337101216ec34f856314ce166a08bc01506d6018c1b4802503f6183c301825b04ae097c344811709da23e4185869f0aca2fe43408dbb227508fe899909b2215045e47c830b025a0b1c99b82e30ace2024581804d072a0b7408b8898841323043358948820b0414432845d1029081e31088fe832b06546b28b7a83f717dc0124117874608fc13a88d4804b00541b588f9181a018c00a836b11f2045c012821f040e189c0fd4117834623e400a836b022e3ea46028c0b115a27e41048263143108ee1318618846709b410441a380c623e400a836b1601045e2f88025802a0dac47c8c0d022e018c47c801506d63ea411983af22a618f401281a3042e39a413d844d063a08ec12d824f04be3b1c74a8d3f05a200ec393807484770dac031831d15f62bcc6e4825b04be3b1c1678d3e834723e40d1423380c600541b581170606082413188f91f52302c6e48bf88413085c185806312b20e3c06482db20a20a5c0d4887c83f72b445808cc9153d068e8a98b0a828f279c4568af2825b458c4c181c90715045e2fe802481cf4c7c06f40b38a660ec2012c01506d60094309407781ba0912012c01504be009410b807701ce00540988f2f083d009603b80e7002a0da41b5806304b6095c34483270262229420f83e107be200c2b188a720a623e401283af263a454c426911913e1009647c8025022e242a03bc0e700c6005403b88f9042e09ec09885d106d60c7412d824f0f4602cc1d78aab22a602e469a8e611d223b0c7a881e5054a2082059c01501ce01dc10b825b0f4623e41b5811b025a0c9c09883690d1233d45da823b0ac627bc6a08b37167e2c6c9218b0c80ef039c00a806306d604c403b8369049e02ca08bc2bd1c162fd457982cd13cd02ce193832b11f21a2408b83af155608248a98bb5016617940fd411791f2045c0a38d41168d051e47c851b057a2fe208bc5e507d2)) (q (ReplayFast.packedGroup 6 0x38640c18de6832313b40c881a10482184c99d895a832309043098249049a094411e823904e2064416f862b04160adc89d420b832a0bb46e081a91b86082a16fc2410c2618ac43c82b78d6243fa107c7fd088d082e09088a31d7635fc6c6419184720904309869b0d0e06440978201006a101c1e64201862a0bd20c8c23d047209c412086130d36093412886870ffa111c2dd863d0d0221bc20c804d0fe226f209fc06f0c1201bc100806f0322181c186835700de064409f85cb2435064630383570aca044c2f88603140104fe1ab806f064e04fc303844b0b6a17c430182df080a4a0c0c8820f04aa09dc105419186ae17c430182df2506181c2da8261056e0642193c06f0c1209040378607064e158c453860315c20d5c120860714010c9e193824115c10c9e0378357027e0b7c193806e832318f47d48eab1cbe06446c9432786ae04fc22581fb1c0a181c1208603049a1014941820b8c7a10fa09fc60706ae159408984030c0609bc77f406f86ae0e9403740cf87e61e22053c6cd041901be1ab806f014e49640868107021209443458344814f0d5c067806f0d0e029c11b812b88ee1052053c25100df033c2fe80cf0c220d5c1dc832f0416029c1ce85611a5e04e40ce812b074e406c719806f1bcd04ae09c8345021e0c9a053c12b019e082c1ab85b507320f1c17282f1074e04fc87f901b014e18aa1ccc357032a0d12105c24d025507ce45488a08257033c3088357065e04ac1d381f304160e742b083988417033c308835703e604ac1cf83a72036216c09f83ab014e060431b8ae10c1e098448d8dc308e211ac1f482911b16082c20443e9a55a3ea421e42378cee0fa20f9c12b073e033c308835707720cbc79381f3073a15846978de7027206740378e3283e704ac1cf8f27074e033c30883571a0a183c0f9863d04920a641d58637046e0ffe5708fa8846f10f489188a2827f04fc1d5412b86ae0f2a067c3ff06ae033c34e812b0d9a09041d384bf103e08dc42d85a109a2410211bc3ff074e406a067c12b019e08da25fc357104908de1ab823710490ffe09586cd23ad0bbe74284c11d1908de178861283230a044fc412b819e0d5c1dc8565022606440ce812b074e0e7c11b86130ba21a74120835507fe479c80d8963062a4964097808505de096481043ff86ae38cc24e8e8b1a5e0ffc07582e522f2207c75484b10e7912760d881af1bce043c70c43ff865e0e6680d8780846f0d5c88a412b86ae04ac8904191819e15941ab8191222a184a0c8c35707523c8a095c35704823a2c34e8355093217441dc832f1dbe47841e58237021e0b948bc872f1c320e6475440cf86ae0e941ab86c7025645141ab869b0c1a3e3c2af86c706aa1a0c067412b86ae127434d83ff074e06447c7812b0abd1276126835713150ffe1ab83fe84cb099443f41f184da07c224bc21f1ef21d4a037cff7000a01ba205c5090816358a0fcc67b03f2201a241c41f17622dfc5908a0b16a9112e3138685044d110620991a687cf426c4a5844707ce15c220ec94b1792129a208c69b06b5102650d8aaf13823fb45ba44058c0e17c4312841703f61ff450e84471f5218f413b8b47179e301487884331d69100e0629371240636f2110c3dd04410ffe36383ce86d71a741b5435b8d8a391a067c6c1019e18aa0c8c311073e0d6a095c191025507564f088a103aa24a21fecf5514410e9636683fe832319ec42d810f1201033e27683fd025e0f3448084070321029e20684ed079a08e41a283a5074e24040d480a7019d0ffe41283fd1fea207a1fec3a7079d0b7e36688251f360b7c07343ef8d361a0c1f4c67b0cfe444a0cac10f032a0eaa1e6c4ed025e047401a84870aee06a425443c18572471a1dbd0872186351c12943ad818a04bc43b43a9862a041c1d44371803649e433f8a54858f00541d68519058e169c1e083710b820edc1e689b1135e3f244d643cd83fe0b3450143c187f60fe45a943ad802a0eb21dbc79d161d0ec61118fa08577099c15d43ad8a6e473c1d642c78b7a2c1c1fe82c684df09bc5f0895316850ac61588034875b28fc0ff89f2875713b448043a98482258a1d1c05304510e5651383919f7a284a1b5c963020e29520d3c0cb034d00b600c802d084a12b21b4c0d901b6191a1b3d193147d0d560178313047229521a8d019201902b60568410831f063c1c7433188d617b2196cf990109029e04080a6865303d40768d2c814f029c17780fc850f0a1c3544327820e28a2187c58f19450c362b18b7281cf13b4073430b8eba419a179c015212a29fc35242e3936e296216ec6a714590b1e1fc8b14857b237447383f711990ae646c830c856300ac870400f8662003a0f8c5b903e1031627780c481ab016c06a4291823a261a13ac01520ed09a60798f5a848f0ee44494243836e25e2007c2b1001d08fe8e791c717fd039e8c68ff501cd08ce7f481aa84470ff41fc8b1c843f222c8fe421d86224a341c5421781d214d2108c0dd1f3d08362a485a2840317c4570412b89da04ac87141fb86220e7c8a68853057907c61898242834739cc8018344832b072c67241598d9a0db42ab80831631051e59784d916c104ae55f89008247210c52584331355047e238855c823707941f987b680f7417403d4025804a2772069c34f1dd5033e254848501bd01ee0f8874680c7) (ReplayFast.packedGroup 6 0x341c07d80f71cfe35f4711864b092a10e42c78856882b3a2425c80a1089a038406580c710223d8c7418e8708861174046848f0062341c07d80f723e2388c73f8d7d1b9e10e4154805d03622492050c44d1d12038449c8e8501f603dc03084b5089e39fc6be8e231d06021c21e86ed01423a3c15486f9035e06c47098e9b1b9d028607d8e7f00c23a2425a80f71afa10f4375875d090602847468415108a3a1a20ac0fb1cfe388c07b8d7d010e28947408c79092e39f42448414814303ec73f80f71afa3a24711843d09061bd43b784b501c2163c0da84e50c92028224bc3810ad2200c8f14489807e021c74482a3125a272c709856d1d19120e74480cb091a1244743843f87be122a21ec04b0872054e24684911d0e0f7c0a94439845a105612c8e4c81433a2425a8061082a3a1c0bc804b01ee35f40438e2301f639fc07082591c9a00fc14184390dd60284824848d033a232221cc0e118f228943bc8e81054639f46a483810bc217742f890e32141105607b8d7d01f639fc74484b500c20384065849104b2393401f828320120a8c3d38e7c8813067c202c56d1c250ff60b9901a87eb031c1e643ef82c640149a643e99a0e0f9e8e683cd82c6406c9a643c782be4d321dbc8e503ae2242173c4612001086e7a5809104361e8c0c6904d090a0b9a1d9c35722890eb62e6841e87531434228912f0eae1d342a343a787b2124c9958739013d0e960bc83a38a0e457a1ccc44d02622f24223803102ba22d21b8c50108490d8e00e926e8027130c2ea92f30f6e004c003903308710cde680833686ab23e454d434f8e321c3c934432d86ae47fa193c55916e50c56352868f16510c367a386a485eb0d7c208421d92ce087200fc019003d0bb6352868d16750896112821300690b860b28fb485bf175426191f885b7018404684bb0df50b1e1528788856f07b400a8228855719cc1c742538c5e1eca123c1ff002a27ea117c52b23b9082e259848f1f7508262338bc8832b1c0c3a8851509824b0c3924191807a01cc7da80eb1c4901a600d80688263112422380cb25e1047634d83f4822f016c0308d2881a7045c03240cf854a033a05ac8d7122210cc47e406580ca04fc19780d3016a174434e85fb06aa044c7458ca5046e0ea41b58f230622067408e8dd30276459c49f8eeb006e39746c7834f091a04c492c8d2e82634a9407192930e55047693c8191126502d60698065027e04740898613016a329411b83e7262e04c46e98eeb069e18845088909008e0cb2098c32f24f206541a28253210e0b840428780823b034c032813f0d360fbc1aa811d027204c40f9d1e7030739c492c41318262183434d8355023a103c77a8dd31dd60f5c745832f121235348c2411d8d360dc42848183023a29541888191832a087c7c9834483071ff409a886f1fb1034e2b285fb00ca159434d855f027e060c0c88047023a021452a80c9018e0c4406941918306159434d80651ee2011c3fe8aa8830704fc032856507de04c434d83550c1a157c19781831b820644097811d006a295418884f1032a12241a2863d076e4c3c3f882db19ca194475f81a91d1e34cc77c8deb087a08bc6c94183827e01942b283ef0306157a0c8c69b06aa18341d1826106c60ff480d88191ff5060e34d8195068a216c1a48b4b12b63e4c2b94131a4be11244ad80dd01b6034e1d983fc80cb0194350856513220944697805b049a3af41248ca50482184c09f80d304f6188c098829f035238cc70c86c1093a022477f86570c363c1a098c6a10aca264499040d380ca1a842b2899104a234bc1248e5d0076093475e80ed0482184c324823d0472034c0ce81311ba645d4223890900ea1b8437386ed0e82412496d8d8f1d5224fc702810d262d04c669780ed025e04741d6880712e2212c77e8dc7092e09c47838fdd1d51034e3508565132204fc990406580ca04fc06982510c1a159408982e91d7a188c13d8649048208f411c8d2f01da02d457183e709ea4c5c1298edf054e0b5439f86e30262374c7758909007a01d2098c23909ea4c5c42590571be102d60898565016a1ff42238ef481a70944032860d027e044c2b28241047204c41d18e5d03e6060c20f80d2830715940ca8dc28263044c2b283e71dea02d41d683a31ba63974484898f166d02d608985651c66082415580b50262091a032c18303220904309869b04a2093412480650abe103c35c8eff0d7a048414f893f0403041c6e14065827e08f4120861303220944126824900ca067434d8683047204bc403819507ce4c5c1298a33035218f417687f10ca234cc7608ee31c6e10f4777803d21a9019612882410c261a6c341823d047204e43fe84470f521fc446b84ed032a0194100820b0b76256a105c135006e412c43e87fd0f5204e489d819509da1fc492e8cdd04a6416c6d38cf7087a0ad444b8e2f19d235c49ac84b5010e2eea100c4ed0401019613d8ae5026a013444b8064832308e4120824d04921e8c10581390c52184c34d8683095e01344038190841704e4309869b0d0610645068191840204d20c1c183027e090412881910abe103c163841f1dfe120c53c812123321e820c1c2410c261a6c11c8251049a09240c8855f081e1ae472e8d2f1d7a1af4076803b0272067420e91751ba624244dd807521f645bc36f8e05170606a438683770682))) (q (q (ReplayFast.packedGroup 6 0x28c07086e50dd21c743b78cfd0c9216ac97e8e80887f0e5c74180cb082b0f741f4c46708850e5e0938e8b0012341c0a98d7d1c4605ac744859101f239fc05180a103da0644374876f1b56082c7478e8707ca178c84e430b89663a1a0a9ce230012341c01c81271d16028c0508e890b224bdc0b586e10dca1ba4376871d0ede4054709815309220e5a0a9c0a11d12038404f84e109661052004c1271d16028c0508e8901c203dc6be8e230b22054c74184950012102474384b3061625da004c0f71afa3a240a98e83092a002474280fb1cfe028479a86f50ede40d4747846f260d054e0048e071d09002607b8d7d010e388c07d8e7f024e3a2c0518e8901c200242488e870ada384c0cf81af02a6061407f81011b9e05bc8014153896a01842c887150e261c343b786fd0e2e4b3416581de80133a2425a8e23024e3a2c05180a1018e271c3b487670eaa1d7c3768153001210dc2888187a07e373a0a9c0f71afa10fc71141278146049c74283e91afa061c0a98e831d12125424b4153830e0fa46be8e89009611cc0a9818707d235f40938e850146125e7118e89096a0284070904b0b1213843b3870f0ebe1bb421f8845000a3a1c2b6840902f240147098da90309061e05183e9024e3a1471180fd9afa341c01c80a107ce03f41f786ef0e221c6c3b082c9239a061c36f448b8922120e70983978ada3a1a0c3c0871d1212d403080e1087e1244743856d1c26067c0d781db030e0e5c3bc443f81c2027c4228414887b473437087230dbe1d4401c849524a23e543cd43e98146028407b8d071c460fbc8078e890146049c74284b50142038436f86e90ede0fa4273843b8b12412a1f4c7510146049c07b83ef03da3a0c71180f91cfe341c7448e85096a01840508c790c92192c7478471056e3a0484f85d11006407c28091271d0d0ade1c983bb144a0f2c3f941ed81f239fc07b8d071d123a1425a80a101c2032c064803d21ca01cc2e886df0dd21b8c3b781ed0c92192c3208e8e83db3a2471180f91cfe12d403080a101c231e49268e870ada384c04481af144a3f349be8e811d1e125c73e41278146032c63c846b1566426a051c0a31d123a342c78e2281473a3421e8e85056e35f4711808700c23a2425b80a101c2032c05189cb0eca13842468491092a10fc74340a387d23a2425b843b1a0e03ec73f82a705463a0473e81270ece1d7c37680a31d0e0f6c248847c81473a2407080c9090608b472681ed21fa49cc13d838509b2028a241c48d092a416c1ef8e82824f028474480e118f21384273848d092219240938e86887706d427743e780d6028406383e687d33a3c2418e7f01f6341c711806101423a2406383e908761cc43b483e78dc60f9a21dc4831cfe388c0da80fb1a0e3a2425b863508761dd42bf443b8142031c3aa86e3087647346e7816320350fa671180871d12028406389cb0dbe0fa2241c08700c23a2405082a90c9609a471142cf82c6043a15bc43d1d0a018474680a11d1203e473f8e2309063a1c04682b71d1e0aa43258268856f3a1c07b8d071d123a3405082cf056e3a0a167c4b7007a332a15bce87011a388c0da80f91cfe03dc68380611d12028415b8e7d05461b742458268856f014474380f71a0e3a2424e82cf051a173415b42cf9a0e0b3c726449d9d1212dc05080e10dbe1ba43a8876f203e139c245c5d10c92099a241c0f91cfe3a2425b80a101c2120c36f86e90ea21dbc24584e11b560f54246905b1d1d120e71181b501f239fc0308e89096e02840708c79090613842738dab091a192474781271cfa4df424e87550915049e8ec905b1a921784093449d81960f5c21fc43f1d05122e0508e8901f239fc6d58e8f096e0384273864901ee341c3bf85d104cd120e71180f71a0e018474484b7014203843b487650eaa12fc07c8e7f01ee341c74480cb05520a8c7478e7d0906122c01983d524e61dfc2e89042890703dc68384c31d1110f67448e8d087a120c74383e509ae35f407b80f91a0e39fc154849d1d1e1da482d86e30987128426144d79d1a10f42418e8709e21bbc37a86e30ede127473f80fb09ae341a278ce8d087a120c74383e5018613c468380fb1cfe0aa41518e8f1cfa416c246822d1c9a2b940f6928a89e302ec277ce89096e135c36f84df8ee615fa26cc19f1c25135e03580a1018e0f9a241ce89096e028406384830ed21d9c371875f09ae39fc07c80fb07d235f226bc0a11d120a9c74084d71afa25dc741915b1c0e341a26bc0a101ee341c93a8163212e4d32261d2dd1d05120e0508e8901c21384248848f1afa3a0c07c8e7f0552120a21ece891d1a028421e8d7d01ee03e46838e7f098636ac24e8e8f1d0e21541058e828987341c02d8e231d1212dc05080e10eca12fe25f8fbf02c64d34260c10f1c2512fe02d87690eca1b8c4e5800300e512760508e891b564b847474489a1d63a2a21ec43d1c45120e42a8e8e887b021c7448e8d096e0284064843d1396016c0008d0701f639fc2418e87042e09ec141827f1c9a43f473e448380b6341c0408f62887b028474480e101961b7c3b284e1092a12447418e8721d63d8c74584691a0e00e497a40a19d12032c22680a11d16116c22a8e83210a3a1221cc05d1b9d10562048e868143028422693070142032c747841521d63a0a20ac4151d1a3a2425c80e108ba) (ReplayFast.packedGroup 6 0x388c6838d7d007a0b8424a80f7a4321b8205bc003000223142b28121092a35f4026902b016d000e0018e22818704e409a810d0a11019e08383a280473da4223400382c600040018d070046373c0b38e8b008e11dc0424023820e058c0018d07008e000400a9259010a425c0ae8f8b0255000e0b1806b269a041c1f78e8d0006008c0ae815b06d6036c83c894b1d063a1c024c4bd1d11008e035816b1d160fbc9a6810701d6058c74280231c260124033809d09ee141c74191bd07ae005409a804d1afa067c3a780a1892a3a2204ec0150271019e0e4810702ba3e2c895404980d60f32011c06b059e4d32004c49109c1000e035816b1d160fbc746934d020e03ac0b18c790cfe19e433e80031afa00e4004832f067a0c4418983091d020e8c741802305de48242608e8d036a03ac0cf8e810072016c02481b91cf90126043827124e609ec747809d056a2492011c10718f2056c08780cd1c26067c1d38e8707ca252c7b18d830662393493980671cf9002603590552699001e00a813a800701ac1f7934d02c6000c82981c3009a0c4c12540038cfa19e413f40018002000c33f8573000e067474480011d1a12dc00180c7022a2d2c0cd8e81070e0c440e08e7d001235f407b80f91a0e39fc71191df0b1e0eec38e89c502c60f1a004c003000e06745a58e81022a031c0cd83871cfa000474681c11d1212dc07080091cfe03ec683805b07ce4b8a004c003000e067408a80c703360e1c73e808b16963a0415680011d1a070474480e10012341c711858f00460eec0f08163008e182a004ce8900023a3425b80a100724baa003ce23000e35f474480011d1a12dc00180a101c2163c0da80491d02283c6e7807f1d06030c2be87770e3e07749a681670011030e0008e8d0196145428784891d0901fe24a87b91e6901260008e8d036a3a242c7800301c2031c01181dd1366058c1dd8e7f01f64d34088815a8047000474681b51d12163c25b84df0e2d001e74480011d1a12dc00180a101c203dc07c8d071cfe388c02d858f000e283c74083cb07760a9c4d98717056e4c2c7df87f91c26436408740079d1200047468e230b1e03dc0708dcf269a4cf438d86e302a5000600180a11d12388c0fb80011d06001c68383f5032200f436f86e10e1a1bb403f8e1300463cd491a81271af9008e0118d7d009a000c08580011d06001c1fa81ed0142341c0c886df0eba012474480c312ee3a1c1f28875259604d49b0913a80ff000474180a1000e0fd468381910dbe1d74744856d072d008e0008e830142001c1fa8d0703221b7c3ae8e231d1210241cb4007809200047118003018e03dc6be8007033e384c08a8abf21ae011c09e860b02f244ea003c0011d063a2407b8d7d0092000c71181f71e6a1bac3868007141e2d2c6e792691c25001e74480f71afa00047418f350de21c7407d8e7f0092000c71181f70cfa19e405080e1018e31e474083cb000e0eec03f894503b6008c0d18dcf029224d2024c049030a077e07b81aa830b0124709819d00023a0c0018e2303ee02847448d0707ea064401e8f2d0dbe48d46be870d024f03e473f83bb1d02283c07ec1850202373a024c19d00023a0c0018e2303ee19f433c867f01423a2407080c918f2012468383f500b6064479686e31afa03e40528e7f1e6215b473e8e8709664df2024c19d00023a0c0018e2303ee19f433c80a11d1203840638c7901f603dc73f8d7d0082125479a83430de21bcc37a871d0e821dbc81a8e8f066e3a041dd82a703be076c16b816309aa008c21c90088003000c07e8d07000200260048e8a800f39fc7118e810796250a000c0fd1a0e03dc6be80fb1cfe000c71181f701423a2407080c70b2201240ce819f0812384c7438343157e12cc10b8377070e0004003861f1cf9012609380fd1a0e03dc6be80031c4607dc744908b0e3e1dbc0f7804907ba0f7c7428e870922271a0f7ce89024e388c00181f721161c64376859101fa341c07b8d7d01f639fc0708ff9013e07bc24883df1d0d07de0d981b11d02283c6e7404981ee35f400186790cfe030c63c803f1c9a042c02441279c46000c33e8679018e31e40b181670046373a07ece231d12032c1418dcf01fa3a2c09384151d09049e288878281fb388c1418dcf036201ac1fa805b00063a2407088111d0a12d407e80f91cfe049c371937d1cfa07dc1c0808d01123a1c709811516bd0e06001806b1c46204474280fd01f239fc02d82831b9e06c474484b501c20fd409386e326fa39f41d283811d010e960358e2310223a1407e80f91cfe3a2425a83f500b6289436f81528507000c063811102c20c241898311141e3a048018e2302e6476c7458283033a4434964428383660c8c744427f98f2058c011934c83df000c06480c304f60a0c13f8e4d1cfa07bc02b886b04e10d0e001867d0cf219fc0648c7904f609fc1a1439792ee3a1a1a1cf311cf9054e68381278142403a051c0150279002600a810b0749000e1cb8e83024e3a2c0048d0702a635f4711816b1d12164407c8e7f00b6028c05080e1018e030c63c843f1d0a12d42398e8f0552192c6d58d51258a1d946e78003007628943bc90a71c9a3a040d781070686384c82e856b1b0511ce0938e8b0012341c711816b0142403c744843f1d0a12d40a98d7d024e3a2c0048d071c4605ac2c880f91cfe)) (q (ReplayFast.packedGroup 6 0x1ce08380152595002674480731d1603dc0044049892235f2004c049016e388c004800702a6373a008c7510e0610dc008814e80133a2471180f301fa3a340608e83009211340018d070202076c6be91cd02b61ba43b784091d0e12cc00441db81e6000c000887d032b12342508e8709664262080cd071d12388c07e8e8d009211340ce815b020235f20adc0f30006473437086e50dda1c748b49015090504060ce8d0700e63a2c74481a91c2606bc19140fd80e63a2c74480b70202067407e8dcf000e341c71181b5064503f6080819d1d1201cc7458049089a000c0df850f01fa341c0ad8703029e388c0028f6081fb04040ce8e8901823a0c024844d000611a474280fd1c45056e226800301de1b7c806410180e6012405b8101235a0272080c0c11d0602dc083819a818301cc7458e890092113405b800302023a342c584b71c4603046e780071a0e3ed47f186e9033a1dbc0858fba818312dc2c5850f0b0203cc00187710eee1dac38f84e101824cf2080ce2307e201cc02480b70202373c0e58007254211e2003c107008e05bc0034101809204046838153810606c40398e8b1d1202dc0018015027249640ce810921160d3c709410182823a240398e8b0b2203cc05b800300d63ed40bf86e50e3a4cf40ce809c80e70124039815a818306740854073809211c403940899a0e000c831407380e605cc6e78e231d1205e468387830a2a3a3425a80f30092146c226800300023a0c01e8fb507ae439436f86e10dc61c0c21e8d7d0112384c0d4856d12ba3ff443e40898f06145c0d8805b01e60224080834b0daa0c142d785db25f20cca039ce890092030403941118f62494207ec0f30b1e065438b933c818303f4060410b8002123424a887d1af903f6001810b1d063ed4372871d0dbe1c3471180f3033a3cb46be81a91c2606bc07e410b88e20122060c0b7013901ce23b8d068093388c088807302160122039c0c11d060004246887d014235f2024cb2901823a0c02483d702a5012602480030002078468380c11d0600f407580730dc21c8c28d8f9508010446000804903c2341c0ed80c11d06000c0ce8e8902223cb46be41e182f2486a088c111033a000402681a91c26078404481af168a27ac0798003000231e4683805b007a3ed491a86df0dca0ee438e81dd09aa1de415082cb1cfe0bdc14991fa83c34b5420d41db809202dc2ae410b8092030474181111d11012605b8049167a3a2a024ce8b01823a0c05b8049081e3a2422d8b290216045474281c18bf6426a085c0031a0e3ed436f875d12ee3a1c264907f0b0d012674686a11d16388c0608e83000616341d48e851ec63a1c08580491a0d042e05b840f01823a0c0b78dcf1d12143c22d8b288183042c05b8e8b01823a141f88e8908aa2ca42858e230b2213f4589410b8382123405b855f1c4605cc6e781b1000206e468380eb0aba03047428e89127212d43c185151d1a042c45283e107c60f7c7438577108a071c3ae85870eca13442718e8f2426342a085ce8501d6157400185ff168a17342f78e4d24e21b7c37086e30ea21bb40858e87224e15b46be89471c25042e16d92610c6a042a0e0c001037202dc2ae851b01820fc420f8e89127217fc27f87a0837305e43fd410b8c7a3a3a060c055016e31e483080c103362f242d88f490d322cf497f4023821a042c1ee8c790045066e00a92c8818302dc02a83dd0842418466180c1016e015483085c707ba31e47a485e5088d030605b805520c20f7410a84210436066c7098089091a000c09d81b91d16215474781c102de09747118607211e373c73f853d1d1a017415480c11d11070611088551c9a3a2c1ee848d1a0e00ec2f8908f22663a347448f3b0b160b9a0dcc0b7033a066c7098001218e05cc6838dcf1c4642ac0d1d0690dca03ac001900b1c99066e05b819180aa4184048810913be0f742108625032206a42f892ba8323015483083dd0842189400a8d428313143c8478e8c830b0174000845b08c23a0c683825904ba215490d8e4d1cfe3a3c0928e2301ea12e4154864b0b2206c40c48d7d21d2123425086d9011a3a1a05bc0b7030a0644742819b033f3d8c885419ba12244ea0c8c0b71d163a2422a81851c4616445974185816e061489d41158a2204540b78dce830b113405b8e8b1d1213dc0018001081a11d42338d071d0a05746be887d1c4604942c8811511e5057600191cd0dca1ba438e876f02ba14347468e230b22405424589c682bb000c8e686e50e9a03dc2a241158a1a144474690051b9d03de2c88e22816f3a2427b85070a063a0c05b80f7091a04540888003007a3ed437087230f36056e2358e84816f056c24680b682b73a242838e83022213dc001815d02f2056a0aece890a0e3a0c08884f70006000490d815b9a0e00f47da86e10e461e6c20081539d0a0f64093cf631d0d0446000844f08ba3a148638d0681ef141c7418e8909ee000c05b844d08d63a141eb8111024e341c01e80f71f69049e281812a8223141c74185510a06000424a8d7d10fa388c0ce81a91c26044408ac12b1a0d04460d780f300063ed436f86e50e1a1c7407ec1dd0b1e3a3480280fc816f141c7418e8909ee000c00080b71d0a431c7b18d071d0e117401e8fb5091e0f6407b40b78a0e3a0c74484f70002113c1eb80b7024a05cc0bc887d1b9e) (q (ReplayFast.packedGroup 6 0x41c744810b2276248468380e3018235f425b84b3011e01344ae92cb1d1a3a1c09b83e506a60162001ce890012341c00180071d0a00447418c79018212e42f48e8e8013000c0118011021a142403f809d0106001c74280090046167426690a48007004474180231d16000c22d8e88800705040038e850022008c03f800918f2014c70980031a0e011c00a8135027a142433b867f0b3a133404193388007388c0088e8300463a2c03f80090b12000c000806b009205fc372871d202a35f4047804d12ba21f409b8135018a48ec031405380a6008c2ce800880a70504008802300fe15ac66e850900a605fc02380a280a704e409b80531ecd012601e92f6800f001c00880232275001e03f80071afa01240398dce80930124000807f000e35f44ae86290012008c74580111d061144001851116523a242538111013a384c2b690d8800f001c744404980463a2c0088e8308a201fc001800110fa35f40248e87092602246e789211a0e473436f875d108902260248e87000201fc43e8d7d00223a0c24980231d161144288902c8093000403f887d1afa10ac0118e8b0012162400180891b9e144402482ef1c4610149b590148113008c74580111d06114403f80031242341c8e686df0ea244bc746856d017901260118e8b00223a0c22880090b12000c28890a90eae1d341798546800f008c74580111d06114403f80090b1212d408580e9018213846838769000e1d5491e8dce80233a2404b8e8500463a2c03f8003000212d422a808900921da43b286e301ca3a1c0508d7d239a341c0038dcf1c4614440d880108143128443e4049812e3a140118e8b08aa12d40048589000603dc68380a1009235f474391cd0dca1c743a682f30a8e143405b8e8c81ef025c742808901ee008c745807f013a388c4e3848d010647d207bc07f002a40ea024c0090b1203bc050804909c103960118e8b08aa01fc004858900061d543719239022a341c8e68e2303b635f2044c4f71d0a008c745845501ca341c077808900463a2c22a80a102ba35f2072ce8500463a2c22a811508ea2ca204bc05500463a2c03f800107ba025c0728d0708d202140cd816f1b9e062474481851651039674480e51afa0f7407184911d0e131c1f440e38006008c7458461239a1ba43b786e50e3a038c004858909c212dc2598e8d1d0e02de2b680b71c2503960118e8b00063a240728d0701de11841a880a081cb01fc74483dd00aa025c047800100463a2c0048c7908d202140cd816f0b3a33fc2828dcf088a061450f89c31555025e1ee805500463a2c03f80090b12000c000802f005203fc08381091b9e384c0db80971afa21f474480e50312053c385876f0142341c04290cf0b3a10942f88444814301fc744800110fa008c74580090b1203bc23080a081cb000c22684691a0e03bc0ca409787ba119c0838dcf0212384c0db80ff00463a2c0048589000606240a787050e3602da011c0f70046039404b8e8300aa141c1ee906123ea189480b40979d12039407b8001001201fc04b8d07018212cc09340239d120024000807f10fa257407b80230a92141c9ab40238012000403f887d12ba03dc04b8d0700463a0c7fe80c1096e3a342cc8f6323de155c09c402380fe03dc2328023033503de000800900fe025c68385891d0a03947448939096a03bc0608e830a0e03dc24684e1011302243b440f781823a0c077807f00121624001800121d247d46be83df239a3a1c374849125dd0396004854900fe155c04e40c180fe00242c4800302163ed480c8fba812f07840bc8549013901fe0048589000600040ce807f1afa06a47118e13035e025c7418e8901e6077438d86e31f6a341c0608e8b08ee0782060c51b0006025c7418e8900fe35f471181a91c2606bc0048589033a03cc0ee871b0dc63ed468387190e1e44ec93480071b9d025e03f8d7d1c4606a470981af033a00242c480031d1203cc0ee871b0dc6025c0608d071272403a060ce89012e3a1425a8e2300121624001819d01e600040dc8e8b0b3a11540728dcf02de401204bc07f1afa0134004800107ba025c68381b908d216740428445024a17c4830409780fe35f471181a91c2606bc00485890006067474480f303ba1c6c3718097201d028624684a10616138204bc07f1afa388c0d48e13035e00242c48003033a3a2407981dd0e3a11847458507034501fe004819d0b12025c03f8e830142341c7118e8901ee1134060893908c21af41ee8e8b0a0e405c8fa40f781c6000c8e6815b0dca3a3438e87fe8183168c2d08811127102867118e89001201fc74180a1000206e47458097033a1624001859d0356071c0608e8508aa12d40c380e583624cf428880110e2d030602a846903220494042407f80fe02860728e2280ff067400485890002028474580c1218e07847448e85089a12d403f40c1833a000c6838f2d1d1102861f88c790a3603046e780a1017a341c003816f20a608dc28440bd9c2600242c4800308be4734372871d016f405471140a18182373c0ce80bd1d0a11441eb80a10082000c05b874f1a0e13dc00340bd9c460244020819d0012162400180010142027c37586f10eba1c740ee80bd036a06cc7468e81099a15b466688231d0e46ec97340c1833a03043788f351d1103060ce80090b12000c38e933d1c4502de8e680e31ffd) (ReplayFast.packedGroup 6 0x1b7a0cbc6730526326c1b2819707150a4e1878c58852307340e28689183e31646228ca7189e328c807858f0dbe28d438191a31f850a361b686bb0ce2207c1e7930f038a15ca141c2831889057e0b2815f18890a1e31e8fa919510a1634382868507307c0b28c5884ff079486585ea84a72fcc3178bf684472f9c54b8be881cb306461285d5185d02f66518457193d02be00a813e81530a1459d80bd168202a407280af0c1a094c5a240a981522ce414680151425039600a8a13017a09fc31480af2056088c5a280e515ae2c3c59784db16520a0c46b852922210a0e5a280af06e617ec31e8d0b1e05088e057862905062c3c17a82228507468c52e4223963a088c88140e58d7a0394057836f228903961418017147e039405785fb01522ce417180a916720a3624f89ba850b17ec0574283815e005c35e836f01522ce4509849b228a26ea072c6bd076602bc0728017142609fe5a0849b1375084e1368213060d09d61af80d284e32a3403f914684d329ec4ec8fef177d092e56181ff13fd091e2ea8000846f426c14840fd8be603f2119c3d1079e465440f422b83ca06620aac36102a907c60fc821303e106e60dc878c810f19bc3429214800f021c0034221810e0b7a060c0870181035604380d4843f021c1154217810e431210ac0871449082e04389ca83ef021c7ea41ef810e09a20f6c0870e010786043901c83bf021c30d41dd810e45fa0a1c0870285076e04386d08373021c36a41b7810e1be20d7c0870ef1068e04386fa8337021c37f4199810e3f5a0cac0871f8d06460438faa8313334c407418783f2102a0c2c09b261d057635b87f082b7152c02941538d760f44838414f945204e20a0d331065640da09ec01500dd04de0ec8b92811b10c421a8b28811712940d581090745021e04386a50d1e2142043c08b010e04dc40090f310c20c7409e888c810f021c3da408b802a1f62043c88d026e050404688010f8a021c045860d2212221a046c14f04360234045887121de220a0a7d02b10c2209c87a88868283005409ec2850f2504de4468015050a17e209ac7cf002a0b7451a41278c42197208aca2f146904460ef8084821b3724605410b806a21ac94341019d723b641dd8e2e8187011c061405386de014a07ec41f084a01447f540f984660a5a029c60d002a014c7c789fd0c22014c08088ab0c0e03e40298a1301fa042c51a8fd1147d042e0298a3b145a41bc4408a268203014c07c8bd11f1e18445168a1302c60524219852d0732414c70140fd802a290c029c60d01fa014c3038bf681fb014c7c791a30c1a03f4013899c80a7468c02940298052496a029c6071f1e014c1f880f9238e2a3a029c6c70d7219dc7c791a314fa014c54781010c222972080c8810201014e8d186c71f1e29f432480f90d7219dc5e8860514ba10cc029851f0203142453940539dea45cc0298f0680ef111c224803300ed03e630386c70d7219dc5b980f917a218445e28bed17b62cec2928fbd0a122e8a07cc0fd07e203e45e8860717da204c4f640fd8d8e451207cc01517a228f207bcdff1a9605947204057876e22ea017c05704e900a60178029219e01a2032c6a10c220d7c303806481d300541ba40e58c0e2ce2071c3e106e1035e95f8402809f28e402740c180763f5205ec0a9167102de01d87db058d02a630380a8815f0c545a340a9968e17c417640a386ae43da050c2e5065902664f8862f13e9025e4d18d5d157a22dc0a48a48811311ec30b407f80fe267a024c5d70a9e154448d401da33213fc1fb8b288037005400d801d009a1fda00ec01b0c420224253401b80360124364801d083206843108015271602248c3401d8c4200749a9801d00921b248c0801b012e180c0d086210c1e207421280cb006613cc858821e803b005400d80490c061b0c1f88089013200742b68809062223e42fb80d6812f00bc822408980921b2404c9181090a121c2b6930f10d60e2a033c17300cd01262fb8049003618842558089103a1b043388936811303e4751407f848e2a32024c6210092463c04c856d055642da024c621009201fc3608837090a19cc0498d810c421eac963407f8ada1b043448098809318843608621095619c449b86870d1215dc0cc92ca8037188403f801b0aea01241748089053e0a64054800b0cb9022600d862100921b048d491ef00fe022414684aa81130ba43398e530c420a6c1c480a910461972024c01b0d92460404b807f011202bc024856b2161022617486210d92460400d8097015e0124058808920a22ddc00a81990432101c81d408980361b248c08097015e01240cc80b10c4209b401a9141080e005441940498aee19fc94384f4803701fc310856d090a006c04480490d81022633982e91b020e2c1c7883b01520222024c2e90036121c04a862104320a7c92a80af04da00d200dc07f090e12142b680950c4200bc00d8319121e36041c7883b105202a414f87f700921b249874049803646a4307804880ff01fc91991b50ae213cc04b80af0561025e31084aa8113188414d829f0fee09b45ac407f802a0262039c26b07420e32031c181120d01660268109035204d2029ca9d152a18bc54c4049884617ca011d2291a6500460b1840e80130c7c1b340078f0a289439d40039f6a40641054001800201fc01180111d06001c74280031b9e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1407f81ff17ed03fe3449025148502fe00192a71906314c05f80ff007a00e40728c7d186a058c0bd9295201a321464086e90b2212cc85f40ff80ea1b7c37386e90e061d043b787850e6231ec64380ff06ba39dc64482a9097236ac7c081d103c103fe3448a4320e20cbc19c8c41036205940a68103064102fe62980030d760ee41ab836d07a24aac07280750dce1ba43a0876f05b23e0439880bf1912321c273843b1045039634286870d1200dc01e8039007631f461a8c65027604e402c81411e96411a059c163201a1b9c3a082d504f62b845fa81c903c63fbc96f403f807e039405d80a90d761a0c343903d183e05ec5c78c2a807f039401f8c2303b602f460c82a500be30a407a80bb0d0e1a2409c819d029e30b40598c2f097205c42478495184e303c2b6893f182603fc083927d16c502ce07286870d06065c0bf80b31855065e05d8c29017a306402f81db054a03940a78c2d015230942fe84b5213e30840038c1482ff02ec23580a882e3307c07281db017a30641528c2901ea02ec34286870e86138c13d87690eda05043968741182e0b6416383b9065e41c20a7c1ef1829039605d80a903b630a42fe864b0c7a30ba01fd297017602a42388c2b007e1aec34186870d2100fe05e80bb0152000c233814f01ca306461285d5185212d42388c2b04c217f460b81db01ea1a1434386bf02e211ec94a8d4907be32fc14f8c0f183600fc0bf8767160a0a1c270417f83ca3f2c36d819703d505c61ae8c29096a076c05e8c19054a017c07a80bb184e0f6c0bf87c90eaa05c40e581a282ff30ac33885111822455c2bb414f817602a405e8467184a306460b81e503b64a642148733181e1d6c0a740bb83b602f434286830d0e11340bf8c190176308c20f848d03ba305c30981e50ba24a64214872b181e1d7c9479295184a211461341dd82fe4a5a05dc17f252e05fc614844f184a1a14341844d0c26178c61784b90ba2116c61581db01ea02f460c800304c2305c05d81cb03b905fe22681db017a000c3428683254e05fc6418235253a32ec30985d11946095c05d8c71188e4a6c7e086df2016059462e423582fe113411a8cb508b232ec13f8257194509fe34286830c26174405e8c8300064a9c0ed868718e24a6c7e086df2016058c2b142358d0a1a1c20f80bd1906076c35f83dd251e17cc95d8c3b18e21744214417f889a076c05e86850d0e117422b817f18fa31fc20f928f20d221542468c3518ca3224154864b0eb105fe22b845d02fe095c64e868720d2327a0bfc1db08ba113434286830d0e184c11a817f18da0f7445242358ba2115c230845d00064a9c22686830d0e4a6c7e086df2016058c11a8563196108d60b186830d0e085c2b18cb6842f1a1c342841f0d7e085a0edc0bd00061a143418687192a307463b92a704fe1b7c7e081db089a117422b8c91192641a442a861318ce32644b741db8006325460e92a704fe1b9438e86e10dda1b7c7e080bd18ee1a0c054828305220674647829712360a74633803b03ca076c1428b7320e20cbc4ed823483b7000c343868908e211ac6488c931e6a0f5c61b81db01fe24fa14ec00304ae323a14bc00302f605c464b8c431b6a315a148c003192a307405e8c77254e0a0c34386890272000c64a92a7191e05ec0b88c971886315c21681b105410a363438520850709fc37086ed02c6000c34286870d1245d409c819d050630dc01c8f35013e3244143c48d084d0a0e0b186870d12000c49f810718ae0594621427f80061a14343868925ba324413f85eb22b640346338c3702c6323c0a09175027202c4213427f80064b7464886850d0e1afc2268457083e324c10bd28f202d072e60881b11829070e05e80031852320c64a8c71254e3edc94d40bd849e02f417981c280271a14341868900262bca0e4c6830d0a2fd434386bf0d12492c4338c9d095e0c0a0e1c683050d02f606a85e70179065e7d98204817b17f412780bc82ff31bc63840bd817a02a20a7d29524c2309a08fcc7518d6427c63940d5849e307a05dc6830d0e05dc2b1401383fe281a001c2830026000c35f8f630176405c94784a68177000c3428687083e096c64e80030152096c22e8ca28027096c64f825b000602a422b8ca280071afc001801304aa0a72009c25b0006024c3398e51011e006401586850d061a241148c8b187231a42fe82650502276c3dd4003849a03540a78163089a1aec34186870bfa05fc12d860f079e0a6c05d8b19051a047c2358c1f18b2000464e8c9f1946004c654909f0996329c650858f000502ee0a7817f04b6095406a844d06b2070c05d417f8106053a06ac255049a053c041825b02c611343418687053605fc08f846b032e070c06a8c590002307c6348c9b193e328c0d984b5042d035662c8001183e31a464e8c9f194607941eb87ed096a4ddc06a8ca901fe39dc0b08ca70a2a31120e1c66d0ce60ff41a441978cda19cc0e1903102c6065c0e581c7000231a46278c9b0dee31120e1c08302c611340e48290832f065c653417f8ce205fc05d81cb038615ca05dc2c912820a5c197839318b2000460f8c69194a03ac13f80bb19460a861de807885371aec81e42978cda19cc1a38940829f1a0c12d85fd04ba2b8448d814f052d0a0e12d825d183d053e34386890506070c083814e852f406c14142938416) (ReplayFast.packedGroup 6 0x1e423b808784a2021a03cc00b04be3292016c02d00db097c005402d80161a0c343802d00da49240058083194a1a0c343839c80db00b40369307193d01b6651868301521a1c22a855d194900b603680a90006323c65180f5005a002c34286830c26094412c85d10bc600046348c9f054a10a40f284b508aa30e40cc8ca523ce05d462c81b1188901b600586bb06f500b600586bb005a11dc0368c9f0bc62a1a036c003001600b423b80a9191e328c07a86490b121a1434386bf00c212d42278c9d0caa012c212848d00da31641ef84e509561d946808215193500b66518ca500f200b464f4079801621542378c9d00eb116c054402d88aa00fa009c1a92075002e05b80b3001602a4009845908c232d2009c00b0152004c00186bb0d7e1974614845508b6309442a8c22801700b40598c250152002c611844f1851002e0168c2b00ea1a14343806900163044969900280171a14343841f005a02cc61280610006307400986bb0d7e02ec05e8051252a1974614842500f24a5c0568c17184e12cc0018c1d00ea004c324800b017e306c96d91610e82087c61040bf80660b04139400b80ea004c32480030d7e09ec3d78299032206b400540bd805a303c3428687083e12340018c1d0026192435f84ab07be17cc07e8c170eb20a941518c1910a6306a05dc5f7002500b601680b38026000c35d86bf260e1972016c0a90d0a1a0c343802d01661aa405c40b381521a14343841f016500b6054802d017611742298cb4817702cc054402d805a32dc34386830aba1a1c34280bd017632ca05ec589196a004c00186bf192603b43428687091a192423d84b31ebe4d543b383d50ebe11f2016c6850d0e01a435f802d00b602a403a801300061aec22b812718ba02f49aa8cb9006612ec06a8c71017e058c0b29003188d03560198c5d0006325403a80130c921a14344924b23d2001c4118caa817f31740018c95254e016c03a80130c924a1400386e719561d0441182c525b647a41398c8c817b1a1434380bb87be229205bc60f002501d603a801300061aec35f865d0c1e02a498380bb25521aec3418687016d02ee009860f00ea1aec3418687185602de2d0855c816732b46578457184502b615280d5183101e600192a701ea307203ac6bb0a36166c9488012807f183c0544013817600fc00192a700ea058c80686e70e8202fc1b6835d016602a40ed80bd053617f403c80ad016e192c34186870d12004c16982a5054e322463d8521022a05ec84f86aa80271a14009813515e902de05e80bb015202fc03a835d06da0a6c03c80ad0006039401f92a702c64034373874103b6320c0e182a5016e0b4c34a86a5002501e605d80a9000602f407285fd00ea00fc9538163201a1b8436d86df0166016c0ed82cd01fe01e464180b723463d4203cc1db016602ec0548075053602fc1ae803f00064a9c0b1900d0d06016c36f88f905961a2403c811509aa07440d740798d0602ec0548003017a03942fe8075017e0d740ed80b3007e4a9c0b1900d0dc21b6c02d86df01fe00ec08188f9180a314c03c80b682070b34101820503d20c8207fc2cb18a231c41dd864b0416047a072c257017d02b63418689051a281c8128a4c80f302ec05480750166076c34a80bd18a60a94325803f00064a9c0b1900d0dbe1d4405f805b0b4e471c2ec83f1085612d49288479035e05dc0a58c3c80eb02fc12b80bf0166000c01f92a7017602a40ed80bd0d061a1c34485fd00f2314c0728c6500ea04e436f86e1033a1c0c3769049186a24fc02c8107189a31041a5816526fd01e6343868902720a9407f864b00064a9c054866d0ce61aec34186870d7e1a240a08c5118ea053c1e8815318d60d340d983bb020e01e449f813b22be02b461981031f2e2b720a7cc5100b63f9c84f8c3f18e60a4c8084141833a0a9402d80030d061a242f580b70e121b7c37286e7065e1c743a080e902a60ee47f382d304fa05046b08c63186231546a4909f18b631848be80590375050661e8c4b0416427c62440ff80061a0c3438689190631746388139007602dc0ce832f01d2054c1dc8fe724ca311a05fc0ff0dce1d0436f80bd03b602ec01f80b30006098405485fd1946192c6548001054a4a9c02d86850cda19cc34480bf18b20b4c105827b194e40dc84f8c9b068e3f4c3c58c4481ff02f40ed80bb007e02cc0018261015217f407f8ca3254e1a1c3448075201a4b7401b8c9d08e2080409d40ff80064a9c0b1900d1c1a1b9c3a081fd00064a9c07f86830d12000415282d3020605044ed8a0682831a14341830d004e2bca081c6850d0630148e58af081ff016c05fc2cb059a1b9c3a086df19463164325820b1f9e32a4653909f193502ce001803f254e02ec05481db017a1a143418689148602fc13081fd0bfa000415280b30d12000c7068ca300b60a9462c81ef194e290c07f81030776326c0e6815f204a22ba07fc6830d0e2bfc57388bf15ee14ec7cb40bf8d061a245218003007e4a9c05d81db017a02fc15280ff07720d5c16c83550e7e1b8c2f5902481ff076c05e80bb007e02fc07f907102070cbc05b8689064a290a07fc003007e4a9c0ed80bd017602fc1528163201a1b9c3a082d506ba03fc341868914861a1454d87cf151503fe3448a43000600fc95381db017a02ec05f82a502c64034373874105aa)) (q (ReplayFast.packedGroup 6 0x17c40e1807f004e126409d409d81ce0434190406d813a020417881e107fe01b412d8f030c1209742e48d3304023bba0f0cf572409027604082e5002a06bc07381c3093e03da045c1e105790206303860d0c220dbc00a809d014e20949068081011618aa04ec15b0139085e03c8f7c842b009c07340a988c602a2109c44f0151083626980a884171154054420788a602a2102c4570151080e22c80a88403117405441fb88be02a20f9c4dd015107c622880a883df118405441eb8a5a02a20f4c4330151078e29280a881ab0f8406a41558d360552095c12b243507862de82b882e3136c0b841dda34605a2031c83500c63e220edc01501cd07567d880a8831f0fe405441339c5e1adc722403f87f600fa086c2fd05f604ca043c319031d006e00a801a8017445400582eb0d96188c32e862d04c6180c08681c28037021c00d81d182963fc407340878c0604640e1814f010e473a0c3c6270a9a43340c392790425072e1668b8b015107262f881ae83870bcc5fc41c185e6092a0ddc2f312350436179810c822b0bcc08a407f85e601fa0d7c2f3180906b6179861c834f0bcc137419985e61fd20cbc2f321e10646179885c831b0bcc447417f85e622220bec2f3157905ee1798a2a82ef0bcc551417185e6286a0b2c2f313e9057e17989e082bb0bcc580415385e630320a7c2f316f5052e1798ad0828b0bcc5e7414185e62f9209fc2f3175d04ee17989a2826b0bcc567413385e62922094c2f3156d049e179898c823f0bcc4ec411985e6302a082c0a909ba14942cb4103927602a207cd1ed01bd03de17989f881cf0bcc52240cf85e609bc78140cb870a45ea05fc253044502e618880488117014c054815b064e022c0f980ce814f112c05f80a7017e02e406e80cb01cd02e68d786cd07660b9493180b9014a03e205cc097015246bc1b786cd076623e45fc80b905ca498c1c98ddf12364634442810307f2486c32180f682072d5c557833514c503de05c8dfb002a377c5b983a3235e0dbc36683b311f2246c05f82e524c63f9c07b80f984ae03e207bc4ed11f202a407b80590aee3d8c09986b5020a18040b2864b1a8902fe36683b31bbe005417280bf24c603e405c8dfb127d03fe05e925881fb147c05440f58032184a076c26d23a50396660831103e22e4206ac5051149033e36285a1089a07040ae40c59a8211e405440bf809e465a017d1a3019d000e001802e817b000c8ce407b800601ea058c003257102660019324812f000c0a24093800620b2041c00326b902060018d5680df000c7a4406d8006089a027c0030529013600186c08093000c34040198c2217f4001913f0a92012428d801926de414c27680150d3e0134304806f00b202c46728577075606847ed84c9261e128c1b48e1f0d82183c027807d0d4630147d4808100da09c41e49074810330147d4806d04e205246df8df51bb236b46e687351bb901be001804d0c12006434f913f002a013c20685490a364dbc82984ed2336081c03781a11fb6387c03e81ab238a12a40c0818d090a207c11983930d46025c1be8a4480fb18f447c80e907a501be026840d236d013600c869f26de0134037862911fd01be00180190d3e13b49b780150c124cec340919d06c60c6c037838722ca01f47ed913f0a920134103863d0092013c28d90530d4630147d4806d04e200ac0a48dbf1ada373414081d480df000c00a80190d3e18248ce936f06c613b499d8681063644fc2a48ce50aee0eac264930f01b23e1a026c003002a0134304916480db09a4515402b9a32389c0b28dd88033103400c84ad0056020c1ae8551024a04a408c90cf0a12031404084af10de08e433d895d22da0864130402b881a006425680af0c1e000c308926d00321b3c360401985e617f431486bd041a18843128611002a301403680190056024c03781a10132301c5ee85f51309026631286210f7a02f2049c093147e4c9c52140938126127c5f84093a64e126c5fa406f8c422b2c3de8ace80572bcc57d849b140d006631486250c2200541ab936f00de07ec015809300321f4c13282291c9d01b63148611002a10343e1806d135249ac09f406d8c52184435e820d13c201b47c48adf125101b631486110bfa3014310809913e218944f3839300da0c4436b406d8c5218442fe8c05089a2d3c349862513ce00544ca89a305fa01b205ecbf50936290a040c40d010217f40d340bb876202a2045c0030116089a05cc0030d9a3d3a05bc7f1015102ce29f80a8815b090434e83110439021e1fc803e80f30fec054406d8cd24522016c0031e9d002e12b915c8007002c0368083000600b4341868704be11bc2fe82511952327c12388f480db01b465180a90006115422d8c9f042e3272001c02d00061aec35f865d010e002c342868300f2184c12f825104b217440598175194901e6005847700f1021e03c80ad005a002c00186bb0d7e11dc32e802d001619b43418086815b02b400586850cda19cc34186870d7e11b44088f630152129c2b1817d04a20d2447c80b9193902b6016800b00061a1435d86830d7e197405684770c26097c12882590ba200b40018c69195231146538ca3191e000415484c5037e03d411540b38016000c8f38c69191e00042148c38815b02b40058671196e4e1c2b840ad885600b400186bb0d7e1974005866d0d06) (q (ReplayFast.packedGroup 6 0x2c0048603007e13b4220802a8013006c00480f70282049c2fa81528057053c07b81cb02a5002601f800b0c06039c004802b024a03b40dd402b807e13b4012800b0c0601540158125021e00cc022800b001200fc12f8251025617c4843834500f9011601f804d001613b485a802b24f6173c2838125021e06ec22086030012370c07485f101560512019c6bd0b461af401f84ed024a00940058441216a00ac93d8055006600fc0058603001217c403e91d30b4215b411b40338016180c113402b804a015401f800b09da180c6728097006600c40928277200606ec0d591c9008a436c2f883ff032e00aa02ac03f09da002402a8e4b0326029409785830aee47240d580730192021a026c1fd064a039a012c01b001600fc20b84ed1b7a0de4012854d238a166402c8ce4804b0024367402181ce0024010807e803300240ae400b804a042c00480210295002601f80f90012002c00a809c8017018c00a808903010026005869d001202844bf40098012006408c8629001617c40e185fd009a473a00cc00b003217c40e180150126290c0d68fe50269024e0538015001617c40e18241031a02bc1ac809502f6024c51a4095812a024c013811e812b2b048d0815e812700fc0f980930af64b5c672409383c6164a004c0190012024c05381a681270d5c005869d007e13b404a910b014642c42688119012625a204ac03f00160254057824106b24b5c50b8ce4814f17f400540898be2002a004c00b0be2467c09e8025002a0b9407381c3001207f48288263248a0e4c844814a804b070c07b8015042900662fb800b8032002c07b80250c060062012c015038606bc24f80e68033006409480cf002a064405781148033005409480cf00320224012851b0376072407291f3032e015409340258c7a0ffc06b81bb035e029c01280f502f614a451a40f581ea06ba053cf3d014e066407ac03f09da14241f88413123e070a06bc1a70aca044c79e4019807e00642b280d681130ffc08c81af01ea16b401f857b0112442a07ac0cf037604a401f818d028a05040a980af0a5204ec8d9814f043603d209dc1450282049c0b68168819f04641ff813b019e070c0a99319029d033e09d812907fe18f41b680ce82770ffc01f81af023216b409d84170c4a0224253413b807e006409483ff023206bc00a81c302760b9431492268277464c0d683c502ca1932067c609019d035e01f801901ad04a607c803e81af035c30940e5844a053a051c0d91f2100fe0ed8145027e00fc8a58140807f00fc051803f02aa2b6c18e83251fe204a409d80e502f9055601f813f028a46640dd815902a904362cf804380f24cba01fc10d002a00fc021817f0303070c0e880e682ff04fc3048155828a08bc7ca410b9fe2076a01fc13f007e0054085817b09d613e430780fc8217440c01fc13f0c0600fc0e140ed80aa042a054c1e90151039630481c0815b06042bd8ce480f7080c7214049a11a33c41058cee800717ec2e6869b000619ec33e807a800701242e6824902aa0c4c5ac869b0cfe088c00140498b9a1a6c06a8048812f15dc65e857280c70054073802101420772010c043012e00540a081e102ba008403181268087086418880430042070c0ae812702a60464197801501ce03b41318dc914320ffc3188633048202b41c983bd077e0b440e981cf032a03940dd40ed80420574093838f071206041c983bd05920c940fe81a481cb0d74000404383b6010c27b860301c9010e301811903ba04fc0a9832f06420c94881830105fe199c33181fd00860fc49b6815d02fe06bc1ff91c30bb64d7c1ec81b881cb04fc00a80e702a60464010812702ba0634313831d03c20c4407680e503f206bc50c8263071228541c98141077e061c0e981ba8147377c051416582ca07cc0af417783de34a20b8cee91a5a081c779410b9fe204ec5608177078604d207cd06f00d902ae5e481af03d20ffc31e8ef906ba141c0dd81eb1e6d029e51a817114850296063818b239101ce4348f83090e20ec4274055834200860c98020809b063c0a74021835600840538b5d0156029402a8583009a161407c404d8042029c5ae80ab00aa160c05281cd009a434c10e8ce680ab460c2b984f30215013601080a716ba01541bf80970386160c65e85ab039a046491290d307da037c4c182c30cf2054c0a785ed07fe4c62010c01b00421b3c026819306fe053c0a0814500e615dc2b984c9261e0e3414781aa80e701540e184e909da04fc28e91068043064c1bf814f0452063402a81c3023200842769243027d00860398ae90aee15cc91290a3197a13242db81ab110a00841c68679051617b412783ca8453064c1148f4b029d08a600d8153044a0ffc326422784c617c40e4c119035e0ffc8174087871e0e340e6915080ab180c0e48b5d0326015467086cf0b0a160c99481ab014a037c1358087071e277c33f83170aee222c98a41c98392180c2e883ff023216b411d9220844b054c26d814080ab064c40b91830ae6025433d83eb0c4e042c11280550b9d088e31484aa82fb05f410fc0fd1f290876279857681470204366821d01460e7c086421d8102086600a81e183ba039a0e8c02701ed01b6040806d06ae05a400a80812346039a086c01503a101b6036882480ff3fc40a5406d802a0204073808105ca01b48d18ff1064a) (ReplayFast.packedGroup 6 0x426c77484b11e0200f40fb81b51c61003e01a8259001201440078035005e001c2a980150d6217ec3038449016e0eb4417802d2495014612a8034801f005c2588ebb001e026c76e400f812a00ec00082a500be001c0178041011a068c00781731bc900ee124803580121834004802f000e154c2fd8607006a4c1c5e480671e0500d6004803500b617ec72d8d2d007607940288e3080cf01bc774405b800e05e401740519a5a3bcc02080eb00e21b7c7e08066806b000412880091cb600bc0038553008234b402d86af049a17ec3038ebb06524a1436f86e10eba1bb40498ef3016e01a420f882f091a08b46c6808f00a24d8c01a80e31df60f541f184bb08fe025c31e8f4112d1025e11e80b904f218f44b44093a2e63d8c03b80991e063bec11e81f506760aa48768de5037a3b72003c0090bf6002400380890c1a024c04b8f0317923ba4303806e812f133c322409381ba1122037c0bf00f2079a003c0091dfe3bcc10181f11a5a3ba412e8ebb00de181c128825926c6000472d8efb000e024c16380971dba0b1415f8f031d4e25a42ea92d8812700247798eff040634b4017860704a2096472d81f11dd24d8c77d800701b200040f2802904ba3aec1978e3102c203c40008de511b606c416282211e05001e00b809d065e12ec77f82031a5a097475d8001054a010471880f1000e379446d851110720ed40e28e16800f005c07884bb03ca0a94030863f1dba024c00387b70c99027677f82031a5a097475d8001005e0b1c3978f6d1c624b3c0b78de4812f0a94049809581e238c2049c72d05b602360d98e3080df002477f82031a5a183412e8d8d1d76096472d8251000207941f980678f6e18f4781402f801200bc77f802100ce3bcc10181f11a5a3ba48f3828904ba3634306825104b2099c75d80011cb6046c78140678042019c0988d2c80cf00840178eff03f62f24774402f801200540238ee90d5e00bc02086070bf6426c899910b011612a405e893e805f005402088ab008e02dc8f3825904ba36341288e5b1d7600bc00040478746370400486af0b8e01ba020ce3100b200540208d2d02c605ac83e8eff00ce041c05b9003021e0ff406d8ce522ea110a020c0090c22002400a80470126058c020854b24b204e40848110808300240b18095008e37a475d91e71b1a486c0708de50126157c2838ee9008217ec12882590262000472d8ef303ca10a415283f307ae02340a18230812b00540b180930012041c92c854f2036031c90d40938012005471881631dfe059c6f2901b20a633fc066806480ff42440cf40538012183400a805307e200fc03f8bd680a7005c5f1803f17ae2bbc51a885f00a6278c0ff88ad059a10bc1de8f45056a08340f6874b0b82169c2d4863880a700245f1803f17ae014c04a8125012646dc0a38b61031e35a204ac03f17262f5c03c807f801217ec8e38bda80a728d44ba805300fa24f407e8bb880a7005c4ba8aef00a601fa044cbc9222d014e0048be31772154c01f8bd70bf60dcc0448bdb00a607a41f8818f1dea1f3420e8b60811300242fd8bdb0c0e2f8c5eb91c700ea25ac5ef407f80fe022404a809717b6002443191a3150a17bc13a40978126253c0568594812b00242fd89108127024c47e81e31209024e0f580948113005c44b85d1041e022404980b503d202560598bb88127005c44b85d1041e022404980950012005c00f828900ca032406380fb076a097c080409599de07bc72140938a36030c71e81fb19dd022604081e9179a01345dc40818266002203fc00900fe22ac04381d3145a008451e805903d607a40404087802e282203fc0090bf6002403f8607147501fe0048017147a282404381d7146a01fc00485a70aa619dc88740878b4e021c51a80090aa616fc1f885090cee01fe1b9807e810f006c5218009145a18440824081841e04ca03fc35b001101f600b8b8900c62e4c02c8ae703ae0024082860d1759018e00480630c22002400a8a2714e6181c5cd85fb17463fbc4e8807d03aa2d4a03ec0090d8a00b2031c009002a018c8b8813880c700245c9860d17122eb400b80090c22078c0818ae680af0d7c004401780120dbc0048611002d014e8e380a903e62f5a00bc053002e01e4031803f22962f0200bc0090d8e451400b89d100fe008400b8ba3093e015a029c0090d8e451400d80170042015c03e8053173e273401f849f172d014e00b807d1712002403181f300fa005c01080530a3602a45d1407f8c0e2e6a03ec00900a6146c27f40638012181c0048063002e2e4c029851b043e13fc03c8bb080e7395c67c82011cb501b603c91c680af015c00a803f1475018e00483270101015e02b80598c22002202bc009002a015c4558327146a043400a8017144d015e004801700a6058c036855e80ab28d45408fef17a501360f98596802f00240298507002d00fe3038008802f0024029801704ba1adc4c54017801217ec02986b7007e153c00b8553041e02da01fc0090d8e014c35b854f0aa63e6c90d8009009a056c029854f007e1adc2fd86af0d8e3e6c00b80b7088e02640588083079e45141c191c8809b00240298553231a02ba022d09b016d00fe004850700a500ce41780b680572b9c09b8056804b00240298896804317ec004401b8c1a002200cc0090a96002e67f8009802a008400a8019004a)))) (q (q (ReplayFast.packedGroup 6 0x3400380a7007e00140058bc90046000c25c803d083e12341028de301de080400d8163065e01c47dc86df1c2a1d742b68ef10902473c05f4023800612e40068007014e08146f180ef007a058c1978ef7037e008c0148fb903ee385415780c71d4900a6034882f000608140038015006e00e421280e31116362400985788047000c25c80ef000e029c1028163001a482c76c8249056a030472c400b800603bc00380a7040200340358163012a02dc6f08449260e026484d84b11dde0c4477680c9037e482c76b8249056a03040394005800e05cc00f40018036001c00f803d014e000484d800b0006008c26480291a520114695803f083e123442287610ec61c1437a8173007e0034197816319aa3f0c6718007014e00f420f848d002a33a407981b1114a40ec0a6819d0352001404f8cc48053000400f8007001a02540ba8029006602aa014c007003e05d4014800c8047003482580031a22028c0b180df261e055c0e3920b04a200341978d3319d2349466a8ce3097203cc15a82428003000400d863c800300c412c8031003e092412a8d1b001a0004152805f1a6634c42628007014e0cbc67480f1036a06dc0ca875f00463d8c10484471a56349c1ea8859000500c6006832f0062097467c8d311a660934262800100be079415982310e5a33a40da81a301e6000a018c007003e00c40bc8d32806300fc003801f014e003404a832f006234c41308d1b098a0aa401d833f068233a404c8d2501e206d408b83bb03361d241cd403b8036001c00f803d014e058c66a803b00de349a01dc1bf00ba0aa4262800d065e2f24694851502a21c1419481a280670c4412883488063007c0bc800680530944905401f80b200c42de801f005100c601f8059001a005443980d28053001c2af800d002a339404880d2803f003400a8d1101a5003600d8007006200fc0538021014200f40068bc5008e2fb2006c00d007e001c018803d014e0084014801f000602dc034816101b603647e98645001200cc00080a10172481a019c021001a001c01880a700ee00f400f803f0076058406c8033048900ee01f80070062029c03b803d003e01a405b4031a0a6003200fc00d000e016400f4029888e112401880db02c1007e0ba9256801b00fc02c8029001a014c00f81d90076255400d805300822a7201dc00d00b2006c014801f00a60764003851b009a2f3200fc059000e007c5e0851b11fa00f40218b88803f0124006805900a600ec01080070a3607a4025803d121a22cc7f788a30036246400f81f30c5202a420e83f1236e02b4717404b801a0164025801b00a601045d6404b801a01648a5805280930164014800d000e146c00a8a3b13fa0124455803d07290126029801503b22554516403b80b200ea023c04900f2011a024c0070a363df4023cb93173e01060f98002807700ec01080070a362fb4488803d1746085c5e2403b805200840068a95178a014c0ec89548053023c003851b0052013c03380a7007a085c046402980a200840a4800700824664046809309da07a40408de2803f001c01e80930242000a006c015000e00ec00680a10271003600380a5001a00540508046801b0084003800d014a025c543400d801a001c05280b6801b001c05080a523ce00ec00a8182800f000c02c80068017028c89c4007803e00fc010801b002a01940058bc90092003410581ef0b2234a412e82511d72000402f80070202030c77b81b50052026c83d8ef88053192c02a81de800f001c047400d804201945e4804901e6007c01f801b1dea018425a80cf04ba012c12c82511d7a3974006800103ca099c0428163005201d483d87871dbe3dfc75481b31f5901d606d84d1013605847828edf1bce14543834065804201d403240b98b1e014a03ac02100ea082c77284492136167406b401f8042016405c801f019a01d41058ee501ae1122066c01f00420164032c03f00363bac1098ef501121124267806f1e0d007e010805900ca0944000801f04b2097401f801b04120124066820b148d0336079805f065e3ae472c82a5058e1cb41f98d8926c63bc425981a3036205bc6f1406581ba033c10481771de9007e05c80590042005403280d1003e033206ec0dd00ea07bc69340dd9dd6080469740d784163b942668eed0b16014a067c20b040a34ba066c0cd1a5e08041028eeb20e63bd2066c07503de082c69390731a5102067b182f880f7020403d81ef041634da040cd3b1e2a080c78e407b9a7a081478b40499c66082c7174009801207bc1028080805733c403d8e48802f005c015400980920022065c0170245032600b8210818f005c06540c3802e0612032c065001102f620880088173047400440b5802e0aea04dc017013502ce00b88428163005c4d540af802e1f1a056c017112d02ae00b8f92814f156c00440a58aaa0022050c559001102763598008812f1b1400440958d360022049c54f0011023e00b8aea811b005c573407d802e0eba033c0171185016e35b800880a3005c527404f802e2bd2020c01715f100f62a980088077152c004403580fa257a017c3730011003e03e8890800f078c0294003801218440048015005e001c2a98035001e00ec02d81710d62181c1d6882f2496013c001403b806a3dbc00480511d76025401d8001054a00d401780070aa601042fd90690892) (ReplayFast.packedGroup 4 0x1fc0008029016600240108013001a02bc05880cb03d606240158e451c061e2c74e402b83d207ac6a74001a0b20002014c25f0001009e04e80008047095c000401f80b60002009c25b000100361278000801300bc0004007801200aa002c0570001000e000805b0189000600d8003001a000405e8021000e028401f8095002a03fa001c001000a001c052801300f2000401f8021000e029431e80bf1a6608040014013802600fc0108015003e300c5fb89f7123e290a00fc0130002008400380a5003e02d49838021005200fc01189ed238e27a2011c001007e008400380a5004e2f045f68023009d00a60008007014a00540438a3d132e28b4011c2cd03d23ae200fc001007e001c05080a5002a007c6e08eee803f00fc01080228027000404b802d0002008431e8005007e001c052801f0026008e11f80be803f01e40964013801a02f400380a5012e3bbc016841e800b003400080bd002a289c002800d0002025c01f8021017a001c0528b8917362e8c0f4863d03ce3be40168bc901763bba005c06312c100160068001017a00fc4f240018042001c00f80a7003600040028003040a002c5e480130c7a3be2009c007003e029c000803f007a00140058069105e2f240018205002a008c01b8039084a038c4458d89002615da011c01f0002)) (q (ReplayFast.packedGroup 3 0x2eb2006c00b00360032005c0030046004c02c801f000e002c0008007007e24f45cd400b800200fc002800900da02340058b9303e63d142cb81d9002e226c3d1841f01163caa005c00100163fbc539400380b2001c0018e6d00da00fc004890c801b002448c4003800200fc5cd849f000200fc5cd802300260164004800b00224de400187a30781002e000800b13a21e8c05d91c6800f000402c8009007e22ac51d8a271cda0e42001c00f0003016400480190002007c01080890052009400340018032007c0108089007e00a400080270106000c42480d5126d00060028059003e44ec000807d00fe00a403d4001a276) (q (ReplayFast.packedGroup 2 0x14488400180022e8a002ce6d0085000e000803f000a001c01380590036002c0018a8b14de169c03c91ab123e2984016899c8007002c00180230026006c02c803f000e00345fb8fef0086000401a87a313990036000800d0016000c00d8059007e003c5cb801d16cd003e000801b00b2002c28c800309fe) (ReplayFast.packedGroup 0 0x2c8015007e0084002800300010016004800317da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31808 : (runProg 6 (evenMask 217) (s31808,get4 s31808 0) p31808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h80 h84 h94 h104 h107 h109 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s31808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4467 u63 63) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z885 u20 20),(R (R Z5339 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1734,Z5866,Z1734,Z1734⟩,⟨(R u116 Z2704 116),(R Z7273 u104 104),(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1082,Z5491,Z1082,Z1082⟩,⟨(R Z1895 u45 45),Z6426,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7588 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4886,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R (R Z5652 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2164,(R Z6801 u104 104),Z2164,Z2164⟩,⟨Z3390,(R (R Z7760 u28 28) u104 104),Z3390,Z3390⟩⟩,⟨⟨Z599,(R (R Z5050 u63 63) u127 127),Z599,Z599⟩,⟨Z1484,(R Z5756 u107 107),Z1484,Z1484⟩,⟨(R Z2426 u63 63),Z6978,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4542,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z906 84),Z5376,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1760,Z5994,Z1760,Z1760⟩,⟨(R u126 Z2812 126),(R Z7407 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z270,Z4782,Z270,Z270⟩,⟨Z1129,Z5509,Z1129,Z1129⟩,⟨Z1957,(R Z6546 u28 28),Z1957,Z1957⟩,⟨Z3071,(R Z7633 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u74 Z477 74),Z4927,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5674 u107 107),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2245,(R Z6834 u104 104),Z2245,Z2245⟩,⟨Z3488,Z7793,Z3488,Z3488⟩⟩,⟨⟨(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R Z5221 u63 63) u127 127),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z675 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1581,Z5781,Z1581,Z1581⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z7018,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z4042⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4594 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z5415,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1794,Z6182,Z1794,Z1794⟩,⟨(R Z2874 u117 117),(R Z7467 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4836,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R (R Z5571 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1995 7),Z6719,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7696 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z493,(R (R Z4978 u63 63) u127 127),Z493,Z493⟩,⟨Z1384,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1384,Z1384⟩,⟨Z2261,Z6856,Z2261,Z2261⟩,Z3550⟩,⟨⟨(R u7 Z725 7),Z5266,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7203,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4671 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1017 84),Z5461,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1836,(R Z6338 u80 80),Z1836,Z1836⟩,⟨(R u57 Z2940 57),Z7531,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z334,Z4857,Z334,Z334⟩,⟨(R u84 Z1215 84),(R Z5608 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2052,Z6761,Z2052,Z2052⟩,⟨Z3352,(R Z7738 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5020 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1430,(R (R Z5737 u63 63) u127 127),Z1430,Z1430⟩,⟨(R Z2291 u107 107),Z6906,(R Z2291 u107 107),(R Z2291 u107 107)⟩,Z3665⟩,⟨⟨Z783,Z5296,Z783,Z783⟩,⟨(R u65 Z1694 65),Z5850,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2644 116),(R Z7249 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4336 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4479 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z890 u20 20),(R (R Z5351 u63 63) u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1744,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z7283 u104 104),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4729 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5495 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u109 Z1908 109),Z6446,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7592 u28 28) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4891,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1265 121),(R Z5659 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2183 u110 110),Z6810,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3428,(R Z7767 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z625 u45 45),Z5054,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2454,(R Z6994 u28 28),Z2454,Z2454⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4554 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z915,(R Z5384 u107 107),Z915,Z915⟩,⟨Z1764,(R Z6010 u104 104),Z1764,Z1764⟩,⟨(R u126 Z2818 126),(R Z7440 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z289,Z4797,Z289,Z289⟩,⟨(R u7 Z1139 7),Z5530,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6566 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7648 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z481 74),Z4935,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u74 Z1322 74),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2249,(R Z6841 u28 28),Z2249,Z2249⟩,⟨Z3498,Z7804,Z3498,Z3498⟩⟩,⟨⟨(R u74 Z683 74),Z5245,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1590,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z7175,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4607 u107 107) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5429,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z1816 u107 107),Z6222,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2878,(R (R Z7479 u80 80) u104 104),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z321 71),(R Z4840 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R (R Z5580 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6723,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3304 126),Z7705,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z503,Z4989,Z503,Z503⟩,⟨Z1391,Z5710,Z1391,Z1391⟩,⟨Z2279,Z6860,Z2279,Z2279⟩,Z3611⟩,⟨⟨(R u71 Z748 71),Z5271,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1650,Z1650⟩,⟨(R u116 Z2598 116),(R Z7210 u104 104),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4266⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4683,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5466,Z1046,Z1046⟩,⟨Z1848,(R Z6362 u28 28),Z1848,Z1848⟩,⟨(R u57 Z2947 57),Z7538,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4863,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),(R Z5623 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2083,(R (R Z6783 u28 28) u80 80),Z2083,Z2083⟩,⟨Z3359,(R (R Z7743 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z555,(R Z5027 u107 107),Z555,Z555⟩,⟨(R u84 Z1434 84),Z5741,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u109 Z2332 109),(R Z6912 u104 104),(R u109 Z2332 109),(R u109 Z2332 109)⟩,Z3691⟩,⟨⟨(R u1 Z819 1),(R (R Z5302 u63 63) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1701 65),Z5854,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,(R Z7254 u28 28),Z2651,Z2651⟩,(R (R Z4368 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4499 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,Z5361,Z895,Z895⟩,⟨Z1751,Z5962,Z1751,Z1751⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z7304 u80 80),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4741,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5500,Z1114,Z1114⟩,⟨Z1928,Z6502,Z1928,Z1928⟩,⟨(R u57 Z3022 57),Z7597,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4897 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R Z5663 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2198,Z6818,Z2198,Z2198⟩,⟨Z3445,Z7772,Z3445,Z3445⟩⟩,⟨⟨(R u109 Z632 109),Z5202,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1499 u125 125),Z5772,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2472,(R Z6998 u28 28),Z2472,Z2472⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),(R Z5399 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,(R Z6042 u80 80),Z1771,Z1771⟩,⟨Z2828,(R (R (R Z7448 u28 28) u80 80) u104 104),Z2828,Z2828⟩⟩,⟨⟨Z293,Z4811,Z293,Z293⟩,⟨(R u7 Z1146 7),(R Z5542 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1977,Z6614,Z1977,Z1977⟩,⟨(R u116 Z3114 116),Z7656,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u74 Z485 74),Z4950,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1358,Z5693,Z1358,Z1358⟩,⟨Z2253,(R Z6845 u28 28),Z2253,Z2253⟩,⟨Z3505,Z7822,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z710 7),(R Z5249 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1602 u127 127),(R Z5796 u107 107),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2535 121),(R Z7191 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5444,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1820,(R Z6294 u80 80),Z1820,Z1820⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7508,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4845 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1202,(R (R Z5586 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u71 Z2023 71),(R Z6749 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,Z7714,Z3317,Z3317⟩⟩,⟨⟨Z518,Z5000,Z518,Z518⟩,⟨(R u84 Z1422 84),Z5715,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2283,Z6866,Z2283,Z2283⟩,Z3642⟩,⟨⟨Z768,(R (R Z5276 u63 63) u127 127),Z768,Z768⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z5839 u117 117),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2613,Z7223,Z2613,Z2613⟩,Z4306⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4691 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1070,Z5471,Z1070,Z1070⟩,⟨(R u116 Z1858 116),(R Z6382 u104 104),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2952 121),Z7543,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4867 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1226 84),Z5638,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2119 121),(R (R Z6788 u80 80) u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3376,(R Z7748 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u74 Z575 74),(R Z5038 u117 117),(R u74 Z575 74),(R u74 Z575 74)⟩,⟨Z1439,(R (R Z5746 u63 63) u127 127),Z1439,Z1439⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z6936 u28 28) u80 80),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3729⟩,⟨⟨(R u65 Z847 65),(R Z5308 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5858 u117 117),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7259,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4510 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z5369 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,Z5978,Z1756,Z1756⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7358 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z265,Z4772,Z265,Z265⟩,⟨(R Z1124 u94 94),(R (R (R Z5505 u63 63) u117 117) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6530,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),Z7608,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u74 Z470 74),(R (R Z4902 u63 63) u127 127),(R u74 Z470 74),(R u74 Z470 74)⟩,⟨(R u121 Z1280 121),Z5669,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2210 u171 171),Z6828,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3470,Z7781,Z3470,Z3470⟩⟩,⟨⟨(R u109 Z644 109),Z5209,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1574,Z5777,Z1574,Z1574⟩,⟨Z2486,Z7005,Z2486,Z2486⟩,Z4022⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z945 84),Z5406,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1788,(R Z6062 u28 28),Z1788,Z1788⟩,⟨(R Z2851 u63 63),(R Z7453 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z298,(R (R Z4825 u63 63) u127 127),Z298,Z298⟩,⟨(R u71 Z1163 71),(R (R Z5550 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1987 7),(R Z6654 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3120,(R Z7690 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u74 Z489 74),(R (R Z4965 u63 63) u127 127),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1373,(R (R Z5697 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2257,Z6850,Z2257,Z2257⟩,⟨Z3524,(R Z7833 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z719 7),Z5256,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z7195 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨Z88,Z4662,Z88,Z88⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5449,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1827,(R (R Z6310 u28 28) u80 80),Z1827,Z1827⟩,⟨(R u116 Z2917 116),(R Z7524 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4849,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),Z5598,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2042,Z6756,Z2042,Z2042⟩,⟨Z3326,(R Z7734 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z540,(R (R Z5011 u63 63) u127 127),Z540,Z540⟩,⟨Z1426,Z5732,Z1426,Z1426⟩,⟨Z2287,Z6878,Z2287,Z2287⟩,Z3649⟩,⟨⟨Z777,(R Z5283 u107 107),Z777,Z777⟩,⟨(R u1 Z1666 1),(R Z5843 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2634 u52 52) u179 179),Z7237,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4707 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1075 u117 117),(R (R Z5477 u107 107) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1866 u104 104),(R Z6410 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z2957 121),(R Z7557 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4873 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R (R Z5646 u63 63) u127 127),Z1235,Z1235⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6796 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3384,(R Z7753 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u74 Z587 74),(R Z5043 u117 117),(R u74 Z587 74),(R u74 Z587 74)⟩,⟨Z1461,Z5750,Z1461,Z1461⟩,⟨(R (R u109 Z2347 109) u125 125),(R Z6942 u80 80),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3756⟩,⟨⟨(R u65 Z856 65),(R (R Z5312 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1724,(R (R Z5862 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u116 Z2700 116),Z7266,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z4443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4468 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z886 u20 20),Z5340,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1739,(R (R Z5867 u63 63) u127 127),Z1739,Z1739⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7274,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1088,Z5492,Z1088,Z1088⟩,⟨(R Z1897 u45 45),(R Z6430 u104 104),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z401 1),Z4887,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 Z1248 57),Z5653,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u74 Z2166 74),Z6802,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3422,(R (R Z7762 u28 28) u104 104),Z3422,Z3422⟩⟩,⟨⟨Z620,(R Z5051 u117 117),Z620,Z620⟩,⟨Z1485,(R (R Z5757 u107 107) u117 117),Z1485,Z1485⟩,⟨(R u109 Z2429 109),Z6988,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4546,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z5378 u117 117),Z908,Z908⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨(R u126 Z2813 126),(R (R Z7413 u28 28) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z271,(R (R Z4783 u63 63) u127 127),Z271,Z271⟩,⟨(R u7 Z1132 7),Z5519,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1960,(R (R Z6550 u28 28) u104 104),Z1960,Z1960⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z7639,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z478 74),Z4931,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R Z5676 u107 107) u117 117),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z2246,Z6835,Z2246,Z2246⟩,⟨Z3489,(R Z7798 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5233,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1582,(R (R Z5782 u63 63) u127 127),Z1582,Z1582⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z7027 u104 104),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4596 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R (R Z5416 u63 63) u127 127),Z958,Z958⟩,⟨(R Z1813 u107 107),Z6190,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7469 u80 80) u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4837 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),Z5575,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6720,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3301 126),Z7697,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z496,Z4979,Z496,Z496⟩,⟨Z1386,Z5705,Z1386,Z1386⟩,⟨Z2262,Z6857,Z2262,Z2262⟩,Z3551⟩,⟨⟨(R u71 Z742 71),(R (R Z5267 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5809 u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7204,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4672 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1023,Z5462,Z1023,Z1023⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6346 u80 80),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u57 Z2941 57),Z7532,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4859 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,Z5611,Z1217,Z1217⟩,⟨Z2053,(R Z6769 u28 28),Z2053,Z2053⟩,⟨Z3353,(R Z7740 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z546,(R Z5022 u107 107),Z546,Z546⟩,⟨(R u84 Z1431 84),Z5738,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2292 u107 107),(R Z6907 u28 28),(R Z2292 u107 107),(R Z2292 u107 107)⟩,Z3670⟩,⟨⟨Z811,(R (R Z5297 u63 63) u127 127),Z811,Z811⟩,⟨(R u65 Z1695 65),(R (R Z5851 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),(R Z7250 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4486,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z891 84),(R Z5354 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1746,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1746,Z1746⟩,⟨(R u116 Z2709 116),(R Z7284 u104 104),(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4730 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,Z5496,Z1105,Z1105⟩,⟨(R Z1920 u117 117),(R Z6454 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3018,(R Z7593 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4892,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u121 Z1268 121),Z5660,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,Z6811,Z2191,Z2191⟩,⟨Z3430,Z7769,Z3430,Z3430⟩⟩,⟨⟨Z628,(R (R Z5055 u63 63) u127 127),Z628,Z628⟩,⟨(R (R Z1496 u94 94) u125 125),Z5768,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2459,(R Z6995 u28 28),Z2459,Z2459⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4556 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R Z5388 u107 107),Z917,Z917⟩,⟨Z1765,Z6014,Z1765,Z1765⟩,⟨(R Z2821 u117 117),(R (R Z7444 u28 28) u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z290,(R (R Z4798 u63 63) u127 127),Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R Z5531 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6582 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u116 Z3102 116),(R Z7651 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨(R u74 Z482 74),(R (R Z4936 u63 63) u127 127),(R u74 Z482 74),(R u74 Z482 74)⟩,⟨(R u74 Z1328 74),(R Z5689 u117 117),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨Z2250,(R Z6842 u28 28),Z2250,Z2250⟩,⟨Z3500,(R Z7808 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5246 u63 63) u127 127),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1591,Z5786,Z1591,Z1591⟩,⟨(R u57 Z2515 57),Z7179,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4614 u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1002 84),Z5431,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1817 u107 107),Z6230,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2888,(R (R Z7480 u80 80) u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),Z4842,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1191,(R Z5582 u117 117),Z1191,Z1191⟩,⟨(R u71 Z2019 71),Z6724,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3305 126),(R Z7707 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z512,(R (R Z4990 u63 63) u127 127),Z512,Z512⟩,⟨Z1392,Z5712,Z1392,Z1392⟩,⟨Z2280,Z6862,Z2280,Z2280⟩,Z3613⟩,⟨⟨(R u71 Z749 71),(R Z5273 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5814 u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2599 116),Z7211,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4291⟩⟩,⟨⟨⟨Z141,Z4686,Z141,Z141⟩,⟨Z1051,Z5467,Z1051,Z1051⟩,⟨(R u116 Z1852 116),Z6366,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7539,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4864 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1223,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1223,Z1223⟩,⟨(R u57 Z2086 57),(R Z6784 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,(R Z7744 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z564,(R (R (R Z5028 u63 63) u107 107) u127 127),Z564,Z564⟩,⟨(R u84 Z1435 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u109 Z2334 109),Z6913,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3692⟩,⟨⟨(R u1 Z823 1),Z5304,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5855,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z7256 u28 28),Z2656,Z2656⟩,Z4416⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4502,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z897,(R (R Z5362 u63 63) u127 127),Z897,Z897⟩,⟨Z1752,Z5966,Z1752,Z1752⟩,⟨(R u116 Z2713 116),(R Z7322 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4746,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1118,Z5501,Z1118,Z1118⟩,⟨Z1931,Z6506,Z1931,Z1931⟩,⟨(R u57 Z3032 57),Z7601,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4899 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5665,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2204,Z6820,Z2204,Z2204⟩,⟨Z3446,Z7775,Z3446,Z3446⟩⟩,⟨⟨(R u109 Z635 109),(R Z5204 u117 117),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1553,(R (R Z5773 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7000 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4570,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z5401,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z6046,Z1773,Z1773⟩,⟨Z2829,(R (R Z7449 u28 28) u80 80),Z2829,Z2829⟩⟩,⟨⟨Z294,(R (R Z4812 u63 63) u127 127),Z294,Z294⟩,⟨(R u7 Z1148 7),Z5545,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1981 7),Z6630,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u116 Z3115 116),Z7659,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4951 u63 63) u127 127),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5694 u117 117),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2254,(R Z6847 u28 28),Z2254,Z2254⟩,⟨Z3506,(R Z7823 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z713 7),Z5251,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1603 u127 127),(R (R Z5798 u107 107) u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2541 121),(R (R Z7192 u28 28) u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4114⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4650,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u84 Z1008 84),(R Z5445 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,(R Z6298 u80 80),Z1822,Z1822⟩,⟨(R u116 Z2905 116),Z7518,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4846,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1203 u20 20),Z5588,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2036,Z6753,Z2036,Z2036⟩,⟨Z3318,(R Z7723 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z519,(R (R Z5001 u63 63) u127 127),Z519,Z519⟩,⟨Z1423,(R (R Z5716 u63 63) u127 127),Z1423,Z1423⟩,⟨Z2284,(R Z6869 u104 104),Z2284,Z2284⟩,Z3644⟩,⟨⟨Z770,(R Z5278 u107 107),Z770,Z770⟩,⟨(R (R Z1658 u80 80) u94 94),Z5840,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2629,Z7227,Z2629,Z2629⟩,Z4308⟩⟩,⟨⟨⟨Z163,(R (R Z4692 u63 63) u127 127),Z163,Z163⟩,⟨(R Z1072 u117 117),(R (R Z5472 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1859,Z6390,Z1859,Z1859⟩,⟨(R u121 Z2953 121),(R Z7547 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4869 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1227 84),Z5641,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z6789 u80 80),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3378,(R (R Z7749 u28 28) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u74 Z576 74),Z5040,(R u74 Z576 74),(R u74 Z576 74)⟩,⟨(R u84 Z1440 84),(R Z5747 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),(R Z6937 u80 80),(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3750⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1718,Z1718⟩,⟨(R u116 Z2697 116),Z7261,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4423⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4512 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),Z5371,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,Z5982,Z1757,Z1757⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7359 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z267,Z4774,Z267,Z267⟩,⟨(R Z1126 u94 94),Z5506,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6534 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),(R Z7613 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u74 Z472 74),(R (R Z4903 u63 63) u127 127),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨Z1282,Z5670,Z1282,Z1282⟩,⟨Z2242,(R Z6829 u28 28),Z2242,Z2242⟩,⟨Z3471,Z7783,Z3471,Z3471⟩⟩,⟨⟨Z646,Z5210,Z646,Z646⟩,⟨(R Z1578 u63 63),(R (R Z5778 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2501 u104 104) u110 110),Z7008,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z4030⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z947 84),(R (R Z5407 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1790,(R Z6082 u104 104),Z1790,Z1790⟩,⟨Z2858,(R Z7457 u80 80),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z314 7),Z4828,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1165 71),(R Z5553 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1990 7),(R Z6674 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3200 126),(R (R Z7692 u28 28) u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u74 Z490 74),Z4972,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨Z1378,(R (R Z5701 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2258,(R Z6851 u104 104),Z2258,Z2258⟩,⟨Z3545,(R Z7836 u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5257 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R (R Z5803 u107 107) u117 117),Z1614,Z1614⟩,⟨(R Z2556 u117 117),(R Z7198 u80 80),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4236⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4666,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5452,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1829,(R Z6326 u80 80),Z1829,Z1829⟩,⟨(R u116 Z2922 116),(R (R Z7526 u28 28) u104 104),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4852,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1209 84),Z5602,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2044,Z6757,Z2044,Z2044⟩,⟨Z3327,(R Z7735 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z541 u107 107),Z5015,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1427,Z5733,Z1427,Z1427⟩,⟨Z2288,Z6880,Z2288,Z2288⟩,Z3651⟩,⟨⟨Z779,(R (R (R Z5284 u63 63) u107 107) u127 127),Z779,Z779⟩,⟨(R u1 Z1672 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2635 u52 52) u179 179),Z7244,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4322⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4708 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1076,(R Z5479 u107 107),Z1076,Z1076⟩,⟨Z1871,Z6414,Z1871,Z1871⟩,⟨(R u121 Z2961 121),(R Z7558 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4874 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1239 57),(R Z5648 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z6797,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3385,(R (R Z7754 u28 28) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u74 Z588 74),Z5045,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5752 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2401,Z6955,Z2401,Z2401⟩,Z3757⟩,⟨⟨Z859,Z5325,Z859,Z859⟩,⟨Z1726,(R Z5863 u117 117),Z1726,Z1726⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7267 u104 104),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4474,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z5348 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1740,(R (R Z5868 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u116 Z2706 116),Z7275,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z189,(R (R Z4726 u63 63) u127 127),Z189,Z189⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5493 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u109 Z1899 109),Z6434,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4888 u63 63) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1250 57),Z5656,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u74 Z2171 74),Z6803,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3425,(R Z7763 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z621 u45 45),(R Z5052 u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1487,(R Z5758 u107 107),Z1487,Z1487⟩,⟨(R u109 Z2431 109),(R Z6992 u28 28),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4550 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z909,Z5380,Z909,Z909⟩,⟨Z1762,Z6002,Z1762,Z1762⟩,⟨(R u126 Z2815 126),(R (R Z7418 u80 80) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z287,Z4787,Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5523 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1969,(R Z6554 u28 28),Z1969,Z1969⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7645 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z479 74),Z4932,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R Z5677 u107 107),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2247,(R Z6839 u28 28),Z2247,Z2247⟩,⟨Z3491,Z7799,Z3491,Z3491⟩⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R Z5234 u63 63) u127 127),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1584,(R Z5783 u117 117),Z1584,Z1584⟩,⟨Z2507,(R Z7028 u104 104),Z2507,Z2507⟩,(R (R Z4048 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4598 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R (R Z5417 u63 63) u127 127),Z969,Z969⟩,⟨Z1814,(R Z6194 u28 28),Z1814,Z1814⟩,⟨(R Z2876 u127 127),(R Z7470 u80 80),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z4838,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R (R Z5576 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1997 7),(R Z6721 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3302 126),Z7701,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z497,(R Z4982 u107 107),Z497,Z497⟩,⟨Z1388,(R (R Z5706 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2264,(R Z6858 u104 104),Z2264,Z2264⟩,Z3608⟩,⟨⟨(R u71 Z745 71),(R Z5268 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1639,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1639,Z1639⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7205 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4674,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,(R (R Z5463 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1846,Z6350,Z1846,Z1846⟩,⟨(R u57 Z2945 57),(R Z7534 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4861,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5615,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2054,Z6772,Z2054,Z2054⟩,⟨Z3355,(R Z7741 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z551,(R Z5023 u107 107),Z551,Z551⟩,⟨Z1432,(R Z5739 u117 117),Z1432,Z1432⟩,⟨(R Z2293 u107 107),Z6909,(R Z2293 u107 107),(R Z2293 u107 107)⟩,Z3689⟩,⟨⟨(R u1 Z814 1),(R Z5299 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2647 116),(R (R Z7252 u28 28) u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4490,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z892 84),Z5357,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1749,(R (R Z5872 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7294 u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4731 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1108,Z5497,Z1108,Z1108⟩,⟨Z1924,(R Z6474 u104 104),Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z7594 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4893 u63 63) u127 127),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u121 Z1270 121),Z5661,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2194,(R Z6813 u104 104),Z2194,Z2194⟩,⟨Z3441,Z7770,Z3441,Z3441⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z5056 u63 63) u127 127),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5770 u117 117),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2461,(R (R Z6996 u28 28) u104 104),Z2461,Z2461⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4562,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z932,(R (R (R Z5389 u63 63) u107 107) u127 127),Z932,Z932⟩,⟨Z1768,Z6018,Z1768,Z1768⟩,⟨Z2825,(R (R Z7445 u28 28) u80 80),Z2825,Z2825⟩⟩,⟨⟨Z291,(R Z4809 u117 117),Z291,Z291⟩,⟨(R u7 Z1143 7),Z5532,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1975 u110 110),Z6602,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3103,Z7652,Z3103,Z3103⟩⟩,⟨⟨(R u74 Z483 74),Z4947,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R Z1336 u94 94),Z5691,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2251,(R (R Z6843 u28 28) u104 104),Z2251,Z2251⟩,⟨Z3501,(R Z7809 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z705,Z5247,Z705,Z705⟩,⟨Z1600,(R (R Z5787 u63 63) u127 127),Z1600,Z1600⟩,⟨(R u57 Z2518 57),Z7187,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4094⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4616 u107 107),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5441,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1818,Z6242,Z1818,Z1818⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7491 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z324 71),Z4843,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1197,Z1197⟩,⟨(R u71 Z2021 71),(R Z6726 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3306 126),Z7708,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z514,Z4992,Z514,Z514⟩,⟨Z1393,(R Z5713 u117 117),Z1393,Z1393⟩,⟨Z2281,(R Z6864 u104 104),Z2281,Z2281⟩,Z3633⟩,⟨⟨(R u71 Z751 71),Z5274,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1654 u94 94),(R (R (R Z5815 u63 63) u107 107) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2602 116),Z7214,(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4299 u117 117)⟩⟩,⟨⟨⟨Z156,Z4688,Z156,Z156⟩,⟨Z1054,Z5468,Z1054,Z1054⟩,⟨Z1853,Z6370,Z1853,Z1853⟩,⟨(R u121 Z2949 121),(R Z7541 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4865,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1224,Z5636,Z1224,Z1224⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6785 u80 80),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3373,(R Z7745 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z5036,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R u84 Z1437 84),(R Z5743 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u109 Z2336 109),Z6916,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3694⟩,⟨⟨(R u65 Z843 65),(R (R Z5306 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z7257,Z2665,Z2665⟩,(R (R Z4418 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4506,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,Z5366,Z899,Z899⟩,⟨Z1753,(R Z5970 u80 80),Z1753,Z1753⟩,⟨Z2735,(R Z7355 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4749,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1121,(R (R Z5502 u63 63) u127 127),Z1121,Z1121⟩,⟨Z1937,(R Z6514 u104 104),Z1937,Z1937⟩,⟨(R u57 Z3033 57),Z7604,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5667,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z6821,Z2207,Z2207⟩,⟨Z3449,(R Z7777 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R u109 Z638 109),Z5206,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1554,(R Z5775 u117 117),Z1554,Z1554⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7001,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4574 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u20 20),(R (R Z5402 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1782,Z6050,Z1782,Z1782⟩,⟨Z2832,(R (R Z7450 u28 28) u80 80),Z2832,Z2832⟩⟩,⟨⟨Z295,Z4816,Z295,Z295⟩,⟨(R u7 Z1149 7),Z5546,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1984 7),(R Z6634 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3116,Z7672,Z3116,Z3116⟩⟩,⟨⟨(R u74 Z487 74),Z4953,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5695,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2255,Z6848,Z2255,Z2255⟩,⟨Z3519,Z7827,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z714 7),Z5252,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1604 u127 127),(R Z5799 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2542 121),(R Z7193 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4654,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5447,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1823,(R Z6302 u80 80),Z1823,Z1823⟩,⟨Z2908,(R Z7522 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z328 71),Z4847,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1205 u20 20),Z5596,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2038,(R Z6754 u28 28),Z2038,Z2038⟩,⟨Z3319,Z7729,Z3319,Z3319⟩⟩,⟨⟨Z522,(R Z5008 u117 117),Z522,Z522⟩,⟨Z1424,(R Z5719 u107 107),Z1424,Z1424⟩,⟨Z2285,(R Z6874 u104 104),Z2285,Z2285⟩,Z3645⟩,⟨⟨Z771,(R Z5279 u107 107),Z771,Z771⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨Z2632,(R Z7228 u28 28),Z2632,Z2632⟩,(R (R Z4309 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4702,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1073 u117 117),(R Z5474 u107 107),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u116 Z1860 116),Z6398,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2955 121),Z7548,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4871 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1228,(R (R Z5642 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6794,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3380,(R Z7750 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z581,(R (R Z5041 u63 63) u127 127),Z581,Z581⟩,⟨Z1443,(R Z5748 u117 117),Z1443,Z1443⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z6939 u80 80),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3753⟩,⟨⟨(R u65 Z851 65),Z5310,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,Z5860,Z1720,Z1720⟩,⟨(R u116 Z2698 116),Z7264,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z4426⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4518 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),(R (R Z5372 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1758,Z5986,Z1758,Z1758⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7361 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z268,(R Z4775 u107 107),Z268,Z268⟩,⟨(R Z1127 u94 94),(R (R Z5507 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6538 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),Z7614,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u74 Z473 74),Z4921,(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1288,(R (R Z5671 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2243,Z6831,Z2243,Z2243⟩,⟨Z3472,(R Z7787 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z652,Z5219,Z652,Z652⟩,⟨(R Z1579 u63 63),(R Z5779 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z7012,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4584,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R (R Z5411 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1791,(R Z6174 u80 80),Z1791,Z1791⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7461 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4829 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5557 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1992 7),Z6690,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3201 126),(R Z7693 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u74 Z491 74),Z4973,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1379,(R Z5702 u117 117),Z1379,Z1379⟩,⟨Z2259,Z6852,Z2259,Z2259⟩,⟨Z3546,(R Z7845 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z722 7),Z5258,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5804 u107 107),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,(R Z7199 u80 80),Z2560,Z2560⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4668,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5453 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1831,(R (R Z6330 u80 80) u104 104),Z1831,Z1831⟩,⟨(R Z2928 u104 104),(R Z7527 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z332 71),Z4853,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,Z5606,Z1212,Z1212⟩,⟨Z2047,(R Z6759 u104 104),Z2047,Z2047⟩,⟨Z3328,(R (R Z7736 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z543 u107 107),(R Z5017 u117 117),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u84 Z1428 84),(R Z5734 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2289 u107 107),Z6903,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3661⟩,⟨⟨Z780,Z5292,Z780,Z780⟩,⟨(R u65 Z1689 65),(R Z5848 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2640 116),Z7247,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4332⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4711 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1077,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1077,Z1077⟩,⟨(R Z1893 u45 45),Z6418,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z2962 121),(R Z7568 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z4875 u63 63) u107 107) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u57 Z1242 57),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z6798,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3386,(R Z7755 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z592,(R (R Z5046 u63 63) u127 127),Z592,Z592⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5754 u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2423 u45 45),(R Z6961 u28 28),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3823⟩,⟨⟨Z864,(R (R Z5326 u63 63) u127 127),Z864,Z864⟩,⟨Z1729,(R Z5864 u117 117),Z1729,Z1729⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7268,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4478 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),Z5350,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1743,(R Z5869 u117 117),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7278 u104 104),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4727 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5494,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u109 Z1902 109),Z6438,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z4890 u117 117),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u57 Z1251 57),Z5658,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u74 Z2177 74),(R Z6808 u28 28),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3427,(R Z7765 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z623 u45 45),(R (R (R Z5053 u63 63) u117 117) u127 127),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1490,(R Z5759 u107 107),Z1490,Z1490⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6993 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4551 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z910,(R (R Z5381 u63 63) u127 127),Z910,Z910⟩,⟨Z1763,Z6006,Z1763,Z1763⟩,⟨(R u126 Z2816 126),(R Z7433 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z288,(R Z4790 u107 107),Z288,Z288⟩,⟨(R u7 Z1137 7),Z5526,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6558 u28 28),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7647 u28 28) u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u74 Z480 74),(R Z4933 u117 117),(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u74 Z1317 74),(R Z5678 u107 107),(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2248,(R Z6840 u28 28),Z2248,Z2248⟩,⟨Z3495,Z7800,Z3495,Z3495⟩⟩,⟨⟨(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),Z5241,(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z678 u10 10) u30 30) u46 46) u142 142)⟩,⟨Z1585,(R Z5784 u117 117),Z1585,Z1585⟩,⟨(R u57 Z2509 57),(R Z7173 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4058⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z4602 u107 107),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z997 84),Z5428,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1815 u107 107),(R Z6214 u104 104),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7471 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4839,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1177,Z5578,Z1177,Z1177⟩,⟨(R u71 Z2016 71),Z6722,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3303 126),Z7704,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z499,Z4986,Z499,Z499⟩,⟨Z1389,(R (R Z5707 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2267,Z6859,Z2267,Z2267⟩,Z3610⟩,⟨⟨(R u71 Z746 71),Z5270,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1641,(R (R Z5812 u107 107) u117 117),Z1641,Z1641⟩,⟨(R u116 Z2589 116),Z7207,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4262⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4679 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,(R Z5464 u107 107),Z1044,Z1044⟩,⟨(R u116 Z1847 116),Z6358,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2946 57),Z7535,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4862,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2055,(R Z6782 u80 80),Z2055,Z2055⟩,⟨Z3357,(R Z7742 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z553,(R (R Z5025 u107 107) u117 117),Z553,Z553⟩,⟨Z1433,Z5740,Z1433,Z1433⟩,⟨Z2294,Z6911,Z2294,Z2294⟩,Z3690⟩,⟨⟨(R u1 Z817 1),Z5301,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1700 65),(R Z5853 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2649 116),(R Z7253 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4494,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z894 84),(R Z5359 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1750,Z5954,Z1750,Z1750⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z7298 u80 80),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4732 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1112,(R (R Z5498 u63 63) u127 127),Z1112,Z1112⟩,⟨Z1925,(R Z6494 u28 28),Z1925,Z1925⟩,⟨(R u57 Z3021 57),(R Z7596 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4896,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R Z5662 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6814,Z2196,Z2196⟩,⟨Z3443,(R Z7771 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z631,Z5197,Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),Z5771,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2463,(R Z6997 u28 28),Z2463,Z2463⟩,(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,Z5397,Z935,Z935⟩,⟨Z1770,Z6026,Z1770,Z1770⟩,⟨Z2826,(R (R Z7446 u28 28) u80 80),Z2826,Z2826⟩⟩,⟨⟨Z292,Z4810,Z292,Z292⟩,⟨(R u7 Z1145 7),Z5540,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6610 u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u116 Z3105 116),(R Z7655 u104 104),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u74 Z484 74),(R Z4948 u117 117),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1341,(R (R Z5692 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2252,(R Z6844 u28 28),Z2252,Z2252⟩,⟨Z3503,Z7814,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z707 7),Z5248,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1601 u127 127),(R (R Z5788 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2522 57),(R Z7189 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5442 u63 63) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1819,(R Z6254 u28 28),Z1819,Z1819⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7502 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z325 71),Z4844,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1198,Z5584,Z1198,Z1198⟩,⟨(R u71 Z2022 71),Z6727,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3315 u127 127),(R Z7713 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z515,Z4996,Z515,Z515⟩,⟨Z1421,Z5714,Z1421,Z1421⟩,⟨Z2282,Z6865,Z2282,Z2282⟩,Z3641⟩,⟨⟨Z761,Z5275,Z761,Z761⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2611,(R Z7217 u28 28),Z2611,Z2611⟩,Z4303⟩⟩,⟨⟨⟨Z159,(R (R Z4690 u63 63) u127 127),Z159,Z159⟩,⟨Z1060,Z5470,Z1060,Z1060⟩,⟨(R u116 Z1854 116),Z6374,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2951 121),Z7542,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4866,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1225 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),(R Z6786 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3375,(R Z7747 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u74 Z574 74),Z5037,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u84 Z1438 84),Z5745,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u109 Z2339 109),Z6920,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3696⟩,⟨⟨(R u65 Z845 65),(R Z5307 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5857 u117 117),Z1706,Z1706⟩,⟨(R u116 Z2694 116),Z7258,(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4507,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z901 84),Z5367,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1755,Z5974,Z1755,Z1755⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7357 u28 28) u104 104),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z247,(R (R Z4750 u63 63) u127 127),Z247,Z247⟩,⟨(R Z1123 u94 94),(R Z5504 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6518,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3034 57),(R Z7607 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u74 Z469 74),Z4901,(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u121 Z1279 121),(R Z5668 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,(R Z6824 u104 104),Z2209,Z2209⟩,⟨Z3469,Z7778,Z3469,Z3469⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z5207 u63 63) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1555,Z5776,Z1555,Z1555⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7004 u104 104),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4014 u107 107)⟩⟩,⟨⟨⟨Z35,(R Z4575 u117 117),Z35,Z35⟩,⟨(R Z942 u20 20),(R Z5404 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1787,Z6058,Z1787,Z1787⟩,⟨Z2848,(R (R Z7452 u28 28) u80 80),Z2848,Z2848⟩⟩,⟨⟨Z296,Z4824,Z296,Z296⟩,⟨(R u71 Z1158 71),Z5549,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z6638,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z3117 116),(R Z7688 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u74 Z488 74),Z4964,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1368,Z5696,Z1368,Z1368⟩,⟨Z2256,Z6849,Z2256,Z2256⟩,⟨Z3521,Z7829,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z716 7),Z5253,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R Z5800 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2547 121),(R Z7194 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4659 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5448,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1825,(R Z6306 u80 80),Z1825,Z1825⟩,⟨(R u116 Z2909 116),(R Z7523 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4848 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1206,(R (R Z5597 u63 63) u127 127),Z1206,Z1206⟩,⟨Z2041,Z6755,Z2041,Z2041⟩,⟨Z3321,(R Z7733 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z525,Z5010,Z525,Z525⟩,⟨(R u84 Z1425 84),(R Z5723 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2286,(R Z6875 u104 104),Z2286,Z2286⟩,Z3647⟩,⟨⟨Z774,(R (R Z5281 u107 107) u117 117),Z774,Z774⟩,⟨(R u1 Z1663 1),(R (R Z5842 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2633,Z7229,Z2633,Z2633⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4706 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1074 u117 117),(R Z5475 u107 107),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u116 Z1864 116),Z6406,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2956 121),Z7549,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4872 u107 107) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1232,Z5644,Z1232,Z1232⟩,⟨Z2136,Z6795,Z2136,Z2136⟩,⟨Z3382,(R Z7751 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z582,Z5042,Z582,Z582⟩,⟨Z1447,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R Z6941 u80 80) u104 104),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3754⟩,⟨⟨(R u65 Z854 65),(R (R Z5311 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,(R (R Z5861 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7265,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4539 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z5373 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1759,(R Z5990 u28 28),Z1759,Z1759⟩,⟨(R u126 Z2809 126),(R (R Z7401 u28 28) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z269,Z4777,Z269,Z269⟩,⟨(R Z1128 u94 94),(R (R Z5508 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1956,(R Z6542 u28 28),Z1956,Z1956⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7623 u104 104),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u74 Z476 74),Z4926,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5673 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2244,Z6832,Z2244,Z2244⟩,⟨Z3475,(R Z7790 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z654,Z5220,Z654,Z654⟩,⟨Z1580,Z5780,Z1580,Z1580⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z7017 u104 104),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4586 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1792,Z6178,Z1792,Z1792⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7463 u80 80) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z316 7),Z4835,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1993 7),Z6717,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),(R Z7694 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u74 Z492 74),(R Z4975 u117 117),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1381,(R Z5703 u117 117),Z1381,Z1381⟩,⟨Z2260,Z6855,Z2260,Z2260⟩,Z3547⟩,⟨⟨(R u7 Z723 7),(R Z5264 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5805 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7201 u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z4245⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4669 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5454,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1833,(R Z6334 u80 80),Z1833,Z1833⟩,⟨(R u57 Z2939 57),(R Z7530 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4856,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1213 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2050,Z6760,Z2050,Z2050⟩,⟨Z3351,(R Z7737 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z544 u107 107),Z5018,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u84 Z1429 84),Z5736,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2290 u107 107),Z6905,(R Z2290 u107 107),(R Z2290 u107 107)⟩,Z3663⟩,⟨⟨Z782,(R Z5294 u117 117),Z782,Z782⟩,⟨(R u65 Z1692 65),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),(R Z7248 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨Z185,(R Z4716 u117 117),Z185,Z185⟩,⟨Z1079,(R Z5490 u117 117),Z1079,Z1079⟩,⟨Z1894,Z6422,Z1894,Z1894⟩,⟨(R u121 Z2963 121),(R Z7578 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z387,Z4884,Z387,Z387⟩,⟨(R u57 Z1244 57),Z5650,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),Z6799,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170)⟩,⟨Z3388,(R (R Z7759 u28 28) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R Z597 u80 80),(R Z5047 u117 117),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5755 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2425 u45 45) u63 63),(R Z6972 u28 28),(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,Z3825⟩,⟨⟨Z882,Z5338,Z882,Z882⟩,⟨Z1732,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1732,Z1732⟩,⟨(R u116 Z2703 116),Z7271,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31808 ok31808)
