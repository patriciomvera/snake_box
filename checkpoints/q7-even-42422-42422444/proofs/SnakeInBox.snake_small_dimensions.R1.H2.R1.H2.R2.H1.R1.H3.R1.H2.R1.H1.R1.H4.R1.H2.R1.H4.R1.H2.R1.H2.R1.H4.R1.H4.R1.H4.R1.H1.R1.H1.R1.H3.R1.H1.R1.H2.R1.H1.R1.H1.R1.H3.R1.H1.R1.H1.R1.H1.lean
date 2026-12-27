import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954863185889493046) (lf 57349) (lf 57349)) (node (lf 1450151) (lf 864791189785149494) (lf 1450151) (lf 1450151)) (node (lf 14564270277) (lf 6272613637970259607564) (lf 14564270277) (lf 14564270277)) (lf 15906726061)) (node (node (lf 352267) (lf 1117018059967332363) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 8855392024062220468288) (lf 7449468967) (lf 7449468967)) (node (lf 14027448519) (lf 7305703369191469744150) (lf 14027448519) (lf 14027448519)) (lf 8121147495)) (node (node (lf 29139004465171) (lf 125357748158536) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622839) (lf 9150621000632472748108) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 999900283486847014) (lf 48934106603593) (lf 48934106603593)) (lf 3195157)) (node (node (lf 35736342749213) (lf 7379562415175108132908) (lf 35736342749213) (lf 35736342749213)) (node (lf 46734412128261) (lf 7674521149379438624776) (lf 46734412128261) (lf 46734412128261)) (lf 15772475619) (lf 3342673))) (node (node (node (lf 1204357) (lf 109957605818375) (lf 1204357) (lf 1204357)) (node (lf 58827831877675) (lf 8486421108292781178934) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 891789696731430924) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 13503516619794991923246)) (node (node (lf 112710479093893) (lf 10469769244) (lf 112710479093893) (lf 112710479093893)) (node (lf 11879702701) (lf 8486421118188385828936) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418185) (lf 7305631313796454940698) (lf 62127843418185) (lf 62127843418185)) (lf 16712130777)) (node (node (lf 50031738740763) (lf 126458065109076) (lf 50031738740763) (lf 50031738740763)) (node (lf 102816283967642) (lf 9150666041026793046100) (lf 102816283967642) (lf 102816283967642)) (node (lf 16644776136) (lf 882806693846089776) (lf 16644776136) (lf 16644776136)) (lf 3326235)) (node (node (lf 2617548835) (lf 9150539918246993887276) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289221) (lf 909828288926007304) (lf 117111747289221) (lf 117111747289221)) (lf 531485236082262086) (lf 3219847))) (node (node (node (lf 4630585349) (lf 116557561380948) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695816810634) (lf 1116992771199860790) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 765699900402040852) (lf 44535388872717) (lf 44535388872717)) (lf 132507192107185)) (node (node (lf 1695889) (lf 112162266251316) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 1053952271081717832) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823225868432) (lf 7305793443383040573466) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2105593)) (node (node (lf 8043618172539877081226) (lf 16107044960) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288670369) (lf 1117021358502264928) (lf 106115288670369) (lf 106115288670369)) (node (lf 120410617757850) (lf 972886383511928902) (lf 120410617757850) (lf 120410617757850)) (lf 3260715)) (node (node (lf 29140078338053) (lf 819754094670823476) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 8191291192222633558024) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1974503) (lf 14630871130))) (node (node (node (lf 319495) (lf 136348502523990) (lf 319495) (lf 319495)) (node (lf 97318390243469) (lf 9150503897146556252218) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 108863999754260) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023669)) (node (node (lf 11879456905) (lf 12483035194) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 8855464086054305038408) (lf 1499191) (lf 1499191)) (node (lf 48384216547396) (lf 936849888569327652) (lf 48384216547396) (lf 48384216547396)) (lf 3260681)) (node (node (lf 2214846487) (lf 8412616103305648078876) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 134704671424600) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 7969885260326791331908) (lf 53332689952801) (lf 53332689952801)) (lf 3342661)) (node (node (lf 125906229436549) (lf 954862082821095476) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933166948361) (lf 972854491231715340) (lf 48933166948361) (lf 48933166948361)) (lf 60480320782378) (lf 918828887084204043)))) (node (node (node (node (lf 548869) (lf 100064887046198) (lf 548869) (lf 548869)) (node (lf 12416589989) (lf 7822320307239519846454) (lf 12416589989) (lf 12416589989)) (node (lf 119311039013001) (lf 7674566187574735667212) (lf 119311039013001) (lf 119311039013001)) (lf 15906676941)) (node (node (lf 1400971) (lf 1117019159478976523) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 9150566950839874437184) (lf 16040468655) (lf 16040468655)) (node (lf 14966972619) (lf 972878684648833046) (lf 14966972619) (lf 14966972619)) (lf 7986798647)) (node (node (lf 10182836931262867980292) (lf 136352864600136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711688377) (lf 116554675699796) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 7453376409769309945894) (lf 66526426882121) (lf 66526426882121)) (lf 3326229)) (node (node (lf 10625756967207516225564) (lf 900814489246040108) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 97926681115943859833552900) (lf 7305604282303086018568) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1876069) (lf 3342681))) (node (node (node (lf 1335431) (lf 1117002666804314119) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 8412670160794827784246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129207314784459) (lf 7969885229540465754124) (lf 129207314784459) (lf 129207314784459)) (lf 16175194343)) (node (node (lf 7526974222789667537028) (lf 136349911810076) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16174686381) (lf 954873077937373256) (lf 16174686381) (lf 16174686381)) (node (lf 12396716465226540220488) (lf 6493992588950267789338) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2105589)) (node (node (lf 85232590957989897477251082) (lf 786518) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211759) (lf 131948912312406) (lf 35738356211759) (lf 35738356211759)) (node (lf 50033349713947) (lf 7969930285327948841008) (lf 50033349713947) (lf 50033349713947)) (lf 3277089)) (node (node (lf 11476967587) (lf 1116987273641639980) (lf 11476967587) (lf 11476967587)) (node (lf 7822338331541218279556) (lf 1071957875511640072) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040911047) (lf 11543863340))) (node (node (node (lf 2483200005) (lf 1035944469373550603) (lf 2483200005) (lf 2483200005)) (node (lf 26941055131685) (lf 7379562422871689527354) (lf 26941055131685) (lf 26941055131685)) (node (lf 43985633050636) (lf 891800691847462932) (lf 43985633050636) (lf 43985633050636)) (lf 132507191877809)) (node (node (lf 1302663) (lf 131953475846196) (lf 1302663) (lf 1302663)) (node (lf 12550824099) (lf 8412697192288196706376) (lf 12550824099) (lf 12550824099)) (node (lf 5704933443) (lf 7305658338692754096160) (lf 5704933443) (lf 5704933443)) (lf 17249018049)) (node (node (lf 15944730714125) (lf 136354743648356) (lf 15944730714125) (lf 15944730714125)) (node (lf 140750441873568) (lf 9150639028225121796196) (lf 140750441873568) (lf 140750441873568)) (node (lf 53332690034719) (lf 972888582535184458) (lf 53332690034719) (lf 53332690034719)) (lf 3244337)) (node (node (lf 11611185315) (lf 7379562419573154644020) (lf 11611185315) (lf 11611185315)) (node (lf 1035937878814244998) (lf 693631310173995020) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16175112393) (lf 15436144742))) (node (node (node (lf 1368199) (lf 1117012563684425818) (lf 1368199) (lf 1368199)) (node (lf 1062946280693907596) (lf 900825484362317888) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1695823) (lf 972886377069330452) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 14027202705) (lf 116561118134336) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 8855491107652069310536) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311307530437) (lf 7969885242734605287460) (lf 119311307530437) (lf 119311307530437)) (lf 3195149)) (node (node (lf 4228112411) (lf 9150539909450900865052) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 630578715964833800) (lf 15235375299) (lf 15235375299)) (node (lf 53332622835744) (lf 7969930297422576746566) (lf 53332622835744) (lf 53332622835744)) (lf 3260743)) (node (node (lf 10847144907794593103878) (lf 1080962874132316212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125765) (lf 7305586270103599759372) (lf 119310502125765) (lf 119310502125765)) (lf 131407411962059) (lf 1053936877918584843)))) (node (node (node (node (lf 286731) (lf 1116998269764829248) (lf 286731) (lf 286731)) (node (lf 1351817) (lf 8412616117599299239990) (lf 1351817) (lf 1351817)) (node (lf 1663051) (lf 6494019602851450667020) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 9887652997285959254020) (lf 1117024658043895920) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1450033) (lf 8855464081656258527296) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 7674737329858134196246) (lf 16040845519) (lf 16040845519)) (lf 2023655)) (node (node (lf 10256777031044682629126) (lf 13690994764) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 32439015923739) (lf 8412697198885266473044) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769417) (lf 828759099868315690) (lf 66526963769417) (lf 66526963769417)) (lf 3277079)) (node (node (lf 106113677893777) (lf 8486403088396713525292) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111747289283) (lf 828753600028393480) (lf 117111747289283) (lf 117111747289283)) (lf 55531914428452) (lf 3318163))) (node (node (node (lf 1597579) (lf 954875280517398604) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 981884780365398070) (lf 102815948431523) (lf 102815948431523)) (node (lf 8634004080183119200394) (lf 82467533013012) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16040943791)) (node (node (lf 385035) (lf 11543429164) (lf 385035) (lf 385035)) (node (lf 1466419) (lf 8486457146985404858440) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 6494019610548032061466) (lf 132505178579145) (lf 132505178579145)) (lf 17249001695)) (node (node (lf 102814874558611) (lf 16643981398) (lf 102814874558611) (lf 102814874558611)) (node (lf 96111964126363120197550110) (lf 1117018059967332438) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 50033282596890) (lf 891820490707484740) (lf 50033282596890) (lf 50033282596890)) (lf 3211559)) (node (node (lf 12013854883) (lf 8486529189186280128556) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167501956) (lf 7305793433487435923464) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 127008828350631) (lf 12483387450))) (node (node (node (lf 13221568645) (lf 1117009263874179083) (lf 13221568645) (lf 13221568645)) (node (lf 26391299309604) (lf 900822185827434554) (lf 26391299309604) (lf 26391299309604)) (node (lf 112713566560397) (lf 909817289648668692) (lf 112713566560397) (lf 112713566560397)) (lf 9445818464107209818288)) (node (node (lf 1695903) (lf 116560447045686) (lf 1695903) (lf 1695903)) (node (lf 29140480991253) (lf 9150566955237920948296) (lf 29140480991253) (lf 29140480991253)) (node (lf 14295916739) (lf 891800691847708704) (lf 14295916739) (lf 14295916739)) (lf 3227907)) (node (node (lf 88521223397517) (lf 136355548954736) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 1103500665089097736) (lf 4765294659) (lf 4765294659)) (node (lf 12913153249393756454942) (lf 1071975470918910040) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 12148121765) (lf 900818887292551220) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 765688905285664780) (lf 44535120453701) (lf 44535120453701)) (lf 2040049) (lf 16644104312))) (node (node (node (lf 1188989884648439812) (lf 128649974775819) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3288719403) (lf 8633977051981774651456) (lf 3288719403) (lf 3288719403)) (node (lf 7449747535) (lf 7305604289999667413014) (lf 7449747535) (lf 7449747535)) (lf 1859763)) (node (node (lf 1812111379) (lf 126456722931776) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277862) (lf 9150539935839179931724) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 134154915848388) (lf 828759099599880230) (lf 134154915848388) (lf 134154915848388)) (lf 3326221)) (node (node (lf 6375858207) (lf 7379508371979579588652) (lf 6375858207) (lf 6375858207)) (node (lf 46734143692867) (lf 693629111150739464) (lf 46734143692867) (lf 46734143692867)) (lf 7181475939) (lf 3195211)) (node (node (lf 12282290339) (lf 1053941275965521972) (lf 12282290339) (lf 12282290339)) (node (lf 14027399367) (lf 6272586616372495335436) (lf 14027399367) (lf 14027399367)) (lf 1071986469458690250) (lf 819754097556504628)))) (node (node (node (node (lf 548899) (lf 954873077803057163) (lf 548899) (lf 548899)) (node (lf 1515657) (lf 9150485880549023481910) (lf 1515657) (lf 1515657)) (node (lf 58829979639883) (lf 891813890684928012) (lf 58829979639883) (lf 58829979639883)) (lf 61030076833839)) (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474381430828) (lf 918844280918343752) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 53331750412361) (lf 6051252716781923729434) (lf 53331750412361) (lf 53331750412361)) (lf 8121139288)) (node (node (lf 100066162565254) (lf 14227783764) (lf 100066162565254) (lf 100066162565254)) (node (lf 102816351084699) (lf 1117009263874277460) (lf 102816351084699) (lf 102816351084699)) (node (lf 136903762026697) (lf 972878685991010346) (lf 136903762026697) (lf 136903762026697)) (lf 3195163)) (node (node (lf 864779649745649808) (lf 9150503889449974857772) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840344261) (lf 7305703361494888349704) (lf 125907840344261) (lf 125907840344261)) (lf 9003074083391570215076) (lf 3309935))) (node (node (node (lf 7158066364012550996100) (lf 1053954470104891403) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 129205167055019) (lf 1080963973643943990) (lf 129205167055019) (lf 129205167055019)) (node (lf 1679437) (lf 882790193923571732) (lf 1679437) (lf 1679437)) (lf 7584202832)) (node (node (lf 1187979) (lf 126455380754476) (lf 1187979) (lf 1187979)) (node (lf 3959873587) (lf 981894675970048072) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 882806692369694746) (lf 941365585509941392) (lf 941365585509941392)) (lf 17181884654)) (node (node (lf 6862900449933387776138) (lf 131956025983066) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356162593) (lf 9150639022727563657306) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 999906881764573252) (lf 120410684874907) (lf 120410684874907)) (lf 3326247)) (node (node (lf 8338730055520019054755) (lf 7527091336166825705524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 7674737322161552801800) (lf 56630687899719) (lf 56630687899719)) (lf 16175128805) (lf 14228217940))) (node (node (node (lf 882795696314450053) (lf 125353654517846) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 97318390292645) (lf 8486403096093294919738) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 93462649454612) (lf 130306155323533) (lf 130306155323533)) (lf 811091)) (node (node (lf 10805715085) (lf 126456051843126) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 1080973869248675912) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 981901281160872082) (lf 828753601907441700) (lf 981901281160872082) (lf 981901281160872082)) (lf 3350935)) (node (node (lf 10537353356) (lf 7822320292945868685340) (lf 10537353356) (lf 10537353356)) (node (lf 13356277955) (lf 134702523777060) (lf 13356277955) (lf 13356277955)) (node (lf 14967070879) (lf 936857579513495614) (lf 14967070879) (lf 14967070879)) (lf 3195205)) (node (node (lf 15369412773) (lf 8855337974269622157364) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 882782497342128140) (lf 44535120453641) (lf 44535120453641)) (lf 1925227) (lf 1026906486007955484))) (node (node (node (lf 900799099506311300) (lf 1035953265466703883) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 9150503900445091135552) (lf 3154468903) (lf 3154468903)) (node (lf 6375989319) (lf 828753600967917590) (lf 6375989319) (lf 6375989319)) (lf 2007269)) (node (node (lf 12013723795) (lf 116561655005256) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 9150566957436944203852) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232641372183) (lf 891813892429758502) (lf 52232641372183) (lf 52232641372183)) (lf 3260687)) (node (node (lf 10671579287) (lf 819749695953223724) (lf 10671579287) (lf 10671579287)) (node (lf 55530505183301) (lf 936823494652624904) (lf 55530505183301) (lf 55530505183301)) (lf 7181459491) (lf 3178833)) (node (node (lf 8486322024707295297670) (lf 9150639001836842729524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512009) (lf 7231817308207136849932) (lf 13490512009) (lf 13490512009)) (lf 1071985919098699946) (lf 1053941275965161483))))) (node (node (node (node (node (lf 90117) (lf 100064886964278) (lf 90117) (lf 90117)) (node (lf 12416508041) (lf 8043645207327418089526) (lf 12416508041) (lf 12416508041)) (node (lf 119310502109321) (lf 720652910354235404) (lf 119310502109321) (lf 119310502109321)) (lf 16175177957)) (node (node (lf 614411) (lf 1117018061242564708) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 9150539929242110165056) (lf 7449600047) (lf 7449600047)) (node (lf 14966989007) (lf 7969786155846221561878) (lf 14966989007) (lf 14966989007)) (lf 8121147479)) (node (node (lf 46732801122323) (lf 126457259802696) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953526453) (lf 9150639015030982262860) (lf 12953526453) (lf 12953526453)) (node (lf 66526426882133) (lf 1071957877524906022) (lf 66526426882133) (lf 66526426882133)) (lf 3227925)) (node (node (lf 53330676293661) (lf 7822284272944942678060) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150469) (lf 7969669054559328321544) (lf 55530505150469) (lf 55530505150469)) (lf 15504007363) (lf 3178841))) (node (node (node (lf 1335429) (lf 109960223260744) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 8855355989767643299894) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509478091) (lf 7674728317161321299980) (lf 129206509478091) (lf 129206509478091)) (lf 132507192090855)) (node (node (lf 112711552835717) (lf 125354795368476) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686383) (lf 8633995070778330677320) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192781) (lf 7674566195271317061658) (lf 62128917192781) (lf 62128917192781)) (lf 17249018041)) (node (node (lf 50031738707987) (lf 131955623329876) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244535) (lf 1026940568519524438) (lf 35738356244535) (lf 35738356244535)) (node (lf 136354006204616) (lf 936849889374634032) (lf 136354006204616) (lf 136354006204616)) (lf 3178785)) (node (node (lf 2885984291) (lf 94564443144236) (lf 2885984291) (lf 2885984291)) (node (lf 125907840311429) (lf 936849886690279432) (lf 125907840311429) (lf 125907840311429)) (lf 531485236082262054) (lf 1105931))) (node (node (node (lf 1409392645) (lf 981901276328181844) (lf 1409392645) (lf 1409392645)) (node (lf 8633913990596238000266) (lf 8486529194683838267446) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43985633099844) (lf 101165807435796) (lf 43985633099844) (lf 43985633099844)) (lf 17248952559)) (node (node (lf 1302667) (lf 12080300084) (lf 1302667) (lf 1302667)) (node (lf 12550856883) (lf 1080973869248593992) (lf 12550856883) (lf 12550856883)) (node (lf 1728595) (lf 7453376403172240179226) (lf 1728595) (lf 1728595)) (lf 2105585)) (node (node (lf 1286173) (lf 16643981408) (lf 1286173) (lf 1286173)) (node (lf 141300197695649) (lf 1117024657037197408) (lf 141300197695649) (lf 141300197695649)) (node (lf 999919527894007962) (lf 999907981276201030) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309867)) (node (node (lf 55528894341157) (lf 8633895980591412068404) (lf 55528894341157) (lf 55528894341157)) (node (lf 113812943986883) (lf 8191327221019652587528) (lf 113812943986883) (lf 113812943986883)) (lf 2040039) (lf 1106016))) (node (node (node (lf 581639) (lf 1053962168901124186) (lf 581639) (lf 581639)) (node (lf 130304007577741) (lf 9150539925943575281722) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027697804) (lf 114361557975060) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2007267)) (node (node (lf 14026940553) (lf 131953878499386) (lf 14026940553) (lf 14026940553)) (node (lf 34638307680295) (lf 9150611991234194735176) (lf 34638307680295) (lf 34638307680295)) (node (lf 48384216547348) (lf 972878685588357156) (lf 48384216547348) (lf 48384216547348)) (lf 3293449)) (node (node (lf 4228128799) (lf 9150485866255372320796) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 1103490773510832196) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 8191246189211708604484) (lf 53332287299617) (lf 53332287299617)) (lf 3162439)) (node (node (lf 8412526040113556504708) (lf 954862083492184116) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852041) (lf 999876089398591500) (lf 48933703852041) (lf 48933703852041)) (lf 58830449360938) (lf 918828891312324652)))) (node (node (node (node (lf 155655) (lf 900825483422728203) (lf 155655) (lf 155655)) (node (lf 1450149) (lf 900819986804178998) (lf 1450149) (lf 1450149)) (node (lf 14027399305) (lf 7969714092754625363980) (lf 14027399305) (lf 14027399305)) (lf 15906676909)) (node (node (lf 1663115) (lf 1117019160754192486) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 1026926274868412480) (lf 11745452199) (lf 11745452199)) (node (lf 16040714443) (lf 7305793441184017317910) (lf 16040714443) (lf 16040714443)) (lf 7986667575)) (node (node (lf 10182981046450943836164) (lf 116561923440716) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1116998273120780468) (lf 1026937269984608340) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 53332287332425) (lf 7674737338654227218470) (lf 53332287332425) (lf 53332287332425)) (lf 3162391)) (node (node (lf 1297089473536073758) (lf 8043681230626878980140) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 97926681115943860034904068) (lf 828750301493461000) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 55531981545509) (lf 3162463))) (node (node (node (lf 1597575) (lf 1117002667811340360) (lf 1597575) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 8486457137089800208438) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 8191246158425383026700) (lf 129207314800843) (lf 129207314800843)) (lf 16175194319)) (node (node (lf 7527046280383705464964) (lf 105564659515436) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 132504104607917) (lf 8043735289215570313288) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078771788) (lf 6272640667264605274138) (lf 12396716473473078771788) (lf 12396716473473078771788)) (lf 2105581)) (node (node (lf 85232590957989897410068490) (lf 15301640278) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356211743) (lf 136347495694422) (lf 35738356211743) (lf 35738356211743)) (node (lf 51683154083914) (lf 108863999754302) (lf 51683154083914) (lf 51683154083914)) (lf 3195173)) (node (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 8412634141899923931268) (lf 882780298319216648) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781959) (lf 12080734260))) (node (node (node (lf 4630683653) (lf 1053958870366240852) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131661) (lf 9150449853951027707962) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 936836688792256532) (lf 114912724082885) (lf 114912724082885)) (lf 16175177937)) (node (node (lf 1433735) (lf 136351522422836) (lf 1433735) (lf 1433735)) (node (lf 12550824083) (lf 8486484168583169130568) (lf 12550824083) (lf 12550824083)) (node (lf 5704933395) (lf 891813892027105312) (lf 5704933395) (lf 5704933395)) (lf 17248952513)) (node (node (lf 18143888187405) (lf 131956831289446) (lf 18143888187405) (lf 18143888187405)) (node (lf 140750441808032) (lf 9150666049822886068324) (lf 140750441808032) (lf 140750441808032)) (node (lf 53332690001999) (lf 972891881070067792) (lf 53332690001999) (lf 53332690001999)) (lf 3260721)) (node (node (lf 12148056227) (lf 7822284277342989189172) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177416278150) (lf 720652908340871180) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1974501) (lf 15704612970))) (node (node (node (lf 1630343) (lf 125351037239307) (lf 1630343) (lf 1630343)) (node (lf 1062944631225090188) (lf 8043681241621995257920) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465227) (lf 972888576092618772) (lf 5436465227) (lf 5436465227)) (lf 2023635)) (node (node (lf 7674638256168252833928) (lf 12885606464) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 531458844581576726) (lf 9150639012831959007304) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 1098997070630109380) (lf 7969930278730879074340) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244301)) (node (node (lf 6375596059) (lf 85768350122012) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 5682227753418909384712) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332220182560) (lf 8191291226307494019142) (lf 53332220182560) (lf 53332220182560)) (lf 3293511)) (node (node (lf 10847144912192639614982) (lf 1116991671688151092) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13490512069) (lf 7969669056758351577100) (lf 13490512069) (lf 13490512069)) (lf 131407411962027) (lf 1080958476085461003)))) (node (node (node (node (lf 548875) (lf 918844284206678088) (lf 548875) (lf 548875)) (node (lf 12416589961) (lf 8486403093894271664182) (lf 12416589961) (lf 12416589961)) (node (lf 50033081294923) (lf 828755799320117260) (lf 50033081294923) (lf 50033081294923)) (lf 62129856929895)) (node (node (lf 9887797112474035109892) (lf 1117024658312331376) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 35737416622125) (lf 9150611986836148224064) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297862) (lf 7969885235038023893014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2023607)) (node (node (lf 84023517546408279781031942) (lf 125358016593996) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34088820293674) (lf 9150566961834990714964) (lf 34088820293674) (lf 34088820293674)) (node (lf 12691792317210438565960) (lf 882806693443436586) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3293463)) (node (node (lf 864779649745649808) (lf 8633977040986658373676) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125907840311491) (lf 7305658325498614562824) (lf 125907840311491) (lf 125907840311491)) (lf 6778552356) (lf 3342687))) (node (node (node (lf 1335443) (lf 112159514869836) (lf 1335443) (lf 1335443)) (node (lf 129204227498147) (lf 100062001283126) (lf 129204227498147) (lf 129204227498147)) (node (lf 8634058124478226456714) (lf 738675003700232212) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 8855513644349823500462)) (node (node (lf 385055) (lf 119858310889516) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 8634031099575349706824) (lf 3691421747) (lf 3691421747)) (node (lf 114912724066449) (lf 828755800259641370) (lf 114912724066449) (lf 114912724066449)) (lf 17248936159)) (node (node (lf 120407060603027) (lf 14630518874) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732417495893935505438) (lf 1117021358502264918) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245066955) (lf 909834889216999492) (lf 122610245066955) (lf 122610245066955)) (lf 3227943)) (node (node (lf 15235080355) (lf 9150611975841031946284) (lf 15235080355) (lf 15235080355)) (node (lf 56629748359235) (lf 7674728314962298044424) (lf 56629748359235) (lf 56629748359235)) (lf 135805726941383) (lf 12886007872))) (node (node (node (lf 11074117765) (lf 1117009265149542484) (lf 11074117765) (lf 11074117765)) (node (lf 26391299309580) (lf 8043681238323460374586) (lf 26391299309580) (lf 26391299309580)) (node (lf 130305886871693) (lf 765703198936973332) (lf 130305886871693) (lf 130305886871693)) (lf 974947)) (node (node (lf 1695919) (lf 12214517814) (lf 1695919) (lf 1695919)) (node (lf 3557179428) (lf 1026930672914923592) (lf 3557179428) (lf 3557179428)) (node (lf 14295916691) (lf 7674737335355692335136) (lf 14295916691) (lf 14295916691)) (lf 3260675)) (node (node (lf 87971467575436) (lf 7379508363183486566428) (lf 87971467575436) (lf 87971467575436)) (node (lf 5033730115) (lf 134699569807372) (lf 5033730115) (lf 5033730115)) (node (lf 12913153249393488019486) (lf 891820483057057854) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309887)) (node (node (lf 11611185285) (lf 8043681235024925491252) (lf 11611185285) (lf 11611185285)) (node (lf 48933166964805) (lf 792710503452540940) (lf 48933166964805) (lf 48933166964805)) (lf 1974473) (lf 16643981323))) (node (node (node (lf 1188989884648439812) (lf 131950455947360) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3288719399) (lf 8855337980866691924032) (lf 3288719399) (lf 3288719399)) (node (lf 5302214727) (lf 7305631311597431685142) (lf 5302214727) (lf 5302214727)) (lf 1728691)) (node (node (lf 3422724115) (lf 131954281152576) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685277846) (lf 112156629188684) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 52232775721031) (lf 7305703377987562766374) (lf 52232775721031) (lf 52232775721031)) (lf 3162383)) (node (node (lf 10805829787) (lf 7379517379178834346028) (lf 10805829787) (lf 10805829787)) (node (lf 46734412128323) (lf 720650709317615624) (lf 46734412128323) (lf 46734412128323)) (lf 6778806339) (lf 3244363)) (node (node (lf 12282355879) (lf 1080962874132398132) (lf 12282355879) (lf 12282355879)) (node (lf 114912455614601) (lf 6493947545257412608012) (lf 114912455614601) (lf 114912455614601)) (lf 1071986469458690218) (lf 918833285130780683)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954873081494143048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 7822338321638029361206) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 58829979607107) (lf 909828289194442764) (lf 58829979607107) (lf 58829979607107)) (lf 110620845065368920025317422)) (node (node (lf 112710479126669) (lf 109961632350236) (lf 112710479126669) (lf 112710479126669)) (node (lf 1369155862660497452) (lf 8043699260418551283784) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 62127843434569) (lf 6272613645666841002010) (lf 62127843434569) (lf 62127843434569)) (lf 991350)) (node (node (lf 819742003734659206) (lf 119860995244116) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12550815914) (lf 9150611997831264501844) (lf 12550815914) (lf 12550815914)) (node (lf 136354006204616) (lf 7305793452179133595690) (lf 136354006204616) (lf 136354006204616)) (lf 3244315)) (node (node (lf 105563922088080) (lf 954857684774584364) (lf 105563922088080) (lf 105563922088080)) (node (lf 125908377215173) (lf 7969786148149640167432) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3342703))) (node (node (node (lf 872488965) (lf 1053954472319729740) (lf 872488965) (lf 872488965)) (node (lf 129205167022243) (lf 1116992771199778870) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 891797393312530452) (lf 44535388921925) (lf 44535388921925)) (lf 7584202800)) (node (node (lf 1187975) (lf 131952938975276) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 109957605933128) (lf 12282405043) (lf 12282405043)) (node (lf 8855378520966094717072) (lf 891813891624452122) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 17181884638)) (node (node (lf 8043492070650799079562) (lf 136354072559706) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362584112) (lf 1035953265466703968) (lf 4362584112) (lf 4362584112)) (node (lf 122060489244874) (lf 1071964475802632260) (lf 122060489244874) (lf 122060489244874)) (lf 3162411)) (node (node (lf 1351717) (lf 7822239241346715402292) (lf 1351717) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 7969885227341442498568) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 15504023753) (lf 1106006))) (node (node (node (lf 1105927) (lf 126450683002891) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 8633977048683239768122) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 909820588183601172) (lf 130305886822541) (lf 130305886822541)) (lf 811059)) (node (node (lf 11879456909) (lf 136351656640566) (lf 11879456909) (lf 11879456909)) (node (lf 134152768102578) (lf 1117002666804510792) (lf 134152768102578) (lf 134152768102578)) (node (lf 1744981) (lf 7305658340891777351716) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 10738704524) (lf 900805693153017884) (lf 10738704524) (lf 10738704524)) (node (lf 13624713411) (lf 134702523793446) (lf 13624713411) (lf 13624713411)) (node (lf 122610177917086) (lf 972886377069330494) (lf 122610177917086) (lf 122610177917086)) (lf 3227973)) (node (node (lf 99517413499013) (lf 9150485879449511854132) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 891789696731086860) (lf 48933166964745) (lf 48933166964745)) (lf 61030076604459) (lf 1053928084040663068))) (node (node (node (lf 1138699) (lf 1053967664244621323) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 954868679890862144) (lf 4228243499) (lf 4228243499)) (node (lf 7449731143) (lf 7305658333195195957270) (lf 7449731143) (lf 7449731143)) (lf 2007253)) (node (node (lf 14161207443) (lf 13422477384) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 1026932871938179148) (lf 12416639157) (lf 12416639157)) (node (lf 4353854988144777773126) (lf 909828290939273254) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3293455)) (node (node (lf 14966579355) (lf 8633895976193365557292) (lf 14966579355) (lf 14966579355)) (node (lf 42336097181701) (lf 972852292208459784) (lf 42336097181701) (lf 42336097181701)) (lf 15772459235) (lf 3211601)) (node (node (lf 11879637157) (lf 7379562420672666271798) (lf 11879637157) (lf 11879637157)) (node (lf 119311039013061) (lf 7305604284502109274124) (lf 119311039013061) (lf 119311039013061)) (lf 16175177963) (lf 1080962874132037643))))) (node (node (node (node (node (lf 155653) (lf 981884783653765174) (lf 155653) (lf 155653)) (node (lf 1515687) (lf 8633941017687197483062) (lf 1515687) (lf 1515687)) (node (lf 13490495625) (lf 7231844329804901122060) (lf 13490495625) (lf 13490495625)) (lf 16175177933)) (node (node (lf 1155211) (lf 1053968763756265483) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 105559559422016) (lf 11879702699) (lf 11879702699)) (node (lf 16040730831) (lf 891813891356016662) (lf 16040730831) (lf 16040730831)) (lf 8121147447)) (node (node (lf 46732801187861) (lf 128656283091016) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 9150666036628746534988) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348809) (lf 891803990382592038) (lf 53332287348809) (lf 53332287348809)) (lf 3277077)) (node (node (lf 1297071879269629980) (lf 7527172396562072010796) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 97926090784102505085681668) (lf 5903651732698609958920) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15772442819) (lf 3227993))) (node (node (node (lf 1597573) (lf 109957605818379) (lf 1597573) (lf 1597573)) (node (lf 58827831861283) (lf 9150503894947532996662) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410282221763) (lf 7453376395475658784780) (lf 120410282221763) (lf 120410282221763)) (lf 16175194347)) (node (node (lf 112711552966797) (lf 126454307012636) (lf 112711552966797) (lf 112711552966797)) (node (lf 12953460909) (lf 8855355999663247949896) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192777) (lf 7969714100451206758426) (lf 62128917192777) (lf 62128917192777)) (lf 16711884985)) (node (node (lf 85231410240267290920763402) (lf 136353669906516) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 125351037239382) (lf 35738356244527) (lf 35738356244527)) (node (lf 1794139) (lf 972878686393663536) (lf 1794139) (lf 1794139)) (lf 3211553)) (node (node (lf 3422855203) (lf 1053936877918928940) (lf 3422855203) (lf 3422855203)) (node (lf 125908377182341) (lf 972878683709308936) (lf 125908377182341) (lf 125908377182341)) (lf 15504007367) (lf 9060483083))) (node (node (node (lf 2483134469) (lf 116557561462868) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695749628042) (lf 9150611981338590085174) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43985633099788) (lf 87965091233812) (lf 43985633099788) (lf 43985633099788)) (lf 16175194321)) (node (node (lf 1433739) (lf 12080382004) (lf 1433739) (lf 1433739)) (node (lf 12282388643) (lf 1117002666804428872) (lf 12282388643) (lf 12282388643)) (node (lf 5839167571) (lf 7674737332057157451802) (lf 5839167571) (lf 5839167571)) (lf 2105537)) (node (node (lf 18143888236565) (lf 126459138850916) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115221553312) (lf 8855473108646722584676) (lf 106115221553312) (lf 106115221553312)) (node (lf 1826911) (lf 1071965575314260038) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 10773132750418740527108) (lf 9150404814656219037748) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 927851487757353094) (lf 8781623031379431981064) (lf 927851487757353094) (lf 927851487757353094)) (lf 1892553) (lf 1138784))) (node (node (node (lf 1122439) (lf 1117012562409111559) (lf 1122439) (lf 1122439)) (node (lf 792728653582860428) (lf 7527172407557188288576) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062962225558880396) (lf 118759604551700) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 2007251)) (node (node (lf 11879587985) (lf 136351925076026) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8634112164368642523208) (lf 34638307581975) (lf 34638307581975)) (node (lf 46734747664404) (lf 891802890870964260) (lf 46734747664404) (lf 46734747664404)) (lf 3326217)) (node (node (lf 6375612447) (lf 954848888681562140) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 1103500669115629636) (lf 15235342531) (lf 15235342531)) (node (lf 53332622901328) (lf 7969930296323065118788) (lf 53332622901328) (lf 53332622901328)) (lf 3211591)) (node (node (lf 1368103) (lf 9150539922645040398388) (lf 1368103) (lf 1368103)) (node (lf 396360752573235268) (lf 1071933684510261260) (lf 396360752573235268) (lf 396360752573235268)) (lf 131407546245323) (lf 94564442800139)))) (node (node (node (node (lf 548871) (lf 954868683179196480) (lf 548871) (lf 548871)) (node (lf 12416491657) (lf 8043681236124437119030) (lf 12416491657) (lf 12416491657)) (node (lf 14564270217) (lf 828753600296828940) (lf 14564270217) (lf 14564270217)) (lf 15906480301)) (node (node (lf 1155085) (lf 1080992560946429963) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 1116998268757999680) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 7969876227838769135638) (lf 14966972615) (lf 14966972615)) (lf 2040055)) (node (node (lf 10182981059645083369476) (lf 13690912844) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1531963) (lf 1053958868151484500) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 7969885243834116915238) (lf 66526963769429) (lf 66526963769429)) (lf 3211543)) (node (node (lf 1297089473536073756) (lf 900814489917128748) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 112713432342723) (lf 7305631303900850290696) (lf 112713432342723) (lf 112713432342723)) (lf 6778798148) (lf 3244383))) (node (node (node (lf 1204363) (lf 1117002666804314123) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 8855392018564662329398) (lf 102816082665643) (lf 102816082665643)) (node (lf 129207314768067) (lf 693636807732150292) (lf 129207314768067) (lf 129207314768067)) (lf 16040943847)) (node (node (lf 7527046286980976582794) (lf 109962706092076) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460881) (lf 954873078608461896) (lf 12953460881) (lf 12953460881)) (node (lf 12396716473473078771784) (lf 828753601236353050) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 17181868268)) (node (node (lf 102815008792731) (lf 15435874390) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638576148527) (lf 1053967664244621398) (lf 34638576148527) (lf 34638576148527)) (node (lf 51683154083866) (lf 114361557975102) (lf 51683154083866) (lf 51683154083866)) (lf 3309861)) (node (node (lf 15235063971) (lf 1053936877919010860) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 891787497708175368) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 12214919222))) (node (node (node (lf 9463472261) (lf 1080980467862077524) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 7527172404258653405242) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323595) (lf 972865486348091412) (lf 130306155323595) (lf 130306155323595)) (lf 17248952529)) (node (node (lf 1695879) (lf 105565330604086) (lf 1695879) (lf 1695879)) (node (lf 6863008549520194945170) (lf 8634058121173113978952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107619411) (lf 936849888300892192) (lf 6107619411) (lf 6107619411)) (lf 3162371)) (node (node (lf 17594132414484) (lf 136354877866086) (lf 17594132414484) (lf 17594132414484)) (node (lf 1153027619828400288) (lf 134702523547656) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 12913153249393756520526) (lf 999913478834339920) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3309873)) (node (node (lf 125905692565667) (lf 7527172400960118521908) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 738667307118788620) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2040037) (lf 16107233392))) (node (node (node (lf 1122313) (lf 126450683084811) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 900825485033406528) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465223) (lf 972891874627551252) (lf 5436465223) (lf 5436465223)) (lf 2023603)) (node (node (lf 1204243) (lf 12885688384) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9150666034429723279432) (lf 101717107859607) (lf 101717107859607)) (node (lf 134154915848402) (lf 828755801064947750) (lf 134154915848402) (lf 134154915848402)) (lf 3260685)) (node (node (lf 4228112407) (lf 1116978477548617756) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 5903588682303826657288) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 8191327255104513048646) (lf 1859683) (lf 1859683)) (lf 3342663)) (node (node (lf 10847144912193109417990) (lf 981883681256456244) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 110514274869385) (lf 6051225687487578062860) (lf 110514274869385) (lf 110514274869385)) (lf 131407411765419) (lf 1080958477897957420)))) (node (node (node (node (lf 286739) (lf 918844284475113544) (lf 286739) (lf 286739)) (node (lf 1515697) (lf 8633977046484216512566) (lf 1515697) (lf 1515697)) (node (lf 58829174317131) (lf 7674611223571009454092) (lf 58829174317131) (lf 58829174317131)) (lf 62129856929871)) (node (node (lf 9887797121270128132100) (lf 94568469331996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 9150666030031676768320) (lf 62126769446959) (lf 62126769446959)) (node (lf 1712209) (lf 7969930271034297679894) (lf 1712209) (lf 1712209)) (lf 16577781943)) (node (node (lf 86871553228934) (lf 131955086458956) (lf 86871553228934) (lf 86871553228934)) (node (lf 34088820293658) (lf 1026937269984690260) (lf 34088820293658) (lf 34088820293658)) (node (lf 12691900407449987498056) (lf 909828291207708714) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3326231)) (node (node (lf 88521290514576) (lf 8855337969871575646252) (lf 88521290514576) (lf 88521290514576)) (node (lf 125908377182403) (lf 7969741112153366380552) (lf 125908377182403) (lf 125908377182403)) (lf 15906676933) (lf 3162479))) (node (node (node (lf 1597587) (lf 1026932871938015243) (lf 1597587) (lf 1597587)) (node (lf 129205167038635) (lf 1026920777310191670) (lf 129205167038635) (lf 129205167038635)) (node (lf 8634058123378647646346) (lf 765696601867108372) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1974385)) (node (node (lf 647199) (lf 11543511084) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 8855392028460266979400) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579089) (lf 765696603209416730) (lf 132505178579089) (lf 132505178579089)) (lf 16577847519)) (node (node (lf 120409073885339) (lf 125358956118106) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 1117012562409160794) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 936856486981271620) (lf 122610245066907) (lf 122610245066907)) (lf 3260711)) (node (node (lf 12013887651) (lf 9150638997438796218412) (lf 12013887651) (lf 12013887651)) (node (lf 47834058006599) (lf 7969876220142187741192) (lf 47834058006599) (lf 47834058006599)) (lf 135805189808295) (lf 13422878792))) (node (node (node (lf 13221601413) (lf 119856096297046) (lf 13221601413) (lf 13221601413)) (node (lf 24741830492172) (lf 900822186498523194) (lf 24741830492172) (lf 24741830492172)) (node (lf 130306155323589) (lf 101166210138132) (lf 130306155323589) (lf 130306155323589)) (lf 974931)) (node (node (lf 7600842271574581133446) (lf 12214599734) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557179412) (lf 1035937872303882312) (lf 3557179412) (lf 3557179412)) (node (lf 14698569923) (lf 7969885240535582031904) (lf 14698569923) (lf 14698569923)) (lf 3293443)) (node (node (lf 10738704538) (lf 7379562406379015110684) (lf 10738704538) (lf 10738704538)) (node (lf 5033746499) (lf 1103490769752735756) (lf 5033746499) (lf 5033746499)) (node (lf 12913148743045081579550) (lf 972885277557686334) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3350935)) (node (node (lf 15369347237) (lf 900818887963639860) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 101164465160204) (lf 40136939708425) (lf 40136939708425)) (lf 2040009) (lf 16644137080))) (node (node (node (lf 145140366778374) (lf 136348502524000) (lf 145140366778374) (lf 145140366778374)) (node (lf 4228259887) (lf 9150485886046581620800) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 7305649325995941199894) (lf 6375989323) (lf 6375989323)) (lf 1108019663920054450)) (node (node (lf 1812127763) (lf 136352327729216) (lf 1812127763) (lf 1812127763)) (node (lf 1107986675685179542) (lf 1080976068271849548) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 52232775720983) (lf 101166210334758) (lf 52232775720983) (lf 52232775720983)) (lf 3211535)) (node (node (lf 10805829783) (lf 7527091331768779194412) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150531) (lf 101164196724744) (lf 55530505150531) (lf 55530505150531)) (lf 7181492323) (lf 3293515)) (node (node (lf 15503581351) (lf 1116991671688233012) (lf 15503581351) (lf 15503581351)) (node (lf 14564270279) (lf 828747003226963980) (lf 14564270279) (lf 14564270279)) (lf 1071986469458493610) (lf 98962489376779)))) (node (node (node (node (lf 1106053) (lf 109960223178824) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 918834385313693750) (lf 1400875) (lf 1400875)) (node (lf 99739700883462732043010058) (lf 936849886958714892) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 13503521126143666798638)) (node (node (lf 112711552868493) (lf 116558702215196) (lf 112711552868493) (lf 112711552868493)) (node (lf 11216124835161333678124) (lf 918844281589432392) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62128917192783) (lf 6493974574551758274586) (lf 62128917192783) (lf 62128917192783)) (lf 8121139288)) (node (node (lf 1269787) (lf 14227865684) (lf 1269787) (lf 1269787)) (node (lf 12550815898) (lf 8855473099850629562452) (lf 12550815898) (lf 12550815898)) (node (lf 14564360392) (lf 8781532978078582079530) (lf 14564360392) (lf 14564360392)) (lf 3277083)) (node (node (lf 105563922071696) (lf 954857685445673004) (lf 105563922071696) (lf 105563922071696)) (node (lf 117111478853765) (lf 882806691161735176) (lf 117111478853765) (lf 117111478853765)) (lf 65428391780423) (lf 3252619))) (node (node (node (lf 1409359877) (lf 1080976068271767563) (lf 1409359877) (lf 1409359877)) (node (lf 6862972516324592599178) (lf 981884780768084022) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 936833390257324052) (lf 44535388921869) (lf 44535388921869)) (lf 62129789599792)) (node (node (lf 1302673) (lf 136350985551916) (lf 1302673) (lf 1302673)) (node (lf 12550840499) (lf 1026930672914841672) (lf 12550840499) (lf 12550840499)) (node (lf 1080978823360118928) (lf 936849887898239002) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 17181819102)) (node (node (lf 8043618172539944263818) (lf 15301640288) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 4362584096) (lf 1117018059967332448) (lf 4362584096) (lf 4362584096)) (node (lf 122060489244826) (lf 909835988728627270) (lf 122060489244826) (lf 122060489244826)) (lf 3195179)) (node (node (lf 29140078338083) (lf 819754093999734836) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217785703672605851654) (lf 8191246156226359771144) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1892581) (lf 1138774))) (node (node (node (lf 73735) (lf 128652189450326) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 8855337977568157040698) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697860) (lf 96761184387092) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 679987)) (node (node (lf 14026940557) (lf 109963645616186) (lf 14026940557) (lf 14026940557)) (node (lf 134152566751396) (lf 8486529204579442917448) (lf 134152566751396) (lf 134152566751396)) (node (lf 48933972369429) (lf 828755800930730020) (lf 48933972369429) (lf 48933972369429)) (lf 3211529)) (node (node (lf 1302559) (lf 8043681221830785957916) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 134703329247300) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 972891874627551294) (lf 53332690018385) (lf 53332690018385)) (lf 3260741)) (node (node (lf 125906229502117) (lf 918833286473154612) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 909804095509004300) (lf 48933703852101) (lf 48933703852101)) (lf 60480320979018) (lf 1116978478823964700))) (node (node (node (lf 106507) (lf 1080989262411497483) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 8412670166292385923136) (lf 7449468971) (lf 7449468971)) (node (lf 7449862223) (lf 7969741119849947774998) (lf 7449862223) (lf 7449862223)) (lf 2007221)) (node (node (lf 12013756563) (lf 119860189937736) (lf 12013756563) (lf 12013756563)) (node (lf 136901614297269) (lf 1117004865827766348) (lf 136901614297269) (lf 136901614297269)) (node (lf 1777753) (lf 936849888703545382) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 14966579351) (lf 9150404810258172526636) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 828744803935240200) (lf 55531042054213) (lf 55531042054213)) (lf 15369789635) (lf 3244369)) (node (node (lf 12416508069) (lf 7527136373262611120182) (lf 12416508069) (lf 12416508069)) (node (lf 14027399365) (lf 7674539165976971395084) (lf 14027399365) (lf 14027399365)) (lf 15906726117) (lf 900819985864507399))))) (node (node (node (node (node (lf 286725) (lf 100064618610742) (lf 286725) (lf 286725)) (node (lf 1368201) (lf 7527172402059630149686) (lf 1368201) (lf 1368201)) (node (lf 14564335817) (lf 7305631306099873546252) (lf 14564335817) (lf 14564335817)) (lf 16175177901)) (node (node (lf 1269899) (lf 1080990361923141643) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 1116998268757917760) (lf 11879702695) (lf 11879702695)) (node (lf 13893198023) (lf 936849887629803542) (lf 13893198023) (lf 13893198023)) (lf 7986798679)) (node (node (lf 46732801122309) (lf 131954818023496) (lf 46732801122309) (lf 46732801122309)) (node (lf 16711622837) (lf 981901273039814740) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769431) (lf 7305793449980110340134) (lf 66526963769431) (lf 66526963769431)) (lf 3293461)) (node (node (lf 1297089471455674396) (lf 7822320301741961707564) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 97926681079912863791333380) (lf 828747002958528520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15772442787) (lf 3277145))) (node (node (node (lf 1204359) (lf 1053952273028038728) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 954863183003811894) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129206375243971) (lf 7674737324360576057356) (lf 129206375243971) (lf 129206375243971)) (lf 132507192090799)) (node (node (lf 6346382602072256233604) (lf 131951865233436) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 9150503904843137646664) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292552) (lf 6272631660065350516762) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 9445854497302812229816)) (node (node (lf 85232590831888008332066826) (lf 14630469718) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 128649974775894) (lf 35738356244511) (lf 35738356244511)) (node (lf 52232909840411) (lf 891809487940730928) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 2886000675) (lf 1080958476085805100) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172896167502018) (lf 999900281473581064) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577847527) (lf 10470121500))) (node (node (node (lf 4630618117) (lf 1026937272601968724) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 9150639002936354357302) (lf 1417261) (lf 1417261)) (node (lf 42336164282380) (lf 882793492458504212) (lf 42336164282380) (lf 42336164282380)) (lf 141303419363505)) (node (node (lf 1695883) (lf 125356405981236) (lf 1695883) (lf 1695883)) (node (lf 12282388627) (lf 981894676372734024) (lf 12282388627) (lf 12282388627)) (node (lf 6107603027) (lf 828753601639006240) (lf 6107603027) (lf 6107603027)) (lf 17249018097)) (node (node (lf 18143888236557) (lf 131956697071716) (lf 18143888236557) (lf 18143888236557)) (node (lf 140750441873584) (lf 9150621013826612281444) (lf 140750441873584) (lf 140750441873584)) (node (lf 53332690034775) (lf 936859785516154954) (lf 53332690034775) (lf 53332690034775)) (lf 3211569)) (node (node (lf 10773348923200854310916) (lf 7379535397975390371892) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486430125394151096454) (lf 675616911396077580) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712081637) (lf 15301959780))) (node (node (node (lf 1237127) (lf 1117012562409111563) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907620) (lf 7822320312737077985344) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1062963875027648652) (lf 936857579513495572) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 2007219)) (node (node (lf 14027071633) (lf 109964048269376) (lf 14027071633) (lf 14027071633)) (node (lf 65425170161703) (lf 9150620998433449492552) (lf 65425170161703) (lf 65425170161703)) (node (lf 48384216432660) (lf 7674737337554715590692) (lf 48384216432660) (lf 48384216432660)) (lf 3178765)) (node (node (lf 2080595991) (lf 954848889352650780) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 1103500669249847366) (lf 14161633475) (lf 14161633475)) (node (lf 53332622901280) (lf 8781560015069509140550) (lf 53332622901280) (lf 53332622901280)) (lf 3227975)) (node (node (lf 10846928735012479320070) (lf 98962489655348) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455614661) (lf 5682272791614206427148) (lf 114912455614661) (lf 114912455614661)) (lf 131407546245291) (lf 94567328907308)))) (node (node (node (node (lf 155659) (lf 981890281211904064) (lf 155659) (lf 155659)) (node (lf 1515685) (lf 900819987475267638) (lf 1515685) (lf 1515685)) (node (lf 7969930299079227113608) (lf 7305658327697637818380) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 8855504637150434525356)) (node (node (lf 42334217805837) (lf 1117021359777448042) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040452263) (lf 8634103152771341254720) (lf 16040452263) (lf 16040452263)) (node (lf 16040714439) (lf 7453376400973216923670) (lf 16040714439) (lf 16040714439)) (lf 16712130743)) (node (node (lf 10256632915856606773254) (lf 119860458373196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 1117009263874195540) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 7969930279830390702118) (lf 66526426865737) (lf 66526426865737)) (lf 3227927)) (node (node (lf 106113677910173) (lf 8412616112101741101100) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111478853827) (lf 7969714090555602108424) (lf 117111478853827) (lf 117111478853827)) (lf 6778798116) (lf 3277151))) (node (node (node (lf 1335435) (lf 1117002668079775816) (lf 1335435) (lf 1335435)) (node (lf 129204361732267) (lf 9150539923744552026166) (lf 129204361732267) (lf 129204361732267)) (node (lf 8043708269824413548682) (lf 765694402843820052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040943823)) (node (node (lf 7527046286980775231620) (lf 116559775957036) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8855301943827497320592) (lf 8412670170690432434248) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 114912858317001) (lf 7305658335394219212826) (lf 114912858317001) (lf 114912858317001)) (lf 17249001711)) (node (node (lf 120407194837147) (lf 16107044950) (lf 120407194837147) (lf 120407194837147)) (node (lf 34638576148511) (lf 1080989262411497558) (lf 34638576148511) (lf 34638576148511)) (node (lf 51683154018330) (lf 118759604551742) (lf 51683154018330) (lf 51683154018330)) (lf 3162407)) (node (node (lf 11476983971) (lf 1116987273641721900) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 972852292208803848) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143526599) (lf 12214951990))) (node (node (node (lf 11074084997) (lf 1117009263874179079) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 7822320309438543102010) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724082829) (lf 765702099425329172) (lf 114912724082829) (lf 114912724082829)) (lf 16174948529)) (node (node (lf 1433759) (lf 109963377180726) (lf 1433759) (lf 1433759)) (node (lf 1482805) (lf 8855419050058031251528) (lf 1482805) (lf 1482805)) (node (lf 14698586323) (lf 972878685319921696) (lf 14698586323) (lf 14698586323)) (lf 3195139)) (node (node (lf 17594132365324) (lf 136355146301546) (lf 17594132365324) (lf 17594132365324)) (node (lf 1597507) (lf 1103490769484300296) (lf 1597507) (lf 1597507)) (node (lf 105784551419033653416149022) (lf 999917876880851032) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162431)) (node (node (lf 125906229436579) (lf 7822320306140008218676) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 747674506507747340) (lf 1646665) (lf 1646665)) (lf 1876169) (lf 16643981319))) (node (node (node (lf 145136138895364) (lf 128651921014880) (lf 145136138895364) (lf 145136138895364)) (node (lf 1433647) (lf 8412616123096857378880) (lf 1433647) (lf 1433647)) (node (lf 6376005711) (lf 6272586621870053474326) (lf 6376005711) (lf 6376005711)) (lf 1859795)) (node (node (lf 1543675923) (lf 125357211287616) (lf 1543675923) (lf 1543675923)) (node (lf 828762948696850582) (lf 954875277631717452) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 134154714497220) (lf 7231889380094826070054) (lf 134154714497220) (lf 134154714497220)) (lf 3293453)) (node (node (lf 6375596055) (lf 1116978477548699676) (lf 6375596055) (lf 6375596055)) (node (lf 42336097181763) (lf 7305541231908302716936) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 8191327260602071187536) (lf 6913040483) (lf 6913040483)) (lf 3162443)) (node (node (lf 88859811120685952352403462) (lf 9150566944242804670516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119311039013063) (lf 6125012663782550487052) (lf 119311039013063) (lf 119311039013063)) (lf 129207851638955) (lf 1116987274916986924)))) (node (node (node (node (lf 548883) (lf 954873077803057159) (lf 548883) (lf 548883)) (node (lf 1450121) (lf 8855337975369133785142) (lf 1450121) (lf 1450121)) (node (lf 58829979623499) (lf 882806691430170636) (lf 58829979623499) (lf 58829979623499)) (lf 62129856897071)) (node (node (lf 81000834017453136196747268) (lf 100066027552796) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 62126769446957) (lf 7822338331533634011208) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523156041) (lf 8781623039076013375510) (lf 44535523156041) (lf 44535523156041)) (lf 2039929)) (node (node (lf 100065692762246) (lf 136353133035596) (lf 100065692762246) (lf 100065692762246)) (node (lf 32438948806682) (lf 1035944469373648980) (lf 32438948806682) (lf 32438948806682)) (node (lf 12691900407449987481672) (lf 936849888971980842) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3162395)) (node (node (lf 105563922088092) (lf 9150485875051465343020) (lf 105563922088092) (lf 105563922088092)) (node (lf 117111747322053) (lf 7305676339897124077576) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845) (lf 3285391))) (node (node (node (lf 1597603) (lf 1035940071326973963) (lf 1597603) (lf 1597603)) (node (lf 102816082649251) (lf 1053942375477067830) (lf 102816082649251) (lf 102816082649251)) (node (lf 8634058124478159274122) (lf 792718200033984532) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 62129856716849)) (node (node (lf 9961593105864873558022) (lf 125355869110316) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 3557187603) (lf 9150539933640156676168) (lf 3557187603) (lf 3557187603)) (node (lf 1080978823360118984) (lf 7305703371390492999706) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 140753999085790)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581121) (lf 9150612001129799385178) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 972885284000301124) (lf 122610245001371) (lf 122610245001371)) (lf 3309863)) (node (node (lf 15235113123) (lf 7379517383576880857140) (lf 15235113123) (lf 15235113123)) (node (lf 56630151028807) (lf 7453376393276635529224) (lf 56630151028807) (lf 56630151028807)) (lf 9076870067985174806694) (lf 13691314252))) (node (node (node (lf 13221798021) (lf 9060483158) (lf 13221798021) (lf 13221798021)) (node (lf 26391299260428) (lf 8412616119798322495546) (lf 26391299260428) (lf 26391299260428)) (node (lf 114912724033677) (lf 792726996127137812) (lf 114912724033677) (lf 114912724033677)) (lf 974899)) (node (node (lf 9731940489) (lf 125356540198966) (lf 9731940489) (lf 9731940489)) (node (lf 3557064724) (lf 1053952271081799752) (lf 3557064724) (lf 3557064724)) (node (lf 14698569875) (lf 7969930276531855818784) (lf 14698569875) (lf 14698569875)) (lf 3318163)) (node (node (lf 87971467575436) (lf 9150449837458353291292) (lf 87971467575436) (lf 87971467575436)) (node (lf 6644359235) (lf 1103490770423824406) (lf 6644359235) (lf 6644359235)) (node (lf 14967070927) (lf 909835981346619454) (lf 14967070927) (lf 14967070927)) (lf 3178821)) (node (node (lf 12148056197) (lf 8486403092794760036404) (lf 12148056197) (lf 12148056197)) (node (lf 48933703852103) (lf 76969974857740) (lf 48933703852103) (lf 48933703852103)) (lf 1117024664420122824) (lf 954848892238331932))) (node (node (node (lf 13490069641) (lf 136348770959456) (lf 13490069641) (lf 13490069641)) (node (lf 7449485359) (lf 7822338327135587500096) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 7969732112650693017622) (lf 7449731147) (lf 7449731147)) (lf 2040053)) (node (node (lf 10403111059) (lf 112163608428616) (lf 10403111059) (lf 10403111059)) (node (lf 1107986125593821334) (lf 1117004865827684428) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 48934106488855) (lf 882806693175001126) (lf 48934106488855) (lf 48934106488855)) (lf 3244303)) (node (node (lf 14966595743) (lf 7822239236948668891180) (lf 14966595743) (lf 14966595743)) (node (lf 46734412161093) (lf 891787497707831304) (lf 46734412161093) (lf 46734412161093)) (lf 7181459523) (lf 3342667)) (node (node (lf 15503646887) (lf 9150611980239078457396) (lf 15503646887) (lf 15503646887)) (node (lf 119310502125705) (lf 693631312589963276) (lf 119310502125705) (lf 119310502125705)) (lf 1062978719843958954) (lf 1026919677798285323)))) (node (node (node (node (lf 1138821) (lf 981894678989979720) (lf 1138821) (lf 1138821)) (node (lf 25841543503907) (lf 918834385984782390) (lf 25841543503907) (lf 25841543503907)) (node (lf 99740291179273090748661770) (lf 972878683977744396) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13503521126143398363182)) (node (node (lf 95118293049477) (lf 10469687324) (lf 95118293049477) (lf 95118293049477)) (node (lf 1369155863667154990) (lf 8412634141893413404744) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 53331750395977) (lf 7231844337501482516506) (lf 53331750395977) (lf 53331750395977)) (lf 991320)) (node (node (lf 50031738724379) (lf 125358553464916) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550750362) (lf 9150639019429028773972) (lf 12550750362) (lf 12550750362)) (node (lf 16644776148) (lf 7674737340853250474026) (lf 16644776148) (lf 16644776148)) (lf 3293467)) (node (node (lf 1335331) (lf 8486457131592242069548) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 891813890416492552) (lf 125908377247941) (lf 125908377247941)) (lf 61029808136231) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1117004867103031372) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 9150566945342316298294) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 972862187813158932) (lf 42336231399437) (lf 42336231399437)) (lf 7583957040)) (node (node (lf 1433745) (lf 109963242962996) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 1035937872303800392) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823360086160) (lf 999900282681540634) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16510730462)) (node (node (lf 8043618171440365453450) (lf 15435874400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362469408) (lf 1117019159478976608) (lf 4362469408) (lf 4362469408)) (node (lf 122060489179290) (lf 936857586492899398) (lf 122060489179290) (lf 122060489179290)) (lf 3244331)) (node (node (lf 55528894275619) (lf 8043600170231632674868) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 7969930263337716285448) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16712081639) (lf 14630838362))) (node (node (node (lf 188423) (lf 131950455947350) (lf 188423) (lf 188423)) (node (lf 130303739125901) (lf 9150485882748046737466) (lf 130303739125901) (lf 130303739125901)) (node (lf 936861435992506508) (lf 909823886718533652) (lf 936861435992506508) (lf 936861435992506508)) (lf 64877763379250)) (node (node (lf 10805715081) (lf 12482953274) (lf 10805715081) (lf 10805715081)) (node (lf 134152768102564) (lf 8634103157169387765832) (lf 134152768102564) (lf 134152768102564)) (node (lf 48933972254741) (lf 7305703376888051138596) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 2214846491) (lf 900805693824106524) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 134703463465030) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 7674737355146901635140) (lf 53332690018337) (lf 53332690018337)) (lf 3293509)) (node (node (lf 125905692565637) (lf 9150503893848021368884) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 936825693675880460) (lf 44535120437257) (lf 44535120437257)) (lf 60480320978986) (lf 810742494416699403))) (node (node (node (lf 221195) (lf 1117018059967332359) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 8486457142587358347328) (lf 4228243495) (lf 4228243495)) (node (lf 14027448523) (lf 828755799991205910) (lf 14027448523) (lf 14027448523)) (lf 2023543)) (node (node (lf 14161240211) (lf 13422559304) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 9150611993433217990732) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 972878685722574886) (lf 53332287348821) (lf 53332287348821)) (lf 3178773)) (node (node (lf 1318945) (lf 7379535393577343860780) (lf 1318945) (lf 1318945)) (node (lf 55531042086981) (lf 7305586267904576503816) (lf 55531042086981) (lf 55531042086981)) (lf 15369789603) (lf 3293521)) (node (node (lf 1368229) (lf 7822284278442500816950) (lf 1368229) (lf 1368229)) (node (lf 114912455598217) (lf 7969687071156861091852) (lf 114912455598217) (lf 114912455598217)) (lf 15906726093) (lf 900819985864507403))))))
set_option maxRecDepth 524288 in
private def p26463 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3aa60af8ea89ba702246e94d9180d636426c7c0e31b1d3ab60738da2885f022c21740af810a02ba055c08501550b7633e82dc8863022c2184435811610d20fcc06903f109160448244847b022411e423f811208fa120c0890481362e0448d8a8487022412144ed8cf613b21e3c06b078d046e033811a80f3019403c40a9810a02a2053c085014d02b604280ac822b019c08a45998cf21662278c67b09e113ae33d84ea89df19ec27742db8cfa0b6a16fc67d05bd0b6633e82d88d4f19dc3534d85810e361209dc087027504e60438138827f021c09f43c980d60f221e5c06b079536ee33e8dba9b6f0d846db478b80a21e2a6bcc0691af13aae30486ac9d5301fc078814502493a9e2c28038822f019c08b4ea586861ab4304830303c5046603381189d4718341334ea184ea0ce414c474780ce05d408c473d8e8e1cf274fc60d08b901be02e806e9d3b191425f43cd80d60f3274dc3cf1d331a9429047538c0209a239bc7910ea51c7e38f87369bff05b46ff47778eaa1dda38bc79f0e2d3a5e03e824f008a024274ac035075d3a4e15a865e9d2305d406a4e3f806e0eba6cace3f04551be60288d948a5314a432f41e980c207a205bc6f9016d3a3e03082e51c1d3a360748e8b89060352744ce2d01291c163cb87049d0f0f6431b84a89d0b0ce40c24e83810238e2740c7630db538a602e80831c5239ba727ce4f031539a61aa8e689c1f383c05b4def84f237ba3b8c7a10ee11bce044828501a910ce045843280e7017405b86f30f3e1b6c03980071be139f607281949c23047c3d34767816e384408846f7816e1bcc37b879f0f3a1b6c3b38e7d077510de04584369cff0f7c2534e7982d201fc73c4e7d801201ca73dc2e51bfd39e607a82e51c7139de345865e9ceb00ec04a4e738dbe1cfa737c46b00ba0d547374e7180ba39be1ec83bc8dfb1bf405b4e6d816e1bcc3cf86db00e539ae02e81109cd3176c2104d9d8ac23672733c6df0ef90c46188865e9ccb1bcc05b4df19be207a2725ce4b0e6d398602e8e609cc71b7c3a4407580ba01d2730c03f00dd397e1398dfe9cbb01746fd4e5b86720a7a70dc561095937fe02e8e1b0f221cdc0f38015000e37fa70dc05d0dc61c4c70d4e0f9c1e07b23a8c7970ea1380605b8e010315381600d80b71c0a1b3a3a1c7910e85396606984be9caf019c0be81148eb71e743ad476d8eaa1db238fc7910e3d38b671680b68deb1bd405b4e07861e02dc70381249b3b02dc2568d9d0de5395602e809100e2394e36f86ea9ca313342a3852c844f02041134e4f8e1e1c9a726c7810eaa1bc2725c7910ddd38c604280db04c238c236cc6d90f011bee37d80b69c930ad416a4e47856a0c5a0fdc1fb05e11c0638087a10db9391615a83149c87121406a4e41856a0b4a71fc0b71c0a1cf239dc79f0e751cce3ce87329c7b1c9c36fc79d0dbd38ee0a281849c6701847194e3980be02dc70881129c6f039c0cd4e35841e099a719c03d00dd1ba63d086e89c63014c0534e2f8f421cf2707ce0f0e6538860308e209c5b1bcc3cf86e69c57093c14d4e298eda1b6605b86d90df9389e37b80b69c4b02dc1de86f71c471e743b34e21834e07a270fc35509f20f0270ec0d5005a045270dc06f000a043a70cc0910532385e37487478f421d1a70ac08b1c2711fc06a474d8e9a02da387c79d0e1d38463878e0f8f3a1bda3a6c6f91b7e043a36bc6d70e991c2e3cf870a9c1b017c01f8dfb80de37b605b8ded0db51c763cb871c8e5f37ec3974e0b82ce043a704c79f0e5d1c663d087188ec71e7c3b14e078e3238163d086f49c071c8c0c34e019bda1c8a09ec08702791c4638887970e6937fe087806f1bfb1c2c6fdc79f0db537e63928df78f421c026dac08b1b6937d636b87369be715c42ee4df18e6e02dc36b86fa8283021c0a04def834e079a0a0c0f7028137b63cf86f29bd7125422e4de9810e05026f3c6810d3506ce36186290d7106c60d881b30ce9379625285649bc7026c2334de18d021a626eec67d1bb91a76283869c9bbf13142714ddd85760b6a6edc18306793766364867706121a9a6ebc68d0d71375618e831f059208fa6e9c28b047d3746304839f08b913062ff842908b912de25b80c10981373e2808dcd898a13826ccc3611b31372e045848706c210da6e4c0bd1b8f03042ad474f8f3e1d3a6e2c6c50d590f1603583c49b87019406f80789b831da46dfc7970e2136f61e385a58b4a16ac33a4dbb857a0b626dcc0c7019a00e20d6c1ab035a19d26dbc06b090e0f126dac489086d36ce35285229b630194073840900f136be06f8175032536b62418dab82ee156a6d4c46b0955369e06f817503291e2e06f8065080601e20cec79f0f15065e0ce80bd032d369633b868d0d4d368e24184be9b43033c0cc4d9f894e1d8c6cec79f0ef1366e34686910bad36660458487085d365e0bb81949b27022c1ad8d929b1f12046c74d9580ca038c1ff80789b27112c23f842e9b2312041f983c49b1f0fcc25f46658cca1ab26c6c4170a55362e0d7823c9b1318343564d87882e14c26c2c0ff0275360e342869c9b03134426980389aff1a7432b82d29afb0a5c31f4d7b85720c8c1894d79835e0a2c0fc4d778a8e35d6266852a950b2a14283850914d92a165348511150929d65438a8d0a0a29d26b9c29704a135c625084a515f9) (q (ReplayFast.packedGroup 6 0x214043815699530214044808717da329c1258ca89fd306ec7204fe7899e150264dc6c50d7530d60428089010e2fc464d814b18693f6e08f8862988b15c42c742eb8d0a0baa601cfdb188a05246014fe58cfa1ab218ac11f06293f8e25f8462901f0c8c362880e9ca700ec0388e530f313f8601680c302353f7e2868d8297fb052c0a28bfc9fbb18943284fdb828a051c5eb4c0b8292302a7ecc05501550c4e1108312836f06d40db86748d531aa41648675036e0c827ebc0f50ecd3f5604184750f293f4e2ae85529fa3036c12d80aa9f9f176411f4fcd81ca3f2e0bb80d49f9334dc1ef8d4a9f8f123c1e54259850a09640d4823c9f8b0d04693404f809e01e27e1c37d0b253f06263852c9f7f15c42c84fbd852e0cea7ddcf3907753ee607380d917bd3ede01d843d01253ed6293841c9f67059c07a81249da7012c7694fb189be144a7d6c3e109be3eb40384faf81de03d45e44fad8e02042a7d5c4590156181c25e4fa981fa37a23b3c05f0ecd39ce73982269f4f160c34a86748e7b09c414c873d044d3e9613881a3049208a270bce1705353e8e0bc80f702353e1e2438f869f43098c06d80aa9f3f0b0c18d4f9d814a056a7cdc4c509fe138a7ccc56f0cbd3e5e2b7858e9f2b0a941a64f93860e0b6a7c8c1d105b13e3e36486ac9f1b0e5c2784f8b899e13aa7c4c5fb0d593e1e1b083c69f0b01f404083b1838609521d3c3a7004a0ec27c1c297094a18fa7c0c0dd01553dfe02a845106b60ea27bec6710b313dee26784ec9ef30af41904f77899e13ba7bac1dd05b93dce15e82dc9ee304d40ac4f6f83b20b7a7b6c39f0b313dae28184e29ed315ec2f84f67885214ea7b2c1350a793d8e36586ac9113138c436c6550d31216e2bf857d007120de41b86c11112216c341869d10d93d86267853a906f20dc4364f5f8a061a62424c2350be520de41b86ad0cf619dc424888910b63d762868f538d061a62443c67b0d59221611a831a906f20dc7a9888690f306a411f48379eb620dc2ff8609110a3d6443c4f5b810601f47aa4f59810602047a84f57854a0d1a7aac4a308893d4e04180810c0617ec43c88851ea315c42f14f4f898e14c23b5c0610ed6388c6fa8e27002207a27a6c08308ee1e527a5c08501b203527a4c35907d20f127a3c05501510cd618783349e8b1ba43b24f43891a05cc29a855a9d1705dc0738e8a950b017c27c8a851b82044a7a0c14b01213cfe2c085f09e7b09d419c86fb0e6e0cc279dc04107aa0ef479cce8100e13cde02680a89e6b05e407b81389e6718342324efb81223bec0c34f3182da0b940874f2f8b2e0eac1d7840109d93cb6023844101293bd62fe8ef49e5704e409e80ff0a753a9e2c38ea68b6714942ad45af8b5e16cc33a4f2981ca066a793c0cf03350d961b283630ce93c960ba819a9c0f020413d8e069b2b020413d830f1b293c8e01081149e4312041e3472f8342398439781e69e3f0aec16c4f1d88de1e5278dc03b07be110478cc0711ca6024a78bc17d02353c562ff85f69d23019c7484f138ade1642788c27d1c4d3c3e06984b89e1b18143564f0b861e09ec38b873b1e0a00541154f098c0a3c1e36186ac9e0b0c3c0b481249e07158c2534f0186a20eea77fc115006a0f1277ec18701263bee37487249df312341e64ef7891a0f2a77ac57b0bed3bce38186ea9de301d473384a69ddf38f40c34eed86b212341e24e898dbe1c0c3878e8900e13bae01d806e9dd3120476c4ee78882024a772c3a9075a18242314ee389020f12770c563030d3b7676d8edc9dbf120425c4edd81b212fa76dc64d0c961ab276cc35907893b5e01b83aa9dab0ae418a4e038f2a380a769c4df02153b463c7861c9d9f1c143694ecd86b20f32765c143032d3b262cd83cc9d8f0c340924ec5835a078a761c6df00e13b062478359078d3afe1f18e749d7b0d441de4ebb866e064a75cc5ff0d593ade2cb83ac9d6b0244732ce650dd53ace36f80749d63037422b80aa9d13042c280811086bf0d7c1ae86749cf305ac3ca4e758c6e11c42544da58d823692738c2b305a53866022824f1c3139ae07384b89cd312842214e658dbe01ba17ac4c706ee1382177c2ef0cda0bd270cc07d1c31397e03e8e889be301846f84e0f80c2383a6dec06b1b7938a62398e289c1b05847064e1b88de386a72dc2751cb539560418e689c3f09fc73c4a8588ea387a53ac07d1ca91e865428a748f3f0584735479d82c2397a3cdc46d1ce11e6603e8e7480e30174038412580fe04920f3c06103cd025603e8094812f01f404b4229810208a2093c07f024d04ae03f812a877b018c1de409180fa024220fc083083d0eee03183ba8783018c1e043bf80c60efa094c07f025107ae03081ea83df01840f741ed80c207b2089c05f0225044602f8110821f017c087441d81061072049c07d01251e5e251844284570204115442181061082368c79d0da11e163ce87848e071e7438147958f3e3992366c79f0d991e4e3cf87948edf1e7c3b747558eaa1e6a3c8c7550f251e263aa87888f031d543c047618eaa1d823c7c7910f311cb63c8872c8f0f1e5c3c747598f2e1e1a394c7970e511b3e3d086ce8e571e843ac46d58f421caa00dc6d500351b4e369801a8da31b4400d46cf8d9e006a366c6cd00353abe187816904f60cc26f7c0611bdd382e07a805f1c15) (ReplayFast.packedGroup 6 0x5fc2b3485f8ba2217a659c3d907be34c2658cf45012532ae3058dc49953182c35643b7876e32742e88ca78f8612943e64c9d8baa1ed2637c3511e75313e035806900ca0f5c1f18b928f9301ac0328bc50b3e2eea388ce6305350ede6278c6f0e22033406480bb00d601a403380650336175410a820f0b86174425f8c99177e32546878d6919d6335c69487b504e61e8c3e483b71c1932663e187b50a0a1eea63fc72b070931be1848711989e3692089c1ef0e22044a325c6ad019a02ec3254c5d8176033476d84be98b30c240cd470182161c040374c4f89fa313a62bc60b03ba314e7be82d8989f15943e14c418d0e3e6261bc0cd01763a7261ac6e10ed20f641dd8c33801201c2616c2731be1308e337867303713056161831c982705e408a4c1186a20f4c1dd4c038342300614081e897ef129c5facec30ef92fce02680d700f12fc6012802b006200dc6c084ea97df1d6c3b94be79b720f1a463c48f078d224e06880c10335223e228888b86b610ba441c0f10292049a43bc6930d7121a613b8e268a6b14d46f448638a4e04aa42ec05f02de1bea42cc3690ce9215629b8d9890a709e40f7484b834e37c2423c48b0bd20da42184845918e228c082891e9087019c70e4841823e14b2314c629107f1a4435b48338d1e0c04353483186fa20be2b8858c901f1a4c64d480986f21632402c58f1007194c34d47f1885211923f7c56f0b191f762bd822f0be51f5e16082dc8f8b184c2ba85dc8f7b183405282688f63008474a47af9a762ea41ea8d448f572e4467b83d519f11af60dd858e865f0cbc03d4461810a022430581dd04d50cbe0428089054a0744132431783a20b7a03dc7b100f60cbc3d587af0572118418b8c2f10d21fbc04280870d7a20fc0428087011e047c5fa4317818e02e40458085062e223c2ff846517de118a18bc7ef044230bc4348085010e0c5c08f86bd82b21f72258c1c304a1118603d832f0fde1ebc15c87ab10a61ef43eb84b10d7a223c11086c50fda222c34886b90c22177c2b888830c12224c43b80c7017211842dd84be88c3022c042808908c21f141cc84a5105d1fb634485750cbd1af604580890bfe17dc2b685810cbe1a2444544b180f60cbc3de808b010a1814231860509621af20d9c69103651f9e33f86b88faf022c04384c3098e150443446bd8fde03140458089005e19142fa888f04421af44178853018e00c400f80890b82172c44583c711060eb41be8d1d1a36167c67747bd80f60cbc3d580c701721ef43eb85d309791f8e1278c128faf1eac03d832f0fde1ef443b87d70ba6224a3ebc83f10a6022c018801f0112128c3e2888f1dea220c1d7837f1a691f161108d168f7b20fc4298877018e02e4018801f0fe220ba197c32f0f791f062508638865f30c406380c3065e156c3d587d70f82151c3e247d7810e32fc70887c08b8f129431c432f8d921eac0458087185e1a3435384fd0a7e15042a286730b8e0cbc3f387e30fda1ee62518564865f1b2435385c7018e02e404580850062007c04485d509720ea43dc87d7108a20c440d808f093e3054611822106f20cba3dcc7b90f89171e04580850b8e101c200845e8b8f031c05c808b010a00c400f85c7075a117c400c4650c97192c25f45c7818e02e404580850c12171c7f147ed8ba21fb23dccf9b05b61ee23f8c4b90752127c1bb8d3480f701ec5f688088fb71a0c7af47a986fe163235ec5c103f101ee03d86bc8f4f105c6bb46bd98621e9a197c84b1dea211a03dc7f100f620046178805023e3944401407b8fe201ec6c18507108101ee617868500f6047c197407b985e1a1403d832f8d3a215203dcc2f1fc21eac3d487f100f6031c06280c301160214044802f010e39442ad86c50d7619a434885f703f217fc5f3808f106501ee03d82b90d0a050c1978c2f0d7a218c3ed8e5110b91af615c80c7018608842b88313062e177c08f8611101e156c35e432f8116021c42582210ae20c5c32f811f09861504421407b8d0a022c042807b0112021c34c8507065e217477a8858865f0ae41108313196631fc6098d15065e0cb40a38fd708d611d42b447f18a1a360c28686990d06200a3d5c3090faa1eac3d887f10f512fbe33d83970d5a1b2c25f47f1854a0214044826503760c0c34d86851c821fc25f6c6850d3520ee15982d48f571ec461887aa8f97187c3c786fa8f570c0c1238fe10116021400f8089005e021c3d583410f4e1f2c11087af17da2fbc5f987b9195219ec0fe81e31d4a2f9c77a808f10752fb6042811f061e2fc45eb824b18b91f2e1a087af010a022404387cb023e30445f88bd1049e2fb25f8c7b9185e1f025f6cc2d18b2313c17281fd18a51f2e5f88c6f196232d4172824f195607f465347ab8f561e9a3e3c1c31c811eae00f8303048e022c0428089005e021c600822118062fbc5fb87cb0f563bd40f187c703862fb2601cc01010a0c3c6014bf7849609340a58c9d041232625f7c085010e2f24125824d186e08246194be797ce2fbc1728bf6982302140448c110292315a5f9c085010e09341248bf29803022461a8c01028e05246204c01986a02140448bd1028a30023edcfdb0fb522262868888986302140438158985f022c0438fe6985b30b461847b98f4e1eac08287b8985b30bc1878c2c9fdf041416a4fed8ae2088420b85e29fd7))) (q (q (ReplayFast.packedGroup 6 0xf3c035806900ce192c0c0849b093202cc05a816102c6321463d8c9119020f7c1f187cd1c66322c64986db0dba1b8437286a51c1237dc36a87290f02063432184db0216005407981e705d61f42321c06700d601a463d802b003a329c1d483ad18ea10e42c481a109560a5c0e34499844e2d4401e83cf00d601a403384991a1632440778e330db61b743858df70f3e042c5af84db0a3a35a224cc22716a200f43e68ef284f3136c08541818c96089c5a880c9017601ac0348067004e00740a1814b028a06046858c91184e33140b080a70272091c18684991c62096c6738d1f1cc2068413c8e728933019c0358c9100d2342c5b18e7b1ab106065a8814b0286089c03580bb00d2019c02d801d07be12646428c7b17d2322c05480a708a2091c10a8c8f19022d8c041846b1c661b6c37187950dae060414c449982862d4411383df029601ac05d8069003a126467c8c0f1a0e02a4053821508a2116c6798d09010611ac3218b4f19b6341413a8e0c8c87085471a449982c22d440a1822707be2d540a5806b0932306410a8b631cf6308224cc64b044e2d4424c849b842a1f6224cc49916c602ec00e80a90192009c09d83df00d6114429b8d630ac211bc3d28b5689332d8c05d801d0152029c306816100d60f3c22e8e1d0d5a2d9c5ab849908e211ac24d8d670c8621ca5b3c0831cf6355a5b1c06b04e609fc6934b5782c200f402d8dfa96ab05140a1806b017601a4033805b003a2fec6578cbb18e23304054816108a2330c10a808308d632dc71982731bd91f66325806b1a7e1f0e3e687c28f7f0f3c62e464b844e2d4401e83cf019a02ec25c84bf0872192c76d83cf00d6019c33c8e1d16ae2d8c5aa815b01de052c603837d0fb1192e06680bb079e12fc25c806b08ae3b6c33d867716c60f8428d8b66844f0194035806716fe2d445cf87bf0c962e340b080ef02221c3c39383cf18b22ee43e681870286052c1138b6e8f9b15843e6422780ca01ac0338b7f02c203bc08887130dae36fc0348b930176016c00e80a7048e089c5cb8bb704b6129424d8b990f4a09cc05b422780ca01ac0338b7f02c203bc088870f0e4e1c34717806917260324013808104f2069c3b3822709320c340c38139028a2e2262cc0cd0176316425f4bb781760074053824700d201ac0328b9304b62e64139829a96e7052c0494b4f8176007412e80a68c9701ac032806716fe03bc5a783cf1a360d0c5b9864b17712dce68d806500d6019c5bf8bad02da01a45c98341173209cc1728f4516e638e470f807d171205445b74b7380ca01ac5a7849908d6126c5db887316e634727a2c0c90176065279dc0430292042a77ec7030e3534560a58efc98d3010c6034c5980ca01ac5a78eda96cb19bc27747bf80ca01ac3df8b9e96bf13d45aec5050a120edc43a47bf80ca01ac1e780c9017632645dd8521076e1efc5dc8b5d18b22e325aec5610f851efe035806519322eec29083b70a8a147406680bb09721f0c2a387bf099e14ec22584ee96a30f3c5a88e99019a02ec1e78b5f097e2d740328b4d1db52d7e5ae8b6500d601946348b9f173a0f445d14b5d9a2a2d441e78e9916ba0f3c0358b5f18b9345668a83df16ba2d441e7806b1d3234fa3cec2e50f393bce777806e9a63093c04a4d1596ba2d945a8806b1d3634c25aec3d907aa2d945a883cf1d320f3c0358d1516ba317275bc4f90f7531b61708e0e8db31b642554b6596ca31a674d8b5096f308846bd4b6596ca2dde1e78e1d18b92dd65ba8c6107b2318a5b2cc6316ca01941ec8b748aa71c543c8855296cb01ac6304b5196ee2d441e780cd017601ac25f8b7916ca2d9c76d4b65879e2de406680bb097e0f545b28eda96f30f3c64c4b51879e3264430c3cf00ca2d4462e485f879e033405d84bf10ae18d4288885f10c12dde0358b7716f231a41f18c6696f30f6c1ec8c6c96ef01ac0328b7916ed3a560358e951d6e0f6c1ec8d4a9d6f35041f18d3e9d4b2d9c1f08b6296cb38745b24b8584f23882448c36d07c921365c284ba901b203428785cd10212036406829710992046448829710213a76035806919b6303c01f824f1cca1e6274ac06b00ca2e7c5d283d71745398e31686b89c3b00ac00e867b0cf20eb2708c135182936e666683d91995343633c8eaa8caf195c16a4c4f80d601a46868c4f1a1533a667483e319cd35167a987ba9a770ba434c4b7b89ee1eea5bccb7b07ae2de2694c27f1cf534767b18d1b819202ec0cd4d159a7e343e1ea8d34994f00ac00e8eb6994339940494c078296343a5fdcbfb194205246034bfb829605145fd4b858b960eaa3e6cb8507c61f2c25283cf076e01ac2908b670f9a329c78345958b2a1ab2677c4290be12e161db8b850a2214144304b8580d61f2c0328bbb079e2e12616c60d014a119a3e5c4a5076e0f5c3e5869f11212f160d08c2c8f971b0c1e883d907ae0f3c03287cb176a2e161db852096e703340158cee96e30d5420e4b6d898e13823e5c02b003a0f3c3e585cb07591f2e1e78d15110d1f260348065172a016c5e287c905021f2a5b5cb6b16e62da40a38b7096d72dac5b6814917092dae0a5814516d5345e0e185929a2b00ac00e86050b2a0eaa687c0931de6042a677c6050bf610c2675ccb3173d335e15987ec997f010403883870e561b72653c7c3194e127c30287b6996b) (ReplayFast.packedGroup 6 0xb5a5bdc1d50b312dde0c184a50ad52dce28584ff14d12dbe082818318992d9e34686ba96c7142c28684ff15892d7e28584ff11f52d7608284e696af24945aac50712312d460b98198854f0a9c1364b4f8cba0b525a6c50b0a1a276a542c50d119529d60c1856a9123015c797488d82d2381a43ec1691b291f2e02587ca90d301f4434487b86f21fba439c46f1fa521c60b78a84866b09ec19a486b88e23a1a1dbc601076d218e0788f3a90c30114698485f82d6218a429c0dd1f5521360218f40907b11cc72a4839807629d230dc46b0c3509e60bd82788687036c1a1483580862dca3eec6010fb920460ba8114901b03dc60948078d8a21da402c2bd06351fae2fe8f688a6b05ec29a46298d8618a23ecc6c11bad1f361458d8a8bc31f642fd85e10bfa21f43e686010fd6070c03e808104aa1faa3fdc4330862133c1ad84ee8fe7008c012823f01a610c23f4c6590a611f662f087cd00fa02043ec888d0fd2180c1d8887a8fb31f342f087f30fb11fe6248828d01a91fce04180810b8220dc3efc5750bc51f663ec87f30872183c04180810bc615d43ef47f7891a3d223f9c60b0c0e3d6443e47e9911a181c3f447e5838620122f0c7cd0bc21f647ad87e4888f0dfc22347e580fa020443886010bfa1f941d8886a8fc304d432145e18fb217847ac87e11eb621aa3f0c60b1eb61f922f0c08301021784041807d0102094c31b84448fb31aac04180810fb217f4301860910721f8441e47d98fb21aac41a86050bfe21f443d808301021f862f087c50c2220dc34886b88fb33e143f086010c1a1f623f0c7e10bfe1fca3fac2c305e11fce7ac87e88fb33d6441c47cd8f9a1f623efc5bd106d1f36041807d088a1f7c3fd87cd0fe6128c3fa47cd8f9a1f7c3fd8637010602042ff85e10ff11f663f986090bfe1f623e6c7cd0ff61f7e2fd86030fb31fe47ac87f68f9b1f343fc87d9106e3d642de87f68fb31f343fc80830f891f3603e80810c02094c3ef47cb89be04323e4cdfd00e11f0e15e831c8f7f122c14685ed0c651ebe0d388528f4b0dfc7df40c98192302c65247a380763ad229ac0ff0a691cbe2048bf28d47068413f81e68c97035c79b4643899e14f230dc3530876107224dc5a9118d06be0d78dd2892f17fc2c284270be10ede11a82668687096c0c6c055014d019e028840500f1016e159865e8053167c600401d819a02ec0348067079e2d4400e802900b60d0c1db83db007a0f541ec8c7d191a32540c6821517d6320c25c8c370872325c2cf820f18ee34c47258c02876f019c0328b8307ae2e0442f84f316b90ed60a5849a86873a6c014434182a202a2174c0431a29016e1e7805b1d3200a213cc5370275089e0b087668193052c0a28bfe80b7007475b805b076e1f4202dc05b003a0f6c34f405b80b62dec00e405b803a016c1da87ba80b7019402d87a3171e0f3c0648065171e1f0c5df40c982c2033405d84bf186e18d43e4405b805200744308065177e2d44077846d1a3601a40328b9500b60d045cd8baf04e60b940b687a30e9900a6032802900ce2df400e8eb70052019400e822717463a5427e806900ce1f2c06483b710ea01940338b7d00d234ec5c8422780ca00a45a687be831b033405d80f388ae12e2014cb51007a01bc36d870b003a0f645a8806900ce00a46438cfd01de3cc4696402996ee00a2035c16f09f20442014c01d07aa01a467b83d91a6a1b8c36b86db0f2638241e780cd019602ec0358065005212fc61b86350c9e1ebc690847b0b3e09dc14d8e210c36091c7e78d1281930bbc403401d844e2d44033806b003a3214077806919f238cc36d870b1e6234aa00ec227042a00740358067190201a4679820f19be2d8c39782e51a4d007624b83cf031a38740798b51044e00f4035802b003a1e94077864b0c86313c1398e330dba1b8c6fb86d50dae083c67481a10e5e0ba413c845b01920eb42c481c70d5a0d0c35185cb101a1a6440840c9819202ec00e84db0216050c05382471d760a6213cc0bb0056007405483a9028609e23dbc44b1b261eb67bd83a88c971e9401e83cf00d61eb46278e330db61b7438586e90daa083c674864b184e0f8c614464b834200ac00e864b049e10e40e3858907551eb606680bb00560074426844b0872387401e806f0db61b7438586e9041e3a74139864b0f5a1ece76d8eac8c9734c432547ad80d6016c6158c2502de3f523d2c03d00d60f3c0338c9307c6324403786dd0dc61ba436b864317d21e9421c8095049e083c63a47a580ce01ac0348c7b04e6033405d802b003a12ec1d586350b2e0a6c1278c748c8738740668edc8937093c0484497844e2d44079821500d6063435284fd007a019c24d806f0db61c2c24b8643190203bc7988fc51a35125e035820f042a00f40348cf300ce01ac0348c7b0f46016c03786db1a0a09d40b68795092e11ac3db8e9d08a23422321c7d102fe09cc71986db0e1638241078d830c85192e035806718ea33940778f308c8701ac03387ad0e5e079c17f8c75002a1ecc798833c8937063427e889085d713f434f418d844e01ac175818d0d4a1f4427e8d448933083c16e42eb80d61efc1e7867b1b663a920c6c18d07c60f846af418d9ac20f7c6b440f396a201ac03380f318e603bc0348cc9044e38cc36d870b1e6233420c0c6c10d5903ce5a88227007a)) (q (ReplayFast.packedGroup 6 0x20747a9882a80d301a46188d0d0d8a10d401583a307263c4c0d78693061501a6015839900d200743da406987260e8c61884d91a1a1b1421a8399019a146c5cd8f13006606bc34886b10d5e0f2403487a70636130c09682370926056c0cd8c9718ca32246a48d2f1a9e35046a88cff01de28c42cf88708927026c7bf84570926035226cc69300d21fd20d7c03309b23a62034c069035e208e5cd831a819b208c06640cb810e0c7205dc0e71bc500ae2e78d0d0d8a3a7430484350a3600ac06580350afa356408b8599061607fc10880bb1046209e6448cff174a34bc13f82e51bfd02ee6ac8035022e10d428d80cd191233fc69782e511a900ae05d802a89873e8c71a811a8197182423384c3010a028433680cb0635130e3048467098602140508e991e25208e5b18b56903f394449848139232394448d4595822a0bba066cebb17062c62015c0cd005612fc22e40cb97d6032c11b8f12898719cc77984d8886b10d46e38679098510d66e38595074a0e6c1ca839f086a0af461882dd039e3c4c00e8813104e208c40f84171aee207221acdc7073e0e6c2ca8e9d06da10d44ee8d591c66329c64c49dd93da27744f889f31d0e2752719ce330a2214144f54e3393b6141c4e84dd58d1a326c3ec84910ab6030c6ea4dc78b9a38ca6c5c2bd03b20b72653c9bd0d3132664fc89ef1b16277a646c5750c26177a640cb2713e926f6342868313792bde29084f0952b14144614a05918a1e8628388c2886b329c21a8595899e1f8409a85571d36150221acca70cf2130c5028435194e0e7c74e839b0a4235642ca87a08f4f0c7418f808917351e8629084b7059e1e843d3830b152a29e42518d4a948f021c044831e8b2b1b14276866b19361ae46e384911b5510d66538679086a130e3608594886b329c1d2839b072a0e7c50283371e5e148421a8c99191a2e6c50e893b09da130c6108af6943b141c28888fa886b356416783370616148479784351a9228746408b9b1e2600cc08b8c891ab213b42618a471a5e28c6172831b035e33fa50ec6990d0a1a0c51b8a1d082e28c2502cca7073e0e6c1b68e9d140a356474a8ebb164d3cbe05c80c303363faa789cb9b00723bce098831c9ab330540988d589d7723fc28489289ab330546ac812d02293ade2a285669b8f056c0aa8fd9025a371a354c6a90d353a5674a8b3497370b241658038964f1aa434c4a05964e2d02501c31f063a02243368b9a8f4f1e9c28388ea940305540ac80d903351e9e6c18a0313fa28043d38a0495ef361c7288af6948f28fc51d8a25148e151c6c64e339c6613c2233c46708c93ad623280dd097d329e7bb8ca709dd37560bd8e34994f3ad4277866b0ce6329c35f4b9b8d8a375418f828d0d711aa634186851465109609a8d0d084a1ac43548b9b1ba9356616186931ab20bda75ac6730cd60c6c18e817b0ab6034c2488beb1d4b1aac35c4df9821637e40c34ca786360a34339866b0d760c6c3558bea964f2b5c6538b269d3b19e43018f069d370e7c1ad84309d3319e4164857f0ce93a565a18afd15b63a1e20b8e689ce7128c31c4e5589fa13c2653c683194d392e08e821d0fd138d60678dd49c67173c2904d1f852e347a718c255011a0562710c11d18293876308863a9aaf0a5c6ab4e0d8946023c222463d852e18f2703c2970c75375e0e18f9694eb128c53a4dd386b610d26d9ce71148d14c608e85309a271b046894d958d061a6a02dc4cd0d16016a151c2a30435362e3d389ea9acf070c2c84d63947e33cc4d54d59835e0c6a6abc183067d3516338831a8b2334c42c84d3b89fa13b2698c36d09dd324e3038c929a5b015c2774beb97d608fa68ac2911a2925ee6c181c312f52a8e1bf837d15452fae2bf8bea9a57015c1d64d2785521ef2690c0d9014d347e19f825702960b5a5cbc135172d34765208cf3135d346e0e18b7c8caf041432b4d1582fe0cfa689c68d0d6d342e0e182d29a13070c7894d0780a602ba682c1c3188933ce0e18e7090b30d9c42c45c98b920ea2674c05301512596283896499cb0a441334cdf8ae21ea25c0cb810b31336e046826c969f1a4c35d44e5969e1392668c4c519930dfc2704cc586c2121c2184cc383aa099a5bdc35b16f5330615984cd0cbd32de0b9831e92d7140c4b54caf8c2237ca4dfcd83137d09a600e88228147028c1344ca78a121a62652c5b70bad325e0608436992b060c49e4c29830630a2233c43708fe119a649c67b1e0d32366498c8d1209324e5758b410a0a2cca648c67b1b89323e1d084ee991b14442848b269917141c6c14c838a22360a640c01d1055310615a8c4098fb04747234c7b8d221afa63bc399185912ce25980d4805700ac066843698eb1b1435b4c738d261afa638c6791b8931760828e488fd31fa42f14c598d2216da627c50d0a1e2b5a61bc17901ee04ea615c0e7097d30a62a385669387360c4e14c258a1a1a7a32bc6570d35016e2b7805a9843047418e414f8306053a609c6c116cd303e36186509817060c2b34c079f922e92600c4c51ed52ffe33b8f8e8d3b1a0c34e4beb835216625f4c6110d7d2ede152826c9737032c01c4889820a22225ccc3990b312e5e29e867306392e5602b84669727041441d4b8f820a138a5c6c3a303be16625c4c17301a92e0e47f850112512e062b685e296ff05fc2b54b7d820a) (ReplayFast.packedGroup 6 0x16460e1858a85eb151417a458b85a6196c2c843219ab20c822bbc36d09e10c862bb841b0bba15e42c5811d0641162e292862b0bbe070c4d484cd0b1518ae32c85710f862cca2efc5251ce226fa190c41b0bba15dc2bc8321043a177c2b88c45038625f431e89a88bbf24644da45798836232a2bbcd590836177418e81351389152e0eb81cb0656360427784ed08330e3c290432b8396075c01c42b38a8a104429541c1859600ac15981c1162a1f6c59242b3838200ac16582b30a1a106419587db16590cae286832b0d2630547cf811d043a1f6c34c86530caa177c591432b8a1a0caa20cc135182a0cae6c18f5314690ace1598b1117da28a460a811d10d90ace09a8c151616322c51441c18596106c0158b3d16360704501811d026a2cdc7288b30838300ac20d862b13ee2d2459e854b166e070460a87f3166107064d98b490a962cdc2638a93110221fc52282b31ce21fb416a81c1037a2d1c08181b316960a5c7de833f06520cac0bf8155023a10647a7454b9526220443f8135182a2cc452284ff098a3e6c46a8107020615dc2bc81550da205fc19e856706520cac2a58e268c5700ac20d8b3d0c562cdc59882bd13c3308472849df9c9a129a2efc52d1026177a4e2cd6313dd27063b786e69377311431d82491049204e2a28be88f87162c2b88e511671162e46a89ba85971f0c2c5841b0ffa204c1658d590fb6268c6798a3285971f0c2c5841b0ffa0b2c40949b99b062702409c41b16822cac4fa88131ab22902409c4c50ae223523fecb191b2a2c222c5c813184a204c3e1841b0ffa26e42c584ff166626a40e18fbf09be0b5a2c5c41b137235646b189c516da15c42c58db2938b358c26389c51ce223540e189a8938b28ec4df8547103b047440e49b993d627bc54285470ace266e7e0817f103f04740aa47fd88361f0c409881f026a30543fe84ff147633cc4d4481f826a30544e289eb13f21a2c26285710cbe0ac4358481388361f0c409869f0a0e27845868d051335204e58789a113ca070c409811d026a26e2409cc151ce228ba3e1c7c31026207c6ac8b2713bb140c494481f8f86106c4a14813923a1f0e409862b08361f0c612811d103e24ea4dfca3b1377394451f48138c561f0c08e88129373394458949b78906156a4bbc2fd05b5106e4ba8dd5083625d409686c116ce1ffc2ad4975826a280c09a841a923713fc2b34919838638c246ac2b31ced21c62858de490db3944585486789fe3342432c4a30ad5106e7978e351401106620c841b1c0921460e1884f85a6196c2c7482d857a3e4a415c297105338743ec48258ae2177a3fec1350ff920862a2881d996a05523ffc6c10fb212445b347fd863a05540bf86731d6e3d923fac4890ab512ce25784b28fe7047472847e9826a3f9a358c13506391abe30786ac8c7b0acc2668e768887110c47c462b826a1f0a2eec49905b500ae6c5802a8b7318442a28d128aab12442ad454981a212f2288c63d0c221f62273c547125d132e2088dea899337dc3b244438a0a246221ac545182510963da838180aa05621bdc4171b0e14bc32c85450bba184468943738c26381a149c293016d00ae2e6802a835f1224218402b835e00ac09a87b5063a19cc2a087f3063d0dbe2508d7c85eb184435b42cb8fb6279a0d7c5cf005606bc21a82370596277c4ed89e505ea27ba165c1af005610d43158237059626fc1b782f51b0626da1b7cd8313710b2e0d784350c5608dc6c189ba835f18ac015830d028610d41b781af05960dcc5688a3f1672219443389ab15f2142c1bb849f09c2139c6e7856b0aca110c26484cb020e059420a855507021e321b9c43502860dec06684c7061a138c5b68103020e0ddc1b98a19105a20a44cb8aeb1b1a361c2a481250e360e0636881bd1ce10dee263899916062a9c512850b05661fb458085b90d222c146b885650a8a326c6be8a7885971434165837b1b061434506837710da13821bdc2cb098e14341868b6d1b060e041bb83730ffe1ff450a897309c6361c6c681030a92049438d8d7f037a1b42165c50d1b0625d45038de114421a442dc8a23094a35f42b2837b13f906be0d78afd15b60b2c59a8b41084a0ddc6c68e95088b151431441af8d5e143c62781af153a2b1c4c68821104a105c1598685098e3d3c16a82d31b1a197c0788107037a05ac2bb86b086f7151464d436f886a1fd42888a2f16262adc58f884f1342214457882b3093e105c221844506f60dbc16a82d3037a09343f480f11d9e218a288c81d105614445f68a089057360c5048977093e37842b28a2b0a8a1a442dc8c9b145a35f44ff481d9436320c54b47f596322fb451346b1824a1c7436946af9b06287c50782f5147918ae015862b086a1ac460a8f9f023a1fd435785451f822be4568849f0a161592357cb4f18e61aac14686ae8feb2bf41658b351b0e2d023dac15502b2036405546b196262c7c5788417182a392c7cf46af97d608fc0118037075118ae21a84d9819a1a7a261c62b0ab5124e1c9859888cf182401280a10746119a212ca41167e0b2c66b8b4085972cd42638b18846f08dc4ed89f50a16279211bc237169a14444e7423793aa143c4f141af944e143c507402b805604d45cb831d063e19cc16580890a821094050815880d3021404580b9018e3f8a015c02b073210d403480cd003a)))) (q (q (ReplayFast.packedGroup 6 0x35fe08289629527232c0e189489463012c5494a19860a1ffe3ff8c130fb21b1450c8a309acf18b42f94ce5864635ec19d821d19c9358e2e189431ac61a6a17bc2c3182a203417b4d638d0624a251bc291146d35663628f569a9f008c76b4d3b8c5a201a697c0df032934761cf84ea942b124450a4d118ac20622686c05d04e202da685c33904ea386266ec0ef02c237e25f7c353083e2fbc1c349f9809a27e24f6c58113d915ce127801900121cc437486d510c2071c2b983750b19335e17d8f1e8c47188c79f4c9f89ee288a624c1630df9311e31984910d753016146824497f32fe40a4814518092fe65fc814b193d30ee61d8bda987f2f8461f8147189930e661c8147188d30ee624814718753306394874a996b00c41d54ca781ea049a64ec1b70479326624485371115325e29285509917256c7a98962991312244454c838a4a04ea640c2751c010f9e1f38ee898e70d5423983bc989f00ec0384c358d0a1a0c5054c2182722e5e0108b9697d705ec09c4be982fa046239ec1a304921cf25cbc03507550d7e01b8035059a0d7a5c6c1611c9e043a5c5c7610de12dee2ea8bf296cf037c7924b6381be066a08bc119022e02f45abc02100f12d3624383610799004e00980191be12d2e4758183113d2d261eb8f02968f0d6c0d742698bfa09a2310c47d0c412d063038266967f10a42a04805900a1bcc1a347118e2201c259ec0571c7e078a59cc46b09512cde02b81e286d319bc29e854106d206ba59ac489085d25de2ff8bfe92d70aec4bb496792d6259a599c2f91e3d28de2b88a370b1d2cc602b89c2965b149c656422d847208b40154b2b82e6021c0738e12964f01747364b23807a03c40a2812713ee01c2589c16f09ea26fa588c47918212c3e23684f718212c36239835507752c2e1f38eec961303c40af81269603157c57ec165030d2be601e8fac95270d441e98a8589be0e123ddc0dd08fe113c0548025085d09a62bd85f2803b1eec134801d19391f462f386ac84d309a434e87d0864b0c9419d4a7b882217c2522c4010a4129062f68430947f047c72844fb898a13ea51ec18510af38f4038426984d2215a43accf909f23402134c26910ea1a0c134869b10e928ee20084ee84d3175413448778d8621da51bc825037608741334a35909208d46a248498c0221221dac04307690cd60b4833494631b141a449ed8bf627b2516c0a51e6528ae3068b8c945318247b647f18bfe1fc23a6c05f0e99289e0b18f3c944705844df4a2187be287e02080708f3f1cd4370806f000e07a2002cc3507b236fc3cf8017000a3eea50ec6110c71286e0738e4294330d1c50ac2891f99281602a81528f9b17cc3e685b693fb0214045846493f3035c05549f78e321b724bcc3a512f127d605f8f2693e705cc6f442c7858e37a24d6c1e113591af611082508a1f1af4281850f14d127c6124833a93df0e5426884ee93db188c2f947e39a221f8c66e49c38116270a3f6c1330fd927ae142823c93cb011c77349e18352090a4e2c2bd05b5270e1ad8038937f03bc08849b98bb608a21b3c367085d26d624683c6936736e45c549af835e1502097c12f0a7926b64bd82da935700f403849a5943a3aea4bec0fb0ce9189e2fb8627047925ee15f82c1007125e61ca887e91ab0b1446a497580aa3ac248cc997135e142c4d048d5858e00e2440c483097121b64368a0090ff1f5c16e82bf007121f6052846288872d7c221486f858e0bc2436c17702a920760d3887c8fe7127c3f947ed89ae14f23e1c2350f8604d418f47c38fda1f0a3f9c3770a1635923f6c601046a02940ea826a8fc31cec39147c3846a15ec30085f70be6122c5bd842e8f43143c28189888d7b299c2848a7a8c57087431546a9826a150232dc24f0f4518f631b86d88c5710442f145dd88762fda2bcc359079115de19582d885970dfc165454b9c9a12aa283cb3319a22c0a20dc12d06390b2e1be8aa683830dfc1be8a9a80570b2c0e0802b12790b4e283892a8383070401582cb0d3a24aa0e0c02b0596106c59882d30ce6070401582cb083625d427684fd166e0c862a3881d1ca10b4e165841b005625d459b89e116610b2e16582b1057a0b4c19089f11a1626b2190c2d3059619cc0e0832109fa13ac1b6854b0aee22d22a5c2cb05a60af44624321864207042b882d3059619cc6b388b486430b2c15e82d306420b0c4dc42d3859619cc0e08d3b0596152c2bc85dd05860ac44bd82d28bbb15e42a5841b136a070416586730b2115e62a582cb057a106c4fc82c3138515de0e18fbe8a970704190857105960b0c339854b1ace18ac28388b08a970b2c16182bd064226f450286990643106c190857105960b0c2bb897d13521a2c2a58cc11355152e0e086730fc204d42a085570a9515de19081c10ae20b2c3398d668a9713bc0ac84510ff50c8616582bd0af10b2e16583211ab21aa2165c41b06420b2c6ac8d1c85970b2c2bb85dd14090b2e1908ef30196106c31e89f110de152c165463d864218f420d8d59190118f62b886bd05b9177e1c884ee8a97152c16e45778642106c4fa83210836070416e88751de6032c2a543218aee0c8431e85070bbe26946798d59146d15de190863d0a0e177c0e088b109fa070c2bb8fbe8c7b1a7c190462b9ea6360c4bc45df8642177c2ee87a08bbf356419085dd194d) (q (ReplayFast.packedGroup 6 0x11e439acf1f17b512d65a98f1f17b611b45ef84b508e62f7225acee9096a18940d7429f8e8203dc5e4816905da2f3c030807f01f603e44398b53016e0a7c236846b17b62f742d78b4c853f00d407c80fb0e821b8407b8bc902d201fc43982ed179e018405b802d004e02c423480d51d1e2f8c3a5873500662d4c5ef8fb91d1a2f2c5e98339053e18d44638bdb08e62f74774859b170a2f442f685b49dd318cc2f4c5e91daf1ad433a48c796a6231a747cb5308de11e45ed88c78b5e3ba44634c6d8bb216d45e8474197ca3a3c07b8bc900fe21cc0b482ed179e018476b86fd0eee1bec3c7803518da2f8c3a0859f17b62d341e48eb117ba0fac5ef85270c362f623a0c8730c4217643a04c6d9dae00d477c8bdb17d20bb45e7859f01ee2f2403f887302d231b276bc47b08ee3bca747c6911d1d1d0607b8bc902d20bb45e7806101f221cc01987409d1f166c5f280f7179205a41768bcf00c203ec07c887300662d4c33a85810e8316d45e881a7061e1d0411585db17ba212c01a8027005a02c4234847108f610c45ef8bdb09663b8a3a0c07f10e603b43a08e2f0e3a1bd4095847b08ee14945ed8dcb17b916d618e824485db0bb472145b18b6216d433a4e5b88420c3476b4e43816204626cec3d91e6d2e3635b86690be126e605881148f9305946ce474588e20a0c713447d8512390a109c27d137102c679b80b108fa2f7c3a28bdb01a20f8c1ef8f20816311f45ef80b108de2f8c1098f4116d1084e23e8bdf016211ac5ee874517b6084c5f0879f87ee36da109ce4b179e11f45ef80b108de2f8c5eb817d178e0b940bb8bcb02f63ebc2b18213171902c65eb847d17be1e7c3e48b690162396c5e58e4b179e01840ae827f016e1ca47478bc702fa2f8c2b0821303153b36012807884270ce41094e8f9c962f3c058815d04fe3a3a058c74517b6392c5e780d1010601fc0588bdd17920d840bc817b178e2f5c5f1801109ea0f141fb8be08f93392c5e78ecd00fe000c0078bc902f22f1c5eb87c91e613b3672d8bcb08fa2f7c3cf8e4b179e05747a0807317c609fc139856100ea1b84394833b0315396e3cf8e4b179e057471e817316d22f245eb807f04fe01ca3cfc59b0e8a2f6c3cf8b6907f21d145ed80d107951e7e3cf88739c962f3c13f8bd68f3f166c3a28bdb01a21e7c7668bd88f3f010479e474588fa2f7c3cf8bc702ea2f2c2368179179201fc0ae8e4b179e01845eb827f0f2a1de40be8be30ac21d145b483d9094e10e405b878701a21544292852717ba2c9c445804117b11d167258bcf00c211f45ef879f178e11b40bc8bc900fe05745eb827f1c4e1ccc439874505c2045a694c3d11e0121ce23e8bdf08da1e7c5e38179179201fc0ae8e4b179e01845eb827f016e1e1c0be8be3081a2f8427988728f3f11f45ef846d1c962f3c0ae879f09f22f8c0bd8bd717923ebc13f82e500fe1d323a2ce4b179e02f402787448f3f11f45ef879f179611b40028f368f3f11f45ef846d1c962f3c0b9817717922f8c5eb84f91c3d1d163518bcc88fb3cdc5eb81ef1a522f1c0ba8bcb02f22f2403f817d17c6057406880bd06721e7c0c5847d0abe12fc2038be088fb392c5e7827f00c2057431a86451cb62f9423e87448f3f34a45e38179179201fc0be8be31c962f3c13f806102ba1c8c39487950f3e11e42cd8f3b17b534a67258bcf02ba34a279ece4b179e01840ae8dfb00fe2f240bc8f3c836f06dc1224f419c962f3c0ae817d178e34a45eb4f3d9cf62f5a79dc475169a2f7279bce3d16d13cce1b184ee9e4f0fbc6db4f25880e12fa101c20316d13c865f08f4917b13c7e24783cc9d2303947484f0388d60d4c20f420384062f520f7cbd3042a2f52089c30f025500460b6805f05ca00447138e390e6600540f74011801e0044089497d81f225f2779cbdd169a2f6a6cec46f1b393ba61e78bdf01c63b9e03a8b6883fb2f540fe8bcc9daf1764122420d841a2f32032c06501c20352767c16304ea1e5275dc08104f6389a75bc5a916993ac61f88ee29d3b0d846c84e9b81ee045274cc0211b85084e5e9821317a93a561ec83d707a22da45f0878b17b10bb61768bd49be3018437e8df10eee0064210484b8102212a743c5371b953a065b4820d841a2f5273dce7b178d39de5e4816917ad393e5e78e4b840a2f5271fc02917b538f610c8bd4977f0fac24d4bb5977e2ed41ec8d64977f0f441ea8bbe84cf181c15482669c6b11b42b183d7095911f623e8794967310ec59c4bf587c62fd42564e339c9a12a2718c017077530fe0118037075927f630489fc8193032461f49fd873e27f261dc545101d1d4e04280890ea520961108824865f38641974399818e030c617855a80d31824034839913f92fee5fd8c3a9c3b051c0c34e198112021c7bc4beb9f0e3c8423142cd806e00d41664b65873e2d9451447a78a822fac29d42318f4e08c441147a7807204dc3d3457f8112022c77a42d5846a0edc13580db01510ade2bf81cd1451099e0e8826682030adc08082d49c2717146db4e019286128c48b49e993d212944e84dab8a6e36aa0f5c1a103d537fe3b187829ac7358c49f4df9900616326f5ce811619379613981e89bc72ab4082895e9bab1d8c3ab4dcf88ae3d1a658cb0d087a32c26e3c6e9012536e60b689be9b6710f45fb4d8b8cee19ec33e8ab713b6) (ReplayFast.packedGroup 6 0x2f3c0398bc700be21cc7138733026e2f941468def17a104de0328bdb10e6167c0f6412b80262f8c095828b17a20a3c5f2808110e601cc5e3805f17ae05b437e8777026e034c058855a826f001c5e4806517b6149429b883d17b904ae101806517b601cc5e3812b10e603b401981a7026e07a60b68bd683cf12246d541a780262f8c0038bc90162020c5ee84890a6e156a09bc05f0e9a1bf472e82e10eda00240fc859b0f3504ae0098be3000e2f2407f806517b601cc5e3805f10e600d4013802d01622f7c7458483179603540b080e316d2156c292853717ba020c1aa86f51cba1dc4020803f083a2f645e684391121004e0098e4e8227001c5e48035006602040418bd102562f72009c073178e05bc0328bdb09f2001c5e48873006a00cc009859f17ca044c040808317a22f74146812b891617b41228137086d044e0398bc710e605bc0328bdb09f203b43b340138ed6004c1e040078226001c5f28e4b179e01cc5e3816700fe01945ed887301da009c01680b1051204ac06a80e917be11b40f3874c8257001c5f28073178e059c03f806517b6017c43984690916124424286fd17ba2f8c5ef876d06aa13e46ce83ba822701cc5e38e4b179e079c5e98bd70226001c5f28e4b179e01cc5e3816700fe01945ed805f10e600cc058812b0dea387c0d381e90e321dc427c8bd1061a2f8c14f82450bb217b45ee83550b661082095c06517b601cc5e38027005a02c4234846d01aa2f7c0718fb916d21e745e54113800e2f947258bcf00e62f1c0b3806517b621cc076803501a60a345eb8bd105ca0c3c08981a7025611cc2928bdd0c6210da003c06517b611ec7258bcf00e62f1c0b3807f00be21cc37d8df503ea2f4c106802916d2001c6fd41f580e62f1c7258bcf17aa01945ed847b02ce21cc03f805f0df637d42cf820918062f320f4c073178e01fc0b380ed10e6017c37d87370dea1c645138331024a2f2c19b8eca834f01cc5e3807f02ce03b4439805f0df61cdc37a87191e0a0c3c7578143144e0cdc0cb8bca80cb069c03285ad179d01960398bc700ca079e1728bd6834f00d41e68073178e21cc0768469091a121c5f18bdd02de020c3b3848117be01cc5e3805f08d212345f1816f10e6121c5ee80830f2a1b6c01a84f507922f841f483f717b228845b4406580e62f1c43980ed006a0194234848d090e2f8c5ee816f010638e427a8be1034e0fd41e441a780ca12345f18073178e11a40b78873090e2f74041805f0df637d42cd85ad03da2f3a032c035078a0f3c0328dbf0dc238f4773419380e2001c0f3406580e62f1c0c980b502ce2f2407e80ff034e2f3c03283f117bd01960328bd310e600d45a983cd0b3616bc0f68be50e7218dc3aa861e832701cc5e380ed021d01960398bc700be21cc01a8065050e0a145e78bd717a205b404081931c4d01960398bc710e603b401a8027005a02c45a980d500ca03945b48bcb02c2043c3a68dbf00fe000c3708bc900e203f407f83cf1b79069e0398bc7006a2d4c0b7816102ce2f8c5e58bc91e8603f42d883cc83271ccc76487ae82271c6c39981a705ca079a039c03500e62f940f48735022601cc5f2828f179e064c1468bd11bde0b847214193822601cc5f2828f179e018407b8bc917ae0a345e8830f034e0b8c069807f10e603b401a87310e6638bc38c8e27045604ac23985d9032507a6089807317ca0a3c5e7828d17a2069c5eb80d301ee2f2407d80f910e62d4c2cd85af17b60b9c38f81e880e7044c0398bd3050a0a1c5e88bcf03ea1cc40fe859b170907f60fa8731022601cc5e98287179e0a145e881a71c7e044c0698035079907d607b8bc9022601cc5e98bd7050a2f441878287179e069c17180d310e603b401a8e2f0e3208ac09585d90bb6064e292843717b901ce0c98bdb00e62f3c08980d3006a07d41e6419380e62f3c71e8b6900ba03dc5e4811317ae0a2c5e8830f017e03b4058847b111a050c0fe83370672064c5e541fd8e7a07f2106c59f178a0832039c03500e611c423d8bdf1d622f6a039cf3705c603dc5e4807f10e6044c0698035016201cc5ed859f1c1e0b8408c4073879a0f142cd83cf00e50b8e07b8e768227044c5eb429f88d203b4019848f0922122c5ed8be317ba149c42f83551cb5044e1768bcf00c203dc5e4807f01f221cc076803302d21d0414f871d022611a4247849109161bf45ed8be317ba1ddc293885f06aa0c3c636842082270a7c38e874101ee2f240b482ed179e01fc07d80f910e600cc5a981130b3616bc5ed82e717a216d417185d90bda2f8c5ee84790a4e37c2173c16910e603b401a81a7061e212c5c2812b08e61cc42928bdd1c5e10dc2ec822a85c716d42f58ed6822700b401380b101aa0a7c38e874101ee2f240b482ed179e03ec07c80ed006a00cc25a88c705c62f7440e85b51b6a2f44292811285c700d43a088c701ee2f240b482ed179e03e407d802d004e02c406a84b5053e1d4438e80ed00662d4c3a585b517a21ad418783350cea04ac17382e30ada14a23a5c06116a6176435a86750bd61d2a463c74101ee2f2403f887302d20bb45e78061006a03e407d802d004e02c406a84b50dfa1ddc14f871d01da00cc5f188c717ba149c42f830f17a216d42ec842106aa1cd2463cbc9103a14f421b481d80c217642f6874b903a2f4225ac4b517c6))) (q (q (ReplayFast.packedGroup 6 0x27c46bd42f9814a0be264ec4ef0ce60b6a303c6071fc931b62c0862d18b1312e11a831e9817133c6c24c098cea0c6464e4c03948e0d225f4c5570c852f9633984ec97c707fc652428d8be217dc1468c9c97c32fa46094bdf887a1e625c4cb890292051c6254b89800e05146044919810e2e223d0c7a11231023e047800697bb0d641f680c10789143e26688408a03143c5438501150514ce299848906cd0efe23d83be8b5f1a6432a852d0b5d2f6e235843d094e393404a4bd99b0213ba224c37f08912f5e031847b1c49135e26b84d500712f56238863709592f4e2818de097a30a1c245884893ef1ccc4fb806e979f18042c382330be529062458a408ff302243fc4bcd80fe39e25e5c0bd01a212fa5e4c051075d2f1e2c2842d0bf12f161fc8db6942b1ae450a86ba80df00f40374bbf810209c47134bbb81d212fa5dcc9a5121100266a88ce31a9635040048cfe86971b141a54bb585f637725d9c67309a2134c19582dc9763118c0c6845c9717122c4454b8586ca16da5c1c17b02792dc62a28c0a96d318b479f4b55803e32d25a9c48b085d074e2d7869a8203047c08041c98392074c01c4299853233040c54b41898e2e3a599c92511520414465427f86463b5213dc27f04f633b2591c94111e6060c4534b119af207e41478268827f03f409f4a0b9b06282a584c67b1e19289e0af8e1c90e73ae443949e982be2c8a39ec0410e79279e0408d0c93bb11cc5b849b988763c0a493c46d1a511d263068fe48b6b1b0c2da420d81d2083217fc2ff1ab10aae1558b408e7313cc5884733828a2c22311c5fb0c4505060bc81408c4f03746e7443781de3a221a0c5fb0c4d0a065af8b8283db0d6479941e581b23d1a022c0d9068100a629b8436801306840148e090db61ce43b6859f08f604dc69b8045183e07941e783bd0012069c2028ba4808b06840148e090db601140d38ba500c2085c69241e5834200a439c876d0b3e04dc69b87330e920a040dd81e51372352422889271a4a086c31b81ed13f126e60d080290e721db42cf8e6f17e62e924d4c05506b611441d549278b3e300c70486db135200240d389269353167c60187390eda1e6c493c2171749231e29b8db491230a342f68878911b385c048433186622ed41ed83d707a62eca198c331111a0f841ee8bb8911b357c1f18bb086630cc46b0487d99d634fa265c565099614aa439cd8900550bd6252863905ea159242fc2ff0691216e15681910699028e306831901462e6a42bc679195115ce306888686630cc46b441c58c160a946614101820a0532030c1a100c2093c022807d0e6215cc37486d50d9e3a5c08081c48887110c5c1891c909708ec0dc483d9cae304a187cced061e33d241bc56f0f5110d621a856686930d2464d41138bfa044a40ec6c5068d1fd61b687ee8fc711b425447af935217544c4479d808e0e145c580928f1f101c25b400588da0012323c161030d190632386410d590d263628349068e285435c4783811a092c3f1436586ca0f123b5c0bf1b411d5628987830f0a1d8c39383bb016a061a3a8c4790abe13cc1dd8dff0a251d3634886ba8e9711fc217474187e23b7a39ec3e110ae2c0239ac0f115f11cb623a8fb48e3f014c0ac46f79e722c32371c3071f211a8e42d81dd05cd187e4f489e68bdf17dc135848b111d17ae2ff8cee8bd300dc11e8243051a125a2edc601046a09aa2dac6250d7116c60e88cd685f3183413641fb85762ccc17c81fb068d16be3418926896b11fc2278432891f022c2448fca88fb0cd44a1892509fe24c221bc17b0fe90b1e16182c6866b0cd44ee891c866b14345aa4331976a0f7c5dd42ed8c0e183425d42e78c161662172c6cb1fc90b8e3088268853f1c0c085429b8a063342145c52109d90a1e30082350bed09ce2148f1483b7076c16e4245807236042ef42278c1a21f2106c2890c920aba104c0551385080e2ff8f3e83fb043c6fe8e6083df0f3c6db412b87e236da003c1ef1c962f3c1398e3d16d2001c0958bd683eb16a47e341ed848e0a6a0f4c78f0c3d069e1ec80708327068401f8071038e1cb4371413788da0f4475e412b978e05b473d41138af61662009c163002502c60738645090a3c92039c359177d001e00389b880cb1804136402782ca3f52009c33903150046074847c800f2d4c01a806517b6001c5e480fd01fe0044234847b08f211cc5f28be317ba14dc2f48436802301cc5e3887301da009c01680b100262f8c09b801103262f94089849101aa04ac7dc81a6825700440c98be5022604dc0398bc710e603b409581a7844e2f2a095c06517b63a540c98be51c7a2da40398bc710e6017c09b8011022607a437b4011826e04ac5e7806517b601cc5e38873034e00445f241a7826e04ac5e78073178e21cc076828d17ae2f440b682e51d05064e09b812b179e01945ed8073178e21cc008c59f00222f5a09bc073178e07a45eb806517b601cc5e3812b179e017c43982e5026e069c5f281131c4e1b7c39981ed07721a8c0c98e81179907b6439812b1c1e2f3a0d3c12b179e01945ed88730b3e383c0328bdb02562f3c2cf861100262f8c0038bc9006a0204041883717a22f742448537086e17bc62c413782562f3c0098be3000e2f240328bdb006a034c09b808101062f445ee828d0a6e10dc5f285ef0b3e316441b41378256) (ReplayFast.packedGroup 6 0x1f643088e070c76263419c891a89833ef445642538d8219dc6c48a6f15a6263c14b8511092a2af436086771b12263c27f8dcd086a0db40bf84c102b62b7c046822104a50a0614085e502450ace6688ac305662aea2f2c51d1b9d0a064808281156a2a9456c886715850a0634e854505022a5c55684430f710a06480828114ca29b45b98cd114d10a0646e812312021a742a282810f422a6454e85670bca0ce441447a199a21ee455d469d9826048a2f2cfbd19a2261466884c50b8617945508c4113991a6600e80a51f3a30b45168b2b02b1198634986988c5326343a489d4888b0a6c22284d9154e2b6c4338ac48b5f2b4c571869d157911161118aae870718345ff42b38f7216e4739411f823e174415941c18f8e273a090cc3b1081047e09082b30c0a1b0c0e08aaf156e047c4c387e51fca273a08fc1210566070452784c712b20334555811f156e37842d78445156108de314823713222b943088824846f1b0c31486b70d26284a0e0c121056618143618fe5184a0e0c33082370f421f1c0e046618cc218143618fe50d3e1d364ed87c7132d198634f8ae28707309415981210d16131c1c18ad113a62b1c444895c870703341c144c78d86362433082a905f21ef40d484c70a63301435c44c78d86362433085b48707131c5b6836d070602945168159082214c2345c6050d863f9230ac5810f990e0e1c18b4119150e0e26389db12a621042a28de10c52275a1bac01d1036286215cc5ff1acd0ace090812305660ae41ba890112ee22b46b48c4512090dd609182b3060a343215cc1210a06048a159c1230d8219dc09082b3156a2abc15c89cf1b12261c0e18f9707050ae609086c10e92261c4158a668567048c09083750572140c30a8ac9159e29ac4e9898b0386381c6828611159a17fc15946158c2a2b844ca885113b118563a68615130221444e446159056131c34b8971056a170c4c88f990d0e1eba2c7c5ff16d1140e36086771b110ae62f282b915922b3c535898b0a0628341918fbc8a071b0415d82fd1fca0b642ff81bb188a2b3215cc6c10fa20ae4539899512d6285c5bc861515d10ae628182b9098e1b047f285ff0d1626042c78a708d170ae426383231f7a264c2b8865f0d162622281c96b0cee1b044fd882b0a051f46570874d94de20ac4c743758d8219dc52b8a5d14921d344e38d8912fe170c0e183748f5313f41808da48e9b1794415897e8bcb07442f24699803a217a311c81f1c8918562ff8fe48b1f15c44dd865f0c221f9a297c6c51b1107ee34981fa8a0736244b943759f2e2962188cd7b14110ace6b9858f043a15b42f9429b956e1a6c3418aa884d71834052826a84af28dc31d422395c6070434f412389b22422090c1230ba20482091c22302462b2414d8aaa824704840918225956e379c0d98ab0824704842e0812306fe2db43f787d08247048c0908aaf15c6131c1128adf082e361c6c685450c522b74340857506221f7a112cae3098e2f4c56e86290566188a0e0cae30a062af2091ca5714be294c527837f1aa22db2090c12102462a6c5268a970b861a62091c257044a048c55581c112c1048e112812102460dd21c1c5c31561048e66f84171be618440918d1286eb089412b812115662a8c3f785c315c9089612b8121155e2b7c5648417098e2b843608d8d0a8a1f143a68adc82430484111caa7152e36143418a988243095c3d48aab149e20645598ab5102e2abc20b8a1115621a4409041238a8a35d45544121882e20bc7a88df306ea0e0c11282230c221854090852f0a8a1afa090c12102463812508c7c5156925864178acc8f53095c508896106fe20bc3d48aea92c32b7c5718ae11592105c2638d87023a047c4b08ad30a1a21947aa817f011a054a508ca5b19be295a34cc4c70d310d2600e834885372b4414d8ab8900718b434886c50d711ea640187a88fa32b9c2818abe8d332a7c550856f1f2e06ec2f289cd056a197c3438a988bcb0c1c16f425784ae1a6436086770d5a17943ec469984ae366434c8aa7152e361434086851542281c2c0862d03ee316234cc2571b32175c2c0862d18b207dc34c8ac715562b447ef8a0c8d3318b42c08c5903ee1f4455b8a090d0a033434c47d1898e16043168c5903ee1f441bf80cd09c11f465718a111fbe2b4a12bc7d11b3a35fc3608da104ae2a944c28aa11596299454f8f970376070c18482df13992b2e54f8e071f2e18440dd81c30bf237644e642579b3a1b046d08acb1b3a24046de8ab5130e095c533801d10361a34184834884af367455882970a221fbc22082571c0e06ec0e18611139e17e46ecc3070ce20b626dec37f1b79373e3468dd89b7b36f43f789911a2e275a6decb6d09fa36d61838da49b4319dc6a44d9d8b0218b42fc47d19afe19dc36087d10fb1361634c8503153135fe2eb86910c5a3a945b44bd397a62af2565cac915562b2c0e087ee830319dc0c04c2594aa309452f4d7995a6283c679898c85972adc1658ae29ad322fc0e189009ac300747534d5f9afe2ada2bbc01d0aed0b8e10e82e29aa329442818a4e9a931804356483f8b0218b42f986ab107d34a64f9815a879b1a541e6497d92fa0452686c51d1b4933be1a8838499d71b141a64cc38a8a184463a4be597ca0b72660c46d077532d629281269953083c7b94ca585ba19cc27749f18646)) (q (ReplayFast.packedGroup 6 0x48a153c21505f10276306809d054d1ffe1be8379121514262de85088ff70e5c29045098d22142415d82fb0ff307dc17847f5897e117a3f4c69105e11f9e0eb82de8fcb269434f45098b8a047c34f850917da234a342c32b05bd1a0e64785b68aef0c0c33984d309a215da169c69b0d061a1446941e185a624f20e7cca509de07840e747af82b2224c3e846818d0a1a0452147a98a4e27da3d0cc9d05b60e761ce838f0b6d180e30186791ec519fe16f81d70cab16dc16d41cf839e0aca329c6091fc916be1348ef50c5e10ba2acc05302b514d626b853a8a5b076466b4511914a060c49f4435984600721c0c35909350dee04d80d486d3203c2488806869710b42f8428b98621eba129cc310f5e13b20d6c2531e7d04862ac8c12823f047c2e881c0823f047c0d681210d1a0a2c48088ff06121f3446e88fb147e23f426785c309de1fd448142f386121f32112c6911cc504ce1b68e54824316bc0d6811f0266242434f869b09fa194c32a867f0d0a1a0c2c6836d1f1623f40908a51193615141128e210a59048609088ce8537311c35c4225986a1a6a0d6c11f035a3dec0e081ad1202089447e8da50602170c45f88cf11f6016c4814225835a36d40e041338266258c6ca895a835b239c11281ac851704cc44d42258266226c27e88ff030610d20d6c4fd044904ce09981ad023e1b1433d8873023e04cc145829b069619ec36286ad09e2056c166c0551f410a6e7bd818f09da19ac14d428b826606b452387e50a4109fe36287a0835b04cc0d68c310fc9097e12f827f087a10ec60b427f9a66110460d425f983a351c21f8d34835b04cc08f81ad051619ec36286ad099e134c122845b15ed09166948158835b047c2908f7b09da13c426984d107560e0402a8d288267239c48381c1023e1b0433d813310e6221c0d6860f05e6240412f88bf1af209144c28cf3140d097e099882d038106b608f8133038219ec360887311ee1b04443867b10e6097c0d688fc84bf180413f811d04bd09fe1bd827f1581097e0ac8a0102aa097c65b427f86f6394456b41ad826a1fa45f48c4b0ff504ce47389071202237409981ad1c82070c4564245894614444564133826622fa0d6c1c1035a1ea40e086c1023e19ec6c48c130a8a23fc3dc88f6835b07042e181c10266240446e88bf0d1a1b04122827f182622b42a2811f099e19ec6c488870c0213b427e81ad023a0da42a08675059a06ba0d6c7e70f7206b213fc133120222fc12288ad023e0704099868d0d8219ec6c48c1310da14d433d84ef10da0d7c1d5817b004237a2122c1c31ce23e5c509413383821a3408f896b182615144368535048a13b427e813314e629943dc8a6c826713b427e811d0fce04cc0d687b9120d09166188c8f0bbe16dc7c941ad84fe281a099c4ed09fa0474618867b14ba29443dc8e51149a294c64785df026609140d684d88fcf295413f8a0e87030e041d5458f8852163a0e0cbb90449048e33786731709047e08f81c1148e048c3f2c3090e990a6e3628c9b0aaa1ae2112c69f121107060e085d1053608940e047df81b602b214dc29b0ba2070200ec01d17b11f6e00e87f88fa3007448c44d7803a135a3e6c01d18051ebe00e8bb28f43007450a41c9803a07223a6c01d0ffd028e00e80a28d470074351448f803a123a379c01d1c29082600e82088dc700745984011803a0042122c01d048908c600e82308d3b00744114669803a286a333c01d165518ee00e88048c5300747894605803a270a2dcc01d135916de00e897a89c700744bc44d9803a21fa261c01d11a912ce00e84b28657007419544c1803a2e6a222c01d0de50e0e00e8fcc86eb00747a54311803a3a2a06ac01d01a900e600e8038856700746c0429b8382047c14d8375019a1b0c1c18ac515760c44439866708360acc50543838a3603341c18f5315b6276c6af8f9a87071b0c439866708360acc1858b6086eb0a6c34581c085fb18147f2429b8b5e03340e082fd05362b1217ec4c519920a6c55342b38d861a4c5a78e1109861ae214dc7db1bc206cc55f41c191f2239c15981c1113622fc47f81051f3623ea0e0c9070382047c17e829b11fe355c45642fd91360ace0e08677023e1b0443982fd08860acc47b42fd8cee047c360887315c22b4c54f84a3157a13fc31c85b90ac90bce7cf85e70fb10b961bf88f685370af43714237982a203417942239ce206ec17c8d151f39070606681c10fb624220e0c69f1589047e0e085d10536070422282fd0c0a047c17288dd0446258c62e89da84470dd455d89d51bc6300208fc11f0382111417e828111ba1b0c30280cd044608dc56284c509c6362c3564237870637842608f5d14d2256c5b882368983170456a43838d86091c3a484c106eb3d74188c95b1112274217ec8dd088a07043618605098e3f9411184d90e990a0631285eb0cd216d2129cdb70b6d08de6f08d83046d070646e81230502094c55782fd0706261c1ba81c085fb094c55782810246237436086771b12261c75c8ab305fa34144e742fd8d8219dc6c489870442299c68682fd0621094e09185e5120e048c1298d0c898318a455d895f020a377a129c25311ba048c260895518ba0c1c4e44253920e048c360828111ba047c12984c11a1a19dc6c48981060e1f1c4e444c191f6048c14086c10cee362460985450982) (ReplayFast.packedGroup 6 0x1854183857703b60f0c0fd861505f60c1c1078f730aee0b740ed82190a3e11f433885cf05ce12dc48485790859181e47a85f5928622a43fa8dda83b7083c16e8673060e076c40a85d68aef083c7b9806505f60c1c30a81fb076f239445e88db11ea2de44a7439d9eee29147bd40658c7e181c183820f0c2a0b7403282c110fe0f0c10782dd00ca0c1c160887f0c2a173c42840658c7e181c107863f05ba01943388215076e1d4c10c83070c2a0e741e181fb0c020bec18386150b9e15dc25b8523019a194c484842d885a1fd447a439d83b617d47bb4065841e18fc16e8671042a019430083070c2a233c328839d0785194631286c30ca21eec2f8439d8c7e0c1c467820f05ba08543a985d7073a329246ac95714962a1c5448a3f1519233e31f83070c2a173c2e581db10a303344a8890910a2249231fc67d0fe6185418381fb12a223d431f88bc872b0e542bb486d847a033c069863110d921fe0e7838f0bad21b62ad86be904b179c35c481594762f9231fc2971c0218fa3fdc8f5117a25447de87f591ca0c8c46d47e78c5a160434886010b8a08140d647af85421ebc0ad45f5873a175a1a5c8890fcd069e01f81a686830eac5cb8605068102262fa80891ac20d2c01c46a381c6086a30ac2d30c2a1a4c15d86a303fe0bc2351ccd705a514b60fd8f2f0a590e3e61886a3071e0e7419582dc8e93094c3a485208c2b0bec16942038bfe1a4431682031c2618523f9c6c31f1110660eb81cb1c32094c35184190c511e9e23e869e8e930e5c3514685963e26845318a2f16f22a0a32cc9251bbe24c2329cf871d8217c2321c9511f7a23d231dc94906fa2492226c44d115116de2db80550489183e3f984d91ac917e6290825285cb23e417289008bd3014403c457d8afa29822dccf97126d16de160824507221ed405580bd1bd116b626c8d368b3325244928fc3023d160e066892516da24ea2beca79144a26645bc8b028aef0764089452d8cfe16142f4836a868316141a0450984720daa26cc4d90a122c6a283cfbf0a0e2c7a284c37706fa2bfa26cc37906fa2bc2259cd710ff50e36617838d0d0911364a1818311e910b66ae8baf07b2356a1c8c2bd0b6e17a41c843418bf60d042f8438d806a0e32181c51111e107ee36281fb0605109e4a7893b11ca252448b8fed11790c0e18184d9060621b21e1c931128624944a48867122d0e46338836b0b6d0e3621687a686f70e342598391169a0f0c1bd845e87230844207436b884e3c52197c5850bf109b67cb8948836f09941368601036d0c16045808504be205217ecb1506ee2bea16cc37906fa2bba156c085011602e406387f483270c0c156819284870e4464e419383261b2418288cf05bd064e290864303260c0c121830305fa175c31d832f0aee047c2848951124a250c6cd86588487165c16f419385b214b416c830318ae11342dc857d03261aac0ec859883270b6432982d90606315c22685b9004a00dc27880cd0b120dac0ec811318a60d1c1218fa104022e946718d19183e33fc126819286d70c0c1b584f110fd0dae16c830305fa12dc30481d918a50b6636285ad09e203347f2874905fa175c181863b089a047c33f8c070bae160c181882506d61204242866b0ce62f8c16c45ad85fa12dc33e86ad0bae0c0c31d88cf05fa175c181832f0cfe160c01b8dbb023e0cc46db85a90b5a086c15289eb0c1d1fee5768aa709462b6a17ec2fd0d97174429042fd91aa1b2c2e582fd17ca1fec27642fd8b96235436582fd074d235646a8521060a327428e48d586063274221867d1db6180c603811e8ff7134402b8b0907551f9e48388f7094623fa307c5f90c1d0ab63fd82ad01be33aa32ac7e701160d6c32a48cf84160d1a444c8cf1282128448847e991122e4231dc1f70fd1113670c807a848708fc12180bf019e034c31d436b896e2094226848106d521c64388bb8919f127c252891490e3269443848ad8d920d1a3f9cd71160a2c843f98b42911333e41ec8cfc8beb17cc2fa808b1ac121fe0668c068b573364606824d19d90d962d583648a131a5c28485d68fd30aec3f4487d807a00ec00347fb809e0b7a271c87d0ff6343c5d143918722138a438c9430a0a24c22bbc57709d901860d080611bc921b6197834890bf3bdc7e38d1290a324c44a68917077212841bb83e48d4f1a9c69b482d8b9a047a414c49f160920965dd8c2b06991fee65983d117391a9e5d283d51a8119662e38cc310e116361be84e189c219642c64643860a1b2435384d98cda0b6a249c4cf0c860d6c2a0446185f209ac14281b6856f3dec3fd8f76851f0a3c35c401d96ca0e7c15b81df003907760ee860d05ba1184338849288c3077423082dd09b219c451543a5857e0e92411cd4b0c9e3492298c67105820afc2cc8393074600e21d2c66d0a61076e23081dd03b63dd44f783a50b6d138e27182da8c87133c4d786428c0f1b0c30347d7894a2bea351c28b09dd073e0ec81ce83b71f5c35182e70ce2076a40fc8a3192a23ba341c3c906c613aa271c6730d05073e2718c31039d1e8661887a08bbf13442ef45ef8bde17ca21bc03d086d1e0e14887829037059478e42d58c020b5240cc46d169120160b28d108d4711843514231948e08c234eca470d3916e62dc82de8c5709ac3158a2c8a1b259c286896489c730c427141238cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x7fe77b8fc70d6d07f64388521032e113466741d9921225341dc8930836f21c42908197199e23d449882fb0a2104860fb81f30cc2175c33b868f02421b0411b811f1b4a217c28e8207040207fc25784b709c62e5c274883d03fa224c6a481b703b20dd2257c1f70a06175a090c1f70bae3694090851c884b056c0ac817316c504860fb81f303e21984103820103fe175c08f885f095e12dc2718b97107a07f44498197028608dc11e842502420dd425b834b1746348c60e87830f45109611b89f3084907f625b8b7505c226cc1a58ba319c2321c077816103f912be360868f060b0c1414d44998fde229224bc6930532203a249c2a503aa0be2230ca9311790e463358390886b33e423c8d00885b019c27744279c022542211cb8919462e245fe8c3c883705cc794408f811e22f216ec36d0376044a047c917166602b404788a8827f04fc35582dc883315ec2f54417882217da1dbc5c5072b1a540fb852107290b760fb869318da17146db82dc872b13b41c8c67305e10e362598b4310522bb211bc693058608da1bdcdd519dd027e04f82a6858b0b140f882f0814302845ca409d8bfe0274332837a813b04d404e418f814a063c0ad41918d2e1e9a0c7c191031e183405282a5176e1ef411780d5084628b411384af0cd2125c695437b88521aa211dc23b0c510ac61588884814708d417e8a35110a0c7c32080a2847708ec34e432b80ca04cc195837b17da195c468437b97da225a1b5cd4f166d0c1e361836a85930b24183436b8bf63f7209fc6930c5a07dc2e2813e869b1a4c2da41339bf204cc34f43419226247c1bb890085cb1ffc172432f80a23dda195c9bd0d350c1e2c3884a8573160415c43058cf63ae217ec58506d50bbe0328ec485bf0f3c28040a3810e028a02cc4ef00b210d216ecb69104a36720aec15d0ab50b5611a82d5048600947bb8d45050f0a1c5e8842e85b709dc31e42d985b20bf2160c4e306090afe3028534857b173c3f242bb8f8239a43088a7a854f0084122429990de395c177428f83ca0d32145c693069109b633c8caa84d308d42f74267885217ac13982330072135c2a08f6701fa3b5a129c27506720a62121c2d500aa176a101c2690fd608f4069888a83f702f42a441d98d26033c14d41d7907e14cc6ce41d18afe04c20d6c93b082e245a09fc581035904c6318862f01a902762148b3f0a7e19bc35985ea811325bc4b484ff12d9019609880650b8602746ee80650d22075c04e861503f619f40ec82531e5e19fc01b8035004a13542e0813f03a216f404484610b8a0b6a044c62d0c02022209fc0650b8204fa0ecc39d03af0274032869103ae0aec3fc41d783f6185403281b3013a080c1298f2f0cfe075c4a7892505be076412141d780ca18542de862d092e075a129c1fb0515080e04e8ddd013a080c12987a10a41080e0fd861511aa18542fa409d851e027410181d1054d080e30a828f013a0194101894f0e9224942de8243929220c42e2811e813b185414784990582099c03285c1013a075e2e282be813b16f4032c09d060e17546d2851d013a019434686c107321aea032c065013a0c1c121409d80ca19f4784809c826332a44e2409d813a0d0404e832f00560274032832f057a09b416e86151ee6075c0dd851f0836386418e81311ac20cac284837b0b310b7615e841905b90cbe04e832f068307447b9432f83f6185445e88a911ea25446ab894284db02740328e19068102761368065013a2ed40fd8615065e0eda1a0c1d90c1214c416e432f84da0194197809d83f6074404e80a50f5e0be2197c1fb00ca09b4797852d093217fc33e86730cda19c41608391051a0284214824485f70ee4484426d80ca1a2c17d826c862f11f432c42fb83f618542d8860684db185417d81bb03b209b217dccd7027d0b2e1488cda851f07ec17d828b8c2a181a0e5c023014d04fe30a81fb0ff5019609f8065138904fe0328317039619f41c6813e83b702e403c413f976a076c0ec81bb0c2a072c0fd813f00ca252414587a108fa0cba145c13f0c2a21c429082530596141a0e5c67d0fe60a2c0e580650c2a0a3c16dcd0d057d0a3e2ea83c28517072c03286150b9a173c23e8521039f254425b89091ae2352a0e5c13f00ca19f416f8c9d0f4230c414581cf039607440eb82db0caa2e5c147811f07560d042db866d051a1aac4128bc70c2232741b682df0376164c4a3863909421f5a09fc065138a04fa165c4d905950e3e08f83a70b590cbe283857d06fe1a1215fc3a7023e033428d84b70c1d0a3e3378585075613ba09fc32f027e019414785cd0baa369428e8f7702423084249428f865e18541ce847d057e0a3c4a4432f80ca0c5c09f867d065e0e362e685d10d821aba197c065062e185421382bf80ca3dba09fc065027e076c2bb838e83b7019416f413f885a0b043398065071a07ec03283951b4a10b415f866d0b9a175408f85d10f1e217c09f831710da0b7c0eb8d0704222224271865507560cbc3088639032e2c8c0ed88a6872b185421682bf0cda019418b886d072a0b7c0dd826c872b0e542d745778baa3432216c06505b50e967cb894c871f07640dd861504db09b44a642e797f230e4003428f922e24c4668892484cf0c1c1c785f883f30a3c0fc41db9712328a032c065041e3dcc0ed86c30aee099c1d282dc83b7) (q (ReplayFast.packedGroup 6 0x2cc2538bd519da0d3c21c8a411a05000e06c8cc702ca036c678806301c633f423784e516b6000c25384ad17aa10e431a8d0303ba33b45df811b1c4602ca0eeca410f7e169c42c411b81ae2e442728c32816713940718cfd01b633c45ea8d0308de129c21c8847095a18d406c8cc702ca035c5c880c1017a2d6c1dd879b09f2166c63c87bf19da279c3c385510a4a0d9c2178675006a1a4c08d400381b2331c06b8b9101c633f4272800301b601de2888cf08003038c67e8d01000201dc67d83610166303406b80db172233c413b82710a0e340c676877d14821b7c228850c81673404000807719f6139405986eb0de21b7c3c0850719e2038425740b39a02000403b8cfb06c202cc5c880e101be33c4663827704e2340c67681dd148114c63be852d8dbe313a059c07719f602cc0718cfd08de139429686db0dca06743c084a70872325c6cc452d89ca313a03bc0e319fa11bc27280770efa1b7c2888cf101b603842578c0c8a2309d467a450d944233da03bc4e501c633f4253843d0876303467b80db19e209dc03b400181c633f468084e50002303406b80db01b22e44678850d17aa141c6818cfb00e608dc67b450d9722331c0718cfd09ca000a284c80d1959000e02e877d0ef21b7c40d800300e1141e27280e319fa2f5475b8d028003038c67e8d0108de1394060807d000231e402f816f0f2a1bf43bc8791094e10e4220843d19ee33ec6cc85250a9e13d47a48cfe8003038c67e8d0108de139406080bf0172000466380df1d222e44678803b00e22fdc37284410f0233dc5ea807780e6340a006cb910076038c67e846f09ca36ca000c07d01c633f4680846f09ca02fc283876f10360174000800d17220384678807719f610f45ed841f048e093c12585d919b221e4676407780ba2e4403b8db68a0f13940718cfd0db61de42538441087a33dc67d8db707da12ba272c0e319fa03041e784e519fe0f741eb8cf71db233e2280c05f18f1139627283cf03ea13940608d030a023d2467b45018a0234040718cfd08e20f7c5c880e101ae037c6788c0d198e18dc22082450ac2152a280c0e319fa11c427283cf018202f43fb8db719ee33ec1e283df010610ec01a80251722370c07080d7022a331c6788c0d18f2091413b805f02c238b2272c3cf01c633f43f48cf907a203a467b44d985961bd2074c0e119e2018c0718cfd08da037c66380d7181a01f4074833f0dcd135e1ad8a4108620eac67685d90b2e3e9466c40e980a2091421e8cfb06b603a462a424590c2084466c40e9848a0ed42cb8cd881c703740718c0d172203a477544d5879e07d2259c3e107b633dc0398cf881d3039c66382cb0dc21ca40738cc701ba30340748cf118aa052c23c44af989e2e42249c15f08f30614212c33919e90cfe7678cf48597057c0b082a1995a099e4068c78848b0eac0eec43903a320d462a4141923a060c44e40ff8cee1b0443940bb82b2087463e406983a218ca004cf9d017602940ac817303ba00242bf801d0af628ac33c87c30926173413382451f52050401980ff0cea1a4c3488b11084a147c23e830b104d00262e5849300d2224c28180bb003a0b2c63b80cd0a4631dc61680a50c16165c17c82a1042a08042de863317d60022165c4930b9e073a05dc4930c160e4c05d819b019e1a620a7c183067e0b2c0a741c989a6072216ec4e505ba2df21c7c571071d0cf619e817f0c45119e0bf8864852714dc59a421f8dda11d4041884d016e06140de821f05260942232c4e90759106e0408f108793085c5d4859f04022e421d1c567094d032e16180cb0cc109ce33c86c51d5509a61d1811308cd090e305857b0f8608d4089826904e6090a1cac395157e0f246f38ac487930edc2e68abc876f162408f43958b7a047a0efc3d904b1076e00f81da839b077c0e6803884b321f403840898a1a0222120c063010611cc713422d805609020dbcba1174e149c5c340a18ba60e5431285cb045a02841ca85fb0352078c0298f71047a09640db8c0e845b082c1ca85fb181e172c0f1802501420e542fd864d0e9617c43318f8881430e542fd85cb03c6015c02980a10fe2119402980210ab21c7c122822d0ccd0e5601589e083c706a403281e2871f20bc622836d037618aa12bc61304ad0bee3048b9885c315ec11a8a2b05fa1a72110c8bd04422392162c05301ba214c78384bc853311046cf8136846f11ac21d8e7e83fb0f443f141f38ede186a0f8c70b0ec613e423c8e3100d507b60bb8c1283d72d2c49441d982b6106c0ac41cf912630aa0dbc0bf1e1d04860f683c8807f1f9401f86610d26047c16281d90b3617042e1852110e207c41ca811f036e048431d8d3682432e9467f81cf03d6029459b812083d7319401e814308720b8460f81eb19c62cdc6958f9d0c1a0d6c4498c2b08c507c60cb8ccf076e207c2c6892483b31a4c0f88da510e2175c36181ff03b235020f8c03f0a421a4c14c8c1283d707ac6e38730836f2fcc212412188c2338a01fc1f7007e1a5c4d285210bae081c5d286930d86047c0ff8d4107b2352c3228876807f07dc33081210ba2148443886930d8607fc6a081b7046e00fc64984c7071d00fe2e881f703e607c4103852110e21a4c36181ff1a82047c31a8ba503fa050c11b823d1a321a9c1ec8b371046352c671824904e225d401f888d183d) (ReplayFast.packedGroup 6 0x2e4123824f0496336467681ab00ae130411e4123818202fc05e8375181a037c5c880e319fa048c6568f1b028f052462a4123817a02fc0608375181a038c67e844101720e0c67880df172201d43cc86e70ede372401480b78a4a02da03ac0010ce219b433980bf16b6091c1258074816f186c67d4075981233b2009cb91001b139403a4001816e2e44272807501c633f40008c0d001a33fc06c8cc70ac6036c67886e10e52004c67a40f586b20fac1e24001828e33dc09180b90182000405f80f5198e0e0c67880b71722003467f84e501c633f46278e530db61b94123824f04961dbc3c08cd919da3afc43c8d030bb217b44dc8cfa828f048c05c80c1000202fc07a8cc7070633c405b8b91016713940598e52825311ac67d41238172030400080bf01ea331c1c18cf1016e2e4427280e319fa10e421e844119f633dc5a385d90246340c23882770c6e313c36d87930c39048e21c800101c633f421e8cfb0a662d6c09440f5816e2e4401d800d19fe000427280e319fa158c03886dd0dc21ba43948a27195a03d467b81d1087210f40d340f5816e2e4401d84e500e21b7437480e319fa11040e840b781ae037c6068cc7016e03a60a58c54816f035c60680e319fa03a467b8441016e33e40708cf109ca279437887811cea340c1fc81f481d302dc5ee8cf8816f035c606807d01be331c0708cf1001a33fc00080e319fa03a467b8123087210f467d835b19120a4c2928cad028e057c05b812701da03d472b8c78816f11b403185630e421c7438b8781016e1c8c71a82950311048e0718cfd01be331c06b8c0d001a33fc40c877b0dd20742074c0df198e035c60680e319fa110440c877d0eb628c462a400d801a33e40918c0d04ba03a467b806301c633f4236844119ea037c66380e119e201f476786e704890a461db838681d30974201800d01d233e212ec123181a003467c8001172203ac12e80e319fa11b427e854509ca313c3728781074509760918b91181a139429684390002048c60680e319fa10f467d844119ee2d1c05c80c1017e003467c80eb198e0e0c67884e50efa0974251830704e31004483425d8872048c60680e319fa000421e8cfb0a6613945ad8bd51a0604a64238ed681d730345c880e309ca05fc0ee80eb0dd61c6c3938291189e04a436d41e3995a069e64c8cfa825301f40718cfd08da018c6e4852503a210f467d8537195a051c0af818502520c943ca412389ca035c5c880750002003467c807719ee1b6c06c8cc701b633c40718cfd08da018c2728401023733d419c8ecf068a202a03bc0d9198e036c67880d71722038c67e8cf908da018c27280c1017e010463780710b361b6c37286df0ede1e0403b86350c6e340c3198cf50bb2058c75d89b919da17b467d407781c633f406c8cc701b633c4236806309ca2ce467d8029195a01fc19f400d800203045ad83f506ca3bda000c0e319fa03045ad8d010002157467f800d19f20fd40fa83cb02461692006c0bd017e03040718cfd1a0215846638375181a037c5c8803b01ca33c4272800d19f601dc251811b1a0609dc3888cfd088233dc67880b3848e093c1258cd919da015c0d34077801a33ec05e80bf0182038c67e8561198e0dd460680df17220394678846f00ee091c127824b19b233b444888791a06176413b863710d63b443bf4077817a02fc06080e319fa15846638375181a037c5c884e51ca500360718cfd0ac2331c0728cf1017a02fc0608375181a037c5c8846f09ca0d5421e800d17be1bac3738e230ede2c342a3841c801b038c67e843d09ca02fc123824f0496336467688790bb2107c001c52d0ee50006680800119f2000c6068077198e037c059800d19f502ce06f8b91007602cc0718cfd08de13945fb811b81ca33c406f8b9100fa018c0718cfd08de139406080bd087211040f18cf719da0d6c13884310bb2046c71787430dea21740b58c791d3632b208dc24b04e2018c1148fa5033e3364371852d177e05ac0b78cad01ee31e203bc0b300fa018c0718cfd08de1394060816500ee206c71386f50ef2077471784a7172210e421e844101c233ec67b8cf100a2101426b407782362e44070807683c710e42208a4106b633da08dc16501c633f423784e5018207743be878d094e10e421e844119f633dc64b888a8167038c67e846f09ca340c0598cf101c22e4408d8cfb087a129c0ee877c8237340c0598cf101c22e440728cc700c613940718cfd0236078c2988e1a83c702cc67880e5198e05940708b9101c633f423784e50182185c14c8cf703ba1df43c684a70aa210e4292888a83bb1394296411b998e01f40718cfd09ca206c36d84ae816701f403180e319fa11bc272827717aa1de43ca8bcd02de0a82001c00119f2018c68084e501c633f406d80d919e2331c0018cfb010602cc68182770c6e1f22059ccfb01ae2e440718cfd1a02139408d80b319ed046e23780410bb902ce67d835501060364663816501b633c406b8b9100c6038c67e846f09ca030405f80b319da09c45df8e290f92388c2cd8635077618cc2798ef519fe100408f40b380aa33ec06c8cc701b633c406b80e319fa02cc08d825d034f165c0f1411b9722069c66c40b38106018c0718cfd08de0cfc36d400381b2331c0b280db19e2018c0718cfd08de139400186db0dca1b7c3b18781177e))) (q (q (ReplayFast.packedGroup 6 0x843da433f82ea02045b3430f80023b7c4408874843f058462a80ef00be052c02180830002288c386870f1b7e1ba46fb8727106a042c0848439087e136c67b805107fe0ea4440834f1a02087c369404f889e0c3c60686eb0dd201f4381870f009e32b474e833e809f3154204804f10c50cfe19f817b0a6e26da19fccf900c631540008d01086a059410486f5137e09bc63c81790de50c9623f8001080e12e218cc06f18a9097662a814501e233fc12e8ed31722099c67b430f98aa10e42278307906a303214ec00108fe315438d8ea9092633c4222830e85330a2423c8cf084cf0d6c02883ff0f6d097662a815f1dc233f458087351a0233dc5858d9319f214941ed89e88497057c62a80f118f2092c5c884370e6a1c6c67b812704a714946c9424b98f2315407886f919ee3b4c37f870b193e091674e8cf8847b03bc27c855300d508de39c84c91da5082627c826683c716f42bc41dd98aa05f40bb817b18f2331c65681450c8d07461fb8efe839f28847338236836b0fd46db41ab87f225620d3c4050729062659a8439094d038e1e783ed01c62e420acc6f9172104a621c84510252129a01dcc4f00761b84680872915f9055e1f58db682a7059c38587170f2a382c7d9832d19e9051e37c8cf68247340c13b8cf082372d6c76d41118c6a193c3228cf11a0609dc71540f984de035207ac071172103a61f58cf681cb1d8c38583bb002e0442071c43908a233ec2358ef0807700ec62786dd0dc21ba439480931f6e289c21c81e281c33acc5c840d986aa0904639841f04de185c2ec8c471a05011e493804708820dea06bca2108760d4c63f86dc816f101c67f40b387b613dc6f58c4e8137008404d80b315ee148a059c5d1039e368c25f8bcb096e1b2423f815910e637a47b0851c813706543658bca812b3c8c03c40919db612da040c661023101de000806680eb38cc0494057902231e2027c4db0a390106220879c801b103403c4005881a31540008cad028a013c5f98cd9181a085c6788d0b19e900060068c0d01ae2e4406d8cf1000a34040208cc702ca038c67e856109ca015c6768001048e094c67a405780ba05942378eb3177d00060068c0d01ae2e4402e80db19e200146808041198e05940718cfd0ac211bc00086710cda19cc05f8b5b181232b467a807f06723202006cc5501c633f40028d010082331c2b0846f09ca010c0a5805719ee00344ef8092801b00340718cfd018210e421e888b19f501060028d010002030405e80bf06ea03946068cf118aa010438d8077048e092c03a8ced195a05ac0da823d029203c4763407780821bac05e80bf01820dd460680df172200ec00680e319fa3cb45ef809519ee33ec21c888a808302f405f80c106ea303406f81dd1721003600280010ce6149429e800d0286038c67e80051a0211bc00080bd01fa04e467a831902e233b40208c0d01ae036c06c8b9119e2331c4f3856106721ca40c54041800200340a180fd017a04e418c8ced010233d413d80051a0205c40208b9101be0242020c0e319fa0014680846f09ca00ec593400d800213940068c0d0082331c06f8b9100ee026463c80b3194e026c65640b38a5a1c6a04dc0e519e2037c5c884e500ea20e204cc0f9102101de0028d0102e233d202bc44113be2792020c0051a0205940718cfd0ac2061c0028d0102ca038c67e856108de1c8c009c19d0aa100360718cfd000a340423780d701b603645c88cf1198e01740068cf5067209d44028723179a1422006c0e319fa001468080d9198e158406b8c790c8e1c9c36f8012800b13940718cfd0166331c165800519ee01dc5c88a1f00821b74374800d13ca015a006c0b3198e0034656814518a900360028cf709ca038c03b8b91143e1b6c3b7800d000233f405e80fd027609e405b409181d2331a03bc0b3198e035c60680e901c633f406b8c0d000a33dc4f286ed0e52038467880b3198e0b2c23c400d8166003403b80d702ad01de0a1800519ee02cc66382cb09ca038c67e8b9100823c6c02bca3d181a036c2128cf0801b050c0028cf7000202cc66382cb0ce219b433984e501c633f405f8b5b001a2e4402e8a1f1e361b7c60680db00ee026404d8cf1181221546768cfb08d62efa006c143000a33dc00080b3198e0b2c338866d01c633f405e8b5b01c2035c6788c0d008e11044f280750dda1bbc39486d719ea0ce413a8189053a12744be85011cbd00160598cc709ca038c67e80051722038406b8cf1181a003467f87f7080633e4031846d01d2015c62a8153008601d4048811b0dcd015e0598cc7000a2e4406b8c0d001a33fc074840309ca226a006c0051722035c60680b3198e03a40028b91001a038c67e80b3198e0b2c77087250dd2158c0028b9101ae30340708cf11df6024c02b843d06b633ea006c0d7181a010c62a40058166331c0718cfd0182048c63c800d19fe001407a8cf8800b13dc00240eb93d232b2006c0b3198e048c63c816100da017400080e319fa1fdc67c846d01d6036c678800d0dbe2efc67681b5028e020c03f8cfb195a03f4104414799ea01b40598cc70fee33e407580db19e2038c67e846d00ba3b3c36d80128247000407c8e568167048c67b80b9018202fc1c18cf1017a0dd460680df172213940718cfd016610e421e8cfb06b60a4c6568057028e20e202bc001017e) (ReplayFast.packedGroup 6 0xd401285851bd202ac0988848808f011c66380eb1a0204ac0238cc701d6340462a814b002e33fc078815f049605f404a87031da6097467b87251b261c6465a40958e4e0a72023ccff18aa011c5c8809519f20f6c6278171195a052439a8367002e094c67b41718822011c03a815783ce340204ac411008e01d46808b91012a04ae0148cac812b0d8462a814903de0eea023c04706c23644023844519ee121c67f8c5519fa005c2208143029232b46d38c79012a36ac680409588de13d41bd4047808e33dc133812a808f33e467f8189012a31e427b8c5502fe137c1e98157008e05c40958d0118223ab423d86451a050256000817501290626205812a82e3137c3b487590ad2144a0abcb131b821ce2095ccf919fe315467e8017028605246568da718f2079c680855d08da05bc11e40eb882201d462a8cff02ca052c2af8017030e099c3938cf71c461ce4122407599fe33ec0458c55172200f4000807519fa0f8c2ae846f00e21b6c37086e50ec61c2c3c987590f022c4c2538c79087203ec0758cf70e7233e46628d99169a1764292859b0b52032c68180d504de188207dc7630aba33ec243848b19f2340c27983bf0b3a1a6c28a40eb99fe01d467e855d17220f8c2378c55007a01c43728781094e10e43708759111614947bd80eb074e36dc67c82bd09e61452075cb9119fe33f41f18c55007a01c436d819d0aba11bc1f58cf909e61532065cc5502ea05e40758cc680eb33fc62a8b91007a000423f807509720f3c03886db0ec60ff40008cff19ee1ce43a08cf880eb11fc62a803d000210e4227844b181a33dc1f080711e321b6c0a1814b02921d3c3858cc7195a2c4c3e88b5118f209bc19b8f3519ea0c340b8833280a304ac67c404187ce33e201dc03b079e33641278cf1002e3154021864f042e12dc5c88439194100ee66c824f19e2005c62a804307fa193c10b84b7172210e478c401798aa010400b807519fa3154021808d00fa000401d8cff01f60d6c08a80511722017478c8c4f107210e436d86dd048e37dc085810909b61374167815719f2062466c83a30b560b440e181bd050a1b34157835703be0e9c1d785c50baa008c4f580cb12921a0432f41df857a17340d9c5cf121106262cb8b3c82af005c0ab80fa80a3005c07d844500a104961ad87ad1b31014667e8017007633fc07d811518aa010c67c81250872014408586ff0e121c5c3c481891a0213cc2ae851283130d6c62a8293191232b42928169110501460928439002e014407d835b09b610141d4412599fa33e42368017007633fc07d811518aa010c04986eb0de21c0c3c0810b094e13fc0d3411587ae07bc67c40fb807633fc00b8cfd18aa010c67d843d01261bac37887030f02042c07d8b91022a0f5c2858cf91b52085c0398cf10c6e340a08ac01718aa010c67e8cff19f610f407d8b9100a2136c04986f10f0211ac04684a709fe32c467c835907da3b9207dc3e31e3100ee67e8c55008604545c8803b19f639947db403b822a2e4427e801700ea33f462a8043011a0fa467c87e903be3c6441c86db0dba10e4123870b0e2e37dc08584db0076331c0d981891a0201ac63c8811101a00cc3d880fb195a05ac092853d061a080c6e94189811a0fa467c81df0dca1e04236835b031200a421241b3894609c201dccfd18aa005c1b6803b1a0200a45b687331959045603b801780ea33f40468cf7002e0f3c1e88cf91b6e117c444401799fa33dc4f286eb0e063c6c5c88c550086045467f801709b606cc08482a119f20fdc28e42a193ca1bac3ad8e230dce110403e806306a204dc1c386cd053f06fc7cb41b398aa010607780f10541005e4f286eb0e06010c0208017021504564f286eb0e06137c7698017008101d667e8c550086045467f807519ee0f7426f89e500821bac00b829e80eb045467f863519fa315402181b306b210dc67d843d08d6024c03a86f1079e1e0425585c10aba26d4680443783660d6408a8cff0c6a33f462a804303de10dc680855d08de01d45fa84391722366402883ed0f5911161f68db6886f06cc0f7835907762e441f685c11f0d0eee62a8043189e3c6421c8d99052610920d9c11519fe18d467e8c550086023467c83d708da01d421c843d19f60d6c0d982930a66322465684ed0a4a0eec5c8836703bd0eee1ad80510b922f220d9ccfd19f211b467f83d70c6a3404279855d072a2fd42028b90822b045431a8cfd18aa010c04683bb19f20fdc6db8cfb087a11ac04986e70de21dbc3c084ab03661e2c3fb8cc70ac234020d9c3f71b6e33ec67e8cf708be186c0d98d010a8e24320d9c1b31ded0eee31a8cfd18aa010c23683bb19ee11041e88074877701dc08ac63519fa31540218b911e3633dc1dd8c4f1e321b6c3728439087a1e0467d83e919f20454680802919121096656852506cd045623684ad1c3607c46638c79102203dc08a43e987d236da1ddccfd17223c6c67b83cf0fd215e42df852087472e4466c865b19e10e0e225832484072e2c101403b98aa052c2b0803a86f701f462a800101de05bc3b389bf04de1c343e886e9106a331a1b3cc55029203c436d871706cb05a4093433f98aa32b40a48b9119ee3c6c39a8cfd19fe11fc0cac4071cd505a60b48cf4822b10f467d808b087231546568149093e0cfc5c88839048e05d40008115032a)) (q (ReplayFast.packedGroup 6 0x14c0448cf91b3236dc42a852507ee32b44f48b90811302245c8864b0102003401481548113014467e801919ee02042a2800d198e31542088a210db61d8c38b8927005232b4078815f028a35d40934081801a331c0288cfd003233dc0008d0108de05942b08057030e050c32580a917220094510842f00271b6c292801280af006467b800f0e4e1b7c5108b9100ae1e7c67c4057803233dc39386df14422e447118d01001a331c007892704120012029c01919ee0f3c1e88db719f10146192800e801b003c0298c0d001a11fc2278194801b003c67e800d036a33e2006c01919ee00345c88a210dca1e0436d87630dbe01740298c0d026e015c63c881100a205d40108cad00fe05a4236801919ee022c0008e2704de03542458d030836185c13b8ced03fa33c403ec4391fa1015e2368057003233dc0068b9114421b6c38586df00ba00040358d010052123c656826f00fe059c713405798aa03b40778056801b014c606800f000201340064053811a00640078c5500022d6c0298cad0292005c03a807d079e36dc3d5407d96b600040078019011a31540298cad0292005c03a8b9119ee012c78c8439067d01d66d884090135014e03e8c5500a231e407781e71a0205bc029866704de01d467c843509f21d9a03bc21719e101d6793800e80a7003c0288c7903ce34040b78c5501de017c03e801919ee012c0008cfd00a611bc67c84871b6e1f441e783f704de37b407a405387a211b4023c06b09f21c543b68f008033003c62a8019181a0fa467c8047002e052c0a48cc7195a1e2c5c887e904b21b6c0288c7903e2055a028c0f71021011e1c1800e8033003c200800108a2006467e847f0971006600084511fb20154054835b075226a42c484db18aa01dc5c8803d0286003c1f48cf9048e022c1ec80710dba37dc36a810b01da00540e681c719b1003e0238c0d00a20134029800f19ee11441f68124801f01d40a1805306c2121c0078cad003234040b58c5501e2011c6068cff09be3b4c37f87090e2e1e240938525085e372c2278cfd07ba157428b82d3027e2d3203ac047181a014402680191a02003c6568cff18aa0004054844f08a213c467e8cf707ba157426f80750a26145c27a869718f202246d38145198d01d62ae846f07ba013400080a908721e143be84a680a7011c6068051009a00646808cff18aa000467c84f300a602a421c844f08a233f467b89271baa28c2029c0191a0233fc67c84f300a231540078cad01e2050c11b8cf704ce33f408a81a680a30064680841100e9006662a800f195a03c40238c0d19fe00045ad801908a2114c67b8051014a014c5c88af9028a331c2478dc50ed5014e00c8047181a0144052845119ee113c67e843919fe022c62a805319f228c43ab875b0ec61df4587881918f2331c0be80811b5d014e00c8047181a01440528c5519fe114467b84df089e33f41ee84f1001e32b40d58c55000205146cb8cc680a3011c606801908a213c467b800118aa003c65680f10872113c67e8051014e050c67f8ed30e0a1b845108b910e121d845188bc519f1014662a8cff09be012c1ee8025009a014c5c88cd914421b743958df714620e2c3e58cf90386261c2e28ef8803331540078cad008e303467f8001003233dc02880ad13f2050c39a8b9080a3315400c8cf7009612240078cad01e201fc0238c0d19fe00041238095004a0134029842f035e2e4466c85250bb201741f089e9198e123c137822f19da068c114873f0dbe1b44510835100a233f204ac01919ee122462a800f195a03c40238c0d19fe000405481431da61bfc38b8095086614941b240958bb2050c656800102aa123c1178ced1e1633d200cc533001e011c606808b00023f6402a835b168e3d1c2768155075e123c0bb81310fb9003e0238c0d0002003c680853702f600640a18279027a008401a80fd014e22144634019812a33f467f8047181a003c68084890a6e223c67b83dd18aa137c025817b0002022c06a80ab18f203bc76986ff0e121cec3b18761161e33e46cc8e8708720e1400c80eb17060544663856319b903ae2ec826f061a08e41158cec8157003c680817b01ee165478b400f812a33f40238c0d19fe104462a855d00ea02ac0978151198e059407581870e4e1c8c3878785162631e40bc80f7001e33dc228811501f6022c00080d5025610c2007c55d02ca061c39387850e061c8c045841118aa00041ee8ed30016003c07d80f9103504be0558047181a104403a8cff18aa192c2288cf709e2137c44e40ab808e3034208809519fa01d40268cff0aba11bc0458c550286192c21c845119ee012c26f83dd094e1df4711875b0f0a1ce41c2838b0a2e33e41a7832b090e0f3426182f0812b011c60684110002113c04a8d010156050c0c440ab815614e40008047181a0254680844f19fe05c409781730c96189c6638b910e7a33da0b8c001008e303404a8d01089e104437981710313192c03a4171815600040238c0d012a3404227847f19fe022c20881510fda331c0b280eb086201d4095c5d904de01344fc8039048e08bc0cf8bcf19da08a43f0829881d7157c62a834f06b60d8467b8cf909be0f4c2798754815700040238c0d012a3404227847f19fe31543dd888f1b3210bc0a88cf719f20d3c66384df07a61d4204ac44f011614dc0bd8293096a) (ReplayFast.packedGroup 6 0x2c00a8c7900823154077800d19f611d40b280830ecd010627c8040802b003467d800b08ea05940418c550df22e4401e8015195a05e472e8087000209bc06a84850077340c00cc28319e900565c88c55001a33ec3d4800a801f003c00a8cad010e00640bc8159001a33ec005847502ca3154000805d007a01c436d86e10ec61dbc013872904de061c06a84850902340c67c8355161a31cc2a38619084100660058c5518f21be45c8803d00e21b6c0f88040802b002c0068cfb18aa149c4f48158802300f47778070801f31540a1814b0c4e3032005c00d19f63404005847308d633e467e800f161633da007cd01001e003467d800b08e633e42358cfd08ee340c26a8cff18aa00545c8803d00e21b8439486dd0e561b6c39d80b508d2000426f8353070a10e421f8415082630344f48085195a05ec3ed80d5002233b414c8cf102863e946748cd8802b003467d800b08e633e42358cfd08ee340c1f981f48027315467f84df001a33ec63c80ef17e6014c606400b801e34040058013003233f2009c0131a06003c67f800b09662e440a380131a06003c67f800b079e0f4c0fa8cf88017004c6818cf502c6003c67f8d01001a33ec0418c550002002c5c8803d00e22c9c36e86e104ea09ec374872919e21f6c00a81dd02f630342b18cad04b633f40a2873512ea33da005ccf5001600ec13a80768017003c67f8d01001a33ec62a805f0016018c63c8cf900fa33f40278cf709be10ec02b407d80c633e467f8c5516160fcc7718cf717e2137c40b403b9a02004c681849119ea058c0068cfb0106315400086f50df61e5437486d70e4600546068085009a00ec0a18145014e32b4123817b01aa0a247508cf08077058c0068cfb01061e543918e8500ed00560b18c55029601444268e85030a091c67883370419004e67a81631a02003467d808318aa1844141801519ee01f46068043029601440098b27161633e4031835517ae3d341e487231d0a33c2009c01519ee003c67f8d01079e00ec5c883db002500ee03e8c0d00a231540a5801519ee33d414181631a02003467d8083161633e403186f50dd2084401d884c80fb005467b800f1a02000403e83cf003233f424180f280fb33d41418163001a33ec0418c5500fa2e4402e803d1cd901f600a8cf719ea0a0c0078cff1a0200040278cf900c601f467e848308ae0ffc25c407d82c6003467d80830002158c6248e030f02019e0a181291e8d013e1f68eec802b33d41418163001e33fc0068cfb010631541b684df00522e4400a805f0016018c63c8cf9009e015c21d8cfd09e20fcc40b4057801a33ec1a98c5500960e143ab875d0ede1c1420e810b0a4a050c0a28c371959013e1b6804e80a710fc6344015801a33ec041800f19fe33d40b1828300522e441b6801507a633e4027c3cf19ea003c67f8d0102fe085c2788cf1068a3bdc19c85c305bd00560078cff19ea003467d808302c60a0c0148b9106a6315426f804b1c4e1bd47a687030eb638bc3918385087210fc606804d0c9627e40a182471d0a3b4c67880151fa2084c676402980ba0f846f68a1e803333fc1e783dd07ae33dc009ceed19f1003e680800f002600640148051009e1fa2014cd010906004c000811b097d0066680801318aa000400c8029172200f403886dd0dd2014c24184b90872115c183405398aa34040148b91007a01c437287810db61c5c38586df0032003467d800f19f211cc031808319fa0144606805500ae31e40778161021e1e54029817b195a33d41968ea880af340400c8051181a015467e800f19f231540148b91007a01c436d86e50f021b7c0be82cb00a702140068cfb08e60d543b183bd00c6020c000879504de144406a8cf10922340c20d861719da01f4254405198aa052c00b40298002019c00cc0290906003467d800f19f211cc1aa801319ee0064392870d18aa018c041800105961bd4137805118f203bc0878053010a03540bd8cf5195a0ca471d4053800200a4241800d0026200425c405182fa210a014c00d19f6003c67c847306aa004c67b80190ef600a41de8063010633f421d8b3909b218d42cd8c550096003467d826f0c2e340c24886330bb2047c2c48bee809f2fcc60640298026003467d800f19f20d543b280198e563154025800d19f6000400c8cfd090612e421c829080331cac21d8290802710042038cf7079e003467d800f19f20d542398cfd087610345c88a2118de1b6c37286df0b361d8c3b787810c36107c0fe85250c6a184c68186b50d6612440ae80d8801f0fd477b85c3091a0f141b187f709de146a006cc55001e00346638013181a052c00b8f27002630340068cc718aa052c00b801919ee012c00783250872013c5c887ab1e31004e0098cf9036a003a009c00d198e004c2278cfd0872315400c8cf7005232b403f80f102be05140288053000209bc67a828304f609d46818cf10bda096c0e5823e80a70034014815480a30f44236835100c6012c3ca8e271c0a1bfc3ab8e2302120e1c14f8136805300a4009844f19fa006467b83d108da0034663843918aa340402b81650ac2061c25381450efa32b47118209124d004e0068cc7003233dc62a800100a233f402980d108d21224680805702ca15840c38143028a192c0548cad1722008451080130275014e040805119fa0034663800f18aa)))) (q (q (ReplayFast.packedGroup 6 0x11cc51086db0dca31bc3b787811372186c59c80118c2614942aa8d02801f000420388808017315463c80ef001a33ec67c8473000a331c0008b5b0872002c67e800f19ee10fc606808500221eac0238d0109060c4425e82c50545004662a80ef001a33ec2398005198e013432580451b62050c6568cff02ce0f4c27b8ed301ca1bfa007cc79001633f421c8cf90002003c606801117220ffc4408d0102de0014663801117221e2c67f84f707fe3154077800d19f611cc0318083000226fc3b3870f042e005467884bb10d212146814011801a33ec00880b319fd004662a80ef001a33ec239808300020fec25b8881061e34040b780150ecd003e63c800b19fa10e40068cfb19f211cc0028cc718aa2d6c3138151195a059c0078b91007a004467f83fb012100461ed84f700e2039436d400f87fe2fca005c439001a33ec0028cc7000210f421d8c0d19ee01540f28fd9008a050c656816718aa03bc67c8005198e003467d800b0e1a1c3c38c8241024e09bc2938d0102ee0dd42488d0304ee09f4678825b19d9002e0b3849518aa003467d8cf908e6018c0028cc7010626fc27b8cff0f162e443f4803d00e2054c36d40058002002c0b2800f19fa01442b08c0d002633dc00c84391e8e050c0c38727000a003c0288c0d002633dc00c843900aa00441ac81e3075500660078051181a004400c805d00ad0066005800f19fa15840068cfb08ea05940418c550032389c70186d90e1e050c0a28cad000a003c0288c0d002633dc02a8cfd001a002c2a28c5506b2009c63c8b13008233fc6818f490c6e03446788f2b06861a72013c001001e0144606801319ee01540538c3704623cd200cc01319ee004400c8c79004e00141c0803a800b00440078051181a33e40028bf30fd100160068cfb06aa1b7c711800f19fa3154660800513562e42013c00f00a230340098cf700aa02140058cfd0ac205942a2800d19f6315400087270efa061c0c58da90286051414a80a7195a33c412d826101ee30dc15f8c230a7500660078051181a004c67b800b19fa15840b2802719e2006468180410e1e1c9c0c3818b02860d0c13d833a80833154077801319ee0044020800a804f3154077801319ee0044005800f19fa15840068cfb08ea059404182db1a06009c255877d0e1e0106035838119f1009e62a80ef002633dc005800f19fa15840b28295031601cc3938cf90e1e01aa009c011001e0144606800b19fa15840068cfb039e015a008c00b001e33f42b0800d19f611d462a83cf004e33e40088cf700960d4c21d81cf094e2e443be83f70eb62a1467f4011804e33e41e7800f00a230340058cfd0ac2059462a800107da2e4400880e30025009e1e7800f00a230340058cfd0ac205940068cfb00020d540208cf7004e33fc2798cc10ed2388c394877d00ce3b82020c00d19f60d54005800f19fa158423a843b039e129c5c8877d000a388c6604027879e003c0288c0d001633f42b081650002100c07087270efa019c0c3401382863d1a007c00b02ca003467d8c55001e33dc02580410026009c1e7840907de2e4467c80710dbe0902013c0130082003c67b800b02ca003467d8c5500d201f40278c0d087e20d402986eb0dce1ba42a3870f004e01b4511805d19f231e45c8848102f20742027c013001e013c67c807f0e5e1eaa027c04f09b601dc009407f808231540078cf70096002c0b2800d19f6090471186df00fd01f602784db002601040068cfb001e33dc1a98c550096002c23a816500fa303403b8cf9048201b471186df0ee210741bb807f80e22c340028b9080ef00045ad807680fb0d4c21f88351382107203bcee3004a120403b845905da3e0203bc6ad097e1b1c28d406d8082003467d800b08ea059404180630de901a6027800d19f6003c67b83530016315465685270e661c843bb872d087e0ddc60689e900af2fcc5c84053887e0ba2027c0130082003467d800f19ee0d4c62a804b001611d40b280830002046c25b84bf0872120467c80631c4e1bd43ad86e9070a20d43d5872f181900a62df851a802701040068cfb001e33dc005847502ca020c62a8b5b19fe00a45c8804f195a015c0098053072a0f4c67c8edb1b1d015e0068cfb0106003c67b800b08ea059402080291722315426f8353079e0fcc3a88cf880a705e42a2800d16b613cc7d18cf909023b8c1e583631f4e14ec163404f81e205142938ed31dfa1cca020c04f1722002c02080530002001467c8ecd1dc5001600584f30412001467f405387e6102467c84f319fd013e020800b009e0fc467c84f3016d013e036800f009e015c3d5404f801e01b40298cf7001600040278cf909023b8c25c85df0a39013e62a804b00e21b6c137800d19f611d40008c6f03e2166c63c851119e2013c03b84850c9201a408f40779a06185c00a8906809f003467d8179165a032a020cc55001e33dc025800d19f601045c8804f00ae33e43d586f680af12041e58cf50b520a0c6814053972233dc62a8cff09be0f8427888f8809f31540078cf70096003467d800b08ea0f3c03886db0dc21d8c3ac8f0119f20fbc67f855f1f6101062888076802b193c3228122801f002c62a801518f201045118dbf0dc2003c0378b90801f005463c800b0082013c00783cf001a33ec000821f181a115c4ba84b709720aa42428122809f) (q (ReplayFast.packedGroup 6 0x323c260407580ea017602e869e80eb01942f081810fa500e633784d3099e134403a8287013e00e203ec6391026159203bce4111c901d601b86010b0e08cc2f98b530bed01ce720800a80e32ccc621406d9c82012a035c0bf1cb101a60058e490095019e22a84b680bf1fbc4a6405d80ba0af40f0405d82660cd202bc1ed1c6d014e0f68b6280a3225445581831169013e0a088e88097012c470404d8a0a0bd2025c0470baa012c47180470d821a3401d82f50a0a237a013c601004d012e2e8804680933414005404791ca365446f4045801e1482020c30100ca175401f403b905a070201ac35d08c900764fe801c80530ae40eb402790120de42b682ba804335cc1718e068037070c68f401980ca0c2a008c5d9127600546bb400f8ba60bac28c800f09fa004421385651285003e28c800f072e0bac4a1893109fa3ddc190893a802f14641758931099a00444a1895109fa1ee448b83970bfe132a008c2eb0a3225444a185451262151c49d8011129e3d8420887c5129a16ec3488949195e1afa008cf610822133c7b389171a621e5a007c2eb0a3225444a184fd0cf622a400789490022133c00b85451ec2104400c801b129e18047b38dc5122e29d447a401b9be618443098c7b1299006615b88bd11523d8420889511286383448b401780220bac28c84fd1286159415b842680230bac28c893b05d614644548943126213342a3884111ca13f461488f50a5615942088495084e39441cb811d08ba3a7c2ff8a02801f0bac28c894312a224c427e800f127613342a387b9122e14ac0088564801f0e6c7bb400d80ca002e00688cb0016003c360868d118a2a5417a400d8d2e003200ac1ad129d001e5998006802707541214011892a10446e8400f8ba22322006c8c31b2a232a005c5d5117d001605280bb04d5000e00587fd000a2c5c032800313c5002e2e187fc800b173458a4003909e1fbc6f38b190cee070c4ce85890d8217545568d8905b10006000800301d231540028cff09be002c5c8800d19f6000c000803d079e035c1f88cfc800b00041fa80028003004c0088cfd0006003c1e283630796001467b800b172200041f08cff097e13bc014401398aa002c5c8803d00e2003467d8013000a33dc1a98c5500162e4401e86dd0e560a42009c01119fa000c00084391dbd00460068cfb000a33dc1a9800b17220f7c21d83b7197d003e0028cf700162e44001800d19f612042468cfd1a020f7c51081cf072a1b6c2a381f2800b000c1ac83c5093615e40028cc716b6003c04c874707221692007c00307ce33f4001848d1a0231e40b7800b1722340c02e800d19f6020c00786df0e8a33d2007c00b06322e42005c00300160fb400085e88017000c1fc8c5519ee002c67e800f19fe137c1ee88f909e2003e0058003000a331c0068c5500020fdc3c58bf3181a097c22f8065002e23040a18149020a32b44858173181610b2005c003000a331c0008b5b07e6002c3c58bf300e9002e00183e700060fcc2408005198e002c63c81751dfd002e67f8cf700060fcc2408005198e2d6c1088cd900163b74606400b98aa03bc02f800d19f60d4c0258005198e020c007801b0d9e1b5c386800a801f003467d8353087e315426f804b00220e240778005198e06fc08686ff001e1c1a008cc55000a331c3af8757001f1b5c385800b962634040888eac80070014663800302ea002c24b811880170014663800302ea00040cd400399f20014663800118f2000c00584f909ee340467f8d970286003c2068bf2801f0014663878b00022d6c6068075002d002e001800b18aa31e40068cfb19f200146638011161a003c38687710dd2277429280131a02149c65680150286009a00ac005198e05cc1e78e990275004e67c800d19f60d542398c79001600441e0800f0e1a1dc420f857513ba149438987370dd21c640028cc7000205dc00987db19da006400a8cf5007632b409d8b83004200d434e403b866e184475786890b4500660a1803b003232b201dc143000a331c62a802782a23034021809280330014663817700021f6c6768c5501de3c1467a401399f2003467d835508e631e400580110782003c3868771083e15d44ee87130e6e2c340018c5501de018c0418d030c3216741088cd900921b3c0d280130a5232b200ac005198e05dc00081988027018c0068cfb01063154077835500921b3c0028cc702ee1dc44ee8525079e000467a816d0026066462a80491bee1ba40028cc7028605440848c0d037a025a009c33706660c345ab89f2801f31e40078c54802331543b48dbf001f36e467a400399f2003467d8c55172200f400186f7000631545c8800b18f203bc0068cfb19f20d542398005198e020c1e787e907b633fc0588d03001e34040b7806b0e1a1c543b8876d083e0f0430c8766801f00146638b5b0f65000e0098b91001631e40068cfb19f211cc0028cc709f213dc6808cff00060f3c3f483b91d5a36b431a8525016200544ee8d0303d21dd2001c005198e05dc62a803d001a33ec67c835508e6000c67e80710db61b943b1876f0f0231cc4ee841f002212a2001ccf9000a331c0068cfb1b5a003c292845713ba000c606401398aa2e4401e800b18f203bc0068cfb19f211cc0028cc719ee1eac0238d01002633f46d6852513ba3b0c3b94013800a331c0bb800d19f6) (ReplayFast.packedGroup 6 0x2544a44007800a23d40038925002606ec155801912920a947518265122e109c04684488033001447a81c5000d004e0038013000a071447a4013800a23d40038949054a00244a7892500ca002c3d2891705ae1ef459940078012253c032800b117a001c00c8221049a004a00cc009129e019400c84610bc615d404a401980ca002c00c806c80373d444a44007917a00244a780070376006c1108254803706ec00cc00900ca002c009c02b16660b5a003c065001622f4004894f000a23d4003802b0442004c1d882731291004e4928943000a23d448b8f5512a2180c2238948800f22f400480651666001c00c8013011e02bc3ef80c1004a10c4628824918bd004e0328b33000a23d400d8453002631c4230401980ca001c45e80190036114c22882550012253c0328b8108c1006e0328b3318a211842e78523019a31aa00cc0651666002404780af017e03040118025047e10c462d4017917a25240048049129d00563e3804a8027019416b800a8013001447a8009129219e42fe8dc48013001447a86c5044a004c46d894d00ca002c00488a91bae22f43008065001600545c98924802b001464888f48027001447a8065001634ec4a68dd705fe22f2004c00511ea1f5433080650b12002423083a5000a200c47a40098012001447a87d500261a441a44013800a23d43628601110e24942c487d5129a20dc0c789168013001447a86c50b121f5400488bd0c02221c492818f122e0dfc3f3805e8013236c0328cf300150016009894f0012252400a8085071e004c0048005127622a44a18085013202244388c29126100260048044802b00244a880930026253c45e806500910026009894f00ca002c0048949002e005445e8461052e006c35e88a90056011a00bc0090026021200ac01500ca004c4a780091292005c5998089105e0db457b401780122524009838f129d0056004894900ca002c009894f0c1a01a441d88db04ae253434a81f705ed0026032800b0032005400488a9002e0b5c0dd860b029e250a00bc009003a2cca00ac013129e001400a8016803322f4009894f0b7a0dcc4a640178f8a0252009c027129a006448b8065000a24ec0148021008e1f5400989490bae3e5c3f78837037611841b68925002e0b5401c84ea8027006448b802912a2008402380130b9e22f41b7803a804f01f400c802912a201940058589122e1714427803b004e1182014c5c1129a00840238019122e00a4009894910f601ca014c5cb117a01940058dd71291008600c891700422524038894d005221ec4a880738ba62422038c0650016008400280191c82118430081bb19ca236c0fb8c6d1b322da2014c635000a006448b8021129224ec4a687ef10f620dc1b68909124a005c27840218032245c2bd85fd00e206ec089836d0b96254415d81b2803300a4454802112a200640258005127601940058337128611340808925011221c45bb803a80530cdc01480a500e606ec0ec82f880e70064025807180ca01ca014c0190096019400580970032012c0028065001615ec0148e410376044c17d836d0b0500a62bd806500163fa451440218b96006402580650016189401084c7012d008601080650016012c15a800512760c54454402190ee1fd200cc065066e01c401089510b9600a411a80a108c20d343f9801916b100a6032807100422544693894908c227b41d240218bfe001449d8021124a00a418f831b023a19c420b8f4e8053001403880650faa087411a88bd052e09440dd8461022609a41c9823a804300a4010894880530194005858900ee22f4230829709623e5c2c8821d0052253203bc071046a09ac17e81bb00ca002c3ea81c90b1501c6032800b0faa22a4038892500ee25440418949003622f403f8884810701dc4a88071124a00862bd82e1145222f40dd802080fb16f44a4407780e2249433d80650016028c2e5894908c2213a038c8a900ca002c03889491a3622f41588fee80e30194005810505b901162e58950800b0cdc032800b128601f40238071000a249423e8045013a147c03b404580e2001423e892500fa011c032800b013622a47f7865d171d001603880051292133c0228d1c80e3250c48b807d008e00144a48065066e0e7404182c3003201c409a847d0b9605542338950810724944a1833700ca002c23e851f00ee01f4358804680fb0e74032800b1c9201d4186800512921494032800b0f9e24945998103020a041c03e8009117a11f404183270122253c1108e471c82049c0de871b0b9e24c4368803b06e23732048c009117a106414086111c0e2542041c8bd00ca002c15a83370626190c140894e80fb00144a4807d117a172c4a884271af901f618680051292250c42b86c312a2109c04887f50d2611f403e40059286001448b839d0105001615b894300ca002c19b8925000a253c2c7893108fa147c4a684c50ade1a1c7498047013a01de454819716dd00162c480650016176404c809b009601dc0dd800508c1026e032800b1c2200ac11188da8133019419b88a9089a2ccc038814d00d2388400c409788c2390204ac5bd1299024e2e5894881230194005833d124a019400582b51fde22a2038c197089a01c2044c00f1f1902164a1891712920214041c083124902164a1894f126201147bd80108107219c498408188b6056a03fc6730bbe))) (q (q (ReplayFast.packedGroup 6 0x2454840b780122a2a05ac009033502be004819680c70024477406180122262029c00911e5012600488ec8087002447840418012233200bc6a50049000601285d5004a369428e8009004a318c01380ab1a7e00040248bf300a63074666814b02b6005a000c027015634fc27e8001008202745bf893e80832dfc49440018012009c0558d3f199a00040a181eb013a0c0a000c0011746318c01e84db008232f407887008083136c0008ba318c600f440680cb190d005e00481eb013a2292000c025004e02ac69f806318c6076c5f98211042e1e2c60e85cd040e33846918ccd0086010400083b5022e068403086eb190e02bc07780168157217c012406d81a20304069848300d902962bc8682811b009442f809d011902666d28024812f0c04012407d85ce2fec0558b6a80cf13f405a40598136025c02c403b8d12184c2ba809d0b4100b602287ee801300942ea802500121792010c5470d0e027427d4009804a0c2403e8009005a00840c680551a42036c1a24021804a002403e802d0d922ffc2b98263051d002601286c9001215cc0108f948013009403e8dcf00121464042806717fd0026004803b004a174445d403b804a00242e1802500fa0db46e7851909fa22e445888b5013a028c01d4009813200240124099804a1744012807d01320e7c6e785190326002c2e1836d016e03540128dcf0a3200b403e819300160e7c350857909d21f3402680a51146229444f88a1038602740518ce6814b00946e7804b00fa0e7c28c8193001615e43e3893d12562514051809d0149035668b8946816f009403e8dcf0f160e7c2e184e9005a1b2435081ed00ba013473e821a813300940108099004a01f40168dcf0a321a343e680110b9a3082052cc67184e052c6694099804a373c28c819300fa02642e6836a813300946e785190326002c03e85c30af200b401285d10b9a0d2c21188a3114a227c0e1809d19cd02062e6802480fb00946e7807d042e1a94456407d804a170c6e786a10d4a00b428c807d0ba217340408bcb01321f3463a804b0c220224453892f0a1e02462738940810300942e18dcf0d4a1464048406d8de601ea02cceb5096d00b60128dcf0d4a146401681db0e9900b601286c91b9e1a9442d85d1110e020428c802d014a12dc25f845900da00ac069822d068e0804105805880ef02dc03b40a5804a373c28c80810d4a170c048c121009100b601285c31b9e1a940408519005e007c0168031018e0ab47f58be718560b02044c091127e24a404e893d0ade0222040c02517fe00946e786a10d4a30c440e827f02b6020416640a181aa02845d680a51ab5028605080ab175d03566aa8bab014e354a05bc1b7015602da00ec01d0d7503366b58d6f014e2f02065c0ef0e0103165af804509c102ee04d8462816702cc0db80a9016f350c65d85271a79007600e85b2816702cc6a3409381260d0205ac0451b9902ce6a68527197902c603f84ec8133120c2d9407b80fe01ea04bc62f0132025c5c6403b87ca00ea057c3b3007502b61eb803a81570f5401d40a987b200ea053c3db007502961f0803a8147129401d40a187a600ea04fc3e3007502761dc803a800f150c003409b8852001a04cc42b000d025e2ab8006812b021414d40938b120b92048c5c70075023e0cb881f108a3132046cccb0d4a3352044c6870b41017602e81f8810b17440124083893e00ea03fc4cf000d01f67bb800680f714ec003407993e2390203bcd391a66149c65c40758662103c01d4073916e1fbc45c40718932228a014c029051901b60148eb880d300a4439405f80520d7a02ec0290361001602e85d5000901360148d2d05dd0126271803a808f128401d404586fa00ea01ccf83007500ae0148d88801301942e6880f0732006a003c05d000a001c00440298cee001433d819080431a3417983091ab200842e185d1061200a403d874c80530da4403828b018a18ca010c021004f170c012402180420c24012c05d0009008602e80050d1a1b142ea81ff0042047c3e681ed1b9e174433b80650f1e147401284e31a9e2d54330827f1a9207e41b5821a804b2dec06f80791a5e0cbc15340218b9a01742e785cb0a4212dc1c688711a95007635d84910d71006e2ea8301007d006600c805d1505006600e869300362a0436085d514ce20cc27e8018803b009c53e801d150600940108a7f00ca140c4e58dd7130500960108a7f004e29f40128a6710f629da013c01d0b9a2a0a010c5c3004100962ea8021950600765f689fe8037170453f85d11bce2a0a00cc2f50005005e03a86d080270e84159401182f6304a003c5d1000d00262e68934800f24e400486c10d1a001c0088003009a2c1a008c00712661b04346850b05e9002600486c1000e15cc487887b0b8624da004c00d1166070c2e185b8800f074c49d85d510590016003839d0012253c4a18005002224c2002c00511ea09cc032800511ea001c33d852f002d001e032800716660c5a003c0130012253c0158221009601940058007082224944a18e47023a006449d8527133601940058009129e004c015804b0442250c72380070822047400c893b0a4e11f42b340198a7e11f44104013800a23d413683c3000e10447ce817f044e12544a1847d0ad5001e003821d0012253c00989510b96006a009c007043a00244a78f51191a) (ReplayFast.packedGroup 5 0xeac0588055003a03a40088029140a01c2017c08501ae0364275807500fe07ec00e400184320002010c20f0001005e00b8000803f0854000401b840a0002006c0970001001e000801700e900060028081000e0004032801a800f00840428099010e007c018808b0172031c25f8081006a0eb41cc800d078a001a010c02f0042021c018808b018e0e640ed807b078a01da017c00100ca020401f400f928e01a400a400d800201940ed803e800f02cc003400181ca0204002808500ca00340078001096e0364015800b11a624ac67988b0801f021430f800f0146011c5928a3315e633cc07589a2801f02145948a39165e020c00740218a3a0262007caf519e603ac4d3400d81b2035c0428005001a009c04c84fd0a3a003c010808d01e6015c07480e306ea0a6c00e85ff0175008600280990a3a0214007843909b60084032800b001a027401380ab190a03640b08c6101de31a460c8bf3173e00f403786db0dba1c2c6fb810f0216050c64a8cf300560142006c0050042009c006892d11b20364042802f001e24fc4a580a31afa00ac45c402f81b202140178b3b168a028c00084b701d603d44d8402f806601140018b1d007200ba019c09909fa33cc6e6802f80062c744cf80a3000200ac25b402181a601040138043000a02140328021001e0124005805300c6028c000805b000a021406c80d7004e01fc036805d009e00ac0264021810a026427e8019005e02dc0658021014600046e6836d006600ec06a4033810a12dc06c85ff00b100be0338098801f026400784b706960002014c0c917f602b42114023806e008c0178029098200cc0d4831a806700a401380bf01ae036404c8095040a0b22014c02901b2036a014c0c1006e009c1e380230102021401483ab096e01d2014c081010a018405e80bf004e00cc017802301ae036400e802b005101860608037004e0f1c61f8075011e030401b8027078e01d406e80bd0142026c019813900fa012c44b832300c1027e066809f177a02b45e1409f813e02a46b6409b81ce037c06080bd017e00dc019802f004603dc1e2802700ea020404283ab01ae0364057802b00d20074014c29b00fe17fc6b0809b005103de07380df018200dc0408c3f078a01d2047c08f097e0374615815a811f121424180e0809f12fc5dd86a28013002402740258012023a00dc01b004903d641580248023004401240f3801227d202bc00900ae0092028c00900a103c607f802481db1f6401240eb8a060092074c1ed004903965f0802481c7002444940e19a26009206dc83300490366360802481af1a3401240d580122a3a069c00911d5006600480188197)) (q (ReplayFast.packedGroup 4 0xc0078021003e021400280170102002c4918947008a34245ae88bb114e0be41a580088007003c010801f010a001400b80030102018c000800b01020094040800d11ae0044051800901d603c400388b680130004040801280070004040802d0032000c0518d7d0ad6002445782f900270e9c25b80931ac90046040893c801f00040028442800f01e40254001800a000400b8081010a009c05280130172031c25f800f16aa001a007c0130172003c06c80690021004e000801709e213b400a80230026005c05880c1017a16cc04284b70002005c01380a5013e0d2c0488a1d01c1005600b84ed09a219cc2788081001e03640088069063a0eac0968055016a056a008c01709da134c05880150022320a00ac017000202bc278836d004e0294042808101b20054015818d00e22dac5fd80a701910056057836d069612dc7a3842300e1003e04080650016009c00280ab002e0004014801d00ea0db40148021003e006c17c800f002a01ca007c005010a00a400f802100360be445b80ed0c220364044800e803b021406b80d900d60c1200dc029000a008400d8017010a035c06c80b109e213b400e83a10cde19cc06180cf017a03445e582b3037203b431985e70f7e08cc5d84029801a035c06c8005010a000400b80ab00ca12dc017836d00be) (ReplayFast.packedGroup 0 0x140328081004e000c0008003128a000c0628d628003000449040038002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26463 : (runProg 6 (evenMask 217) (s26463,get4 s26463 0) p26463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h46 h54 h58 h61 h64 h74 h76 h84 h94 h95 h107 h110 h112 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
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
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s26463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4332,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5434 u107 107),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u116 Z1858 116),Z6934,(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4687,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5614,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2010 71),Z7241,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z3020 57)⟩,⟨⟨Z446,(R (R Z4843 u12 12) u76 76),Z446,Z446⟩,⟨(R u84 Z1429 84),Z5745,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2244,(R Z7594 u28 28),Z2244,Z2244⟩,Z3413⟩,⟨⟨Z761,Z5235,Z761,Z761⟩,⟨Z1730,Z6759,Z1730,Z1730⟩,(R u121 Z2544 121),Z3696⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4485 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1032,Z5459,Z1032,Z1032⟩,⟨Z1897,(R Z7002 u95 95),Z1897,Z1897⟩,(R Z2851 u63 63)⟩,⟨⟨Z291,(R (R (R Z4744 u12 12) u76 76) u112 112),Z291,Z291⟩,⟨(R u84 Z1209 84),Z5658,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2042,Z7300,Z2042,Z2042⟩,(R u116 Z3105 116)⟩,⟨⟨Z615,(R (R Z4863 u12 12) u76 76),Z615,Z615⟩,⟨(R (R Z1498 u94 94) u125 125),Z5786,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7689 u28 28),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3449⟩,⟨⟨(R u1 Z814 1),Z5275,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1756,(R Z6842 u28 28),Z1756,Z1756⟩,(R (R Z2634 u52 52) u179 179),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4556 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1073,(R Z5492 u112 112),Z1073,Z1073⟩,⟨Z1937,(R Z7070 u74 74),Z1937,Z1937⟩,Z2908⟩,⟨⟨(R u71 Z322 71),(R (R Z4788 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),(R Z5676 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2082 u112 112),Z7370,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z651,(R (R (R Z4886 u12 12) u76 76) u112 112),Z651,Z651⟩,⟨Z1649,(R Z5848 u112 112),Z1649,Z1649⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7750 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3522⟩,⟨⟨Z881,(R Z5320 u112 112),Z881,Z881⟩,⟨Z1791,Z6875,Z1791,Z1791⟩,(R u116 (R u84 Z2699 84) 116),(R (R Z4020 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1114,Z5540,Z1114,Z1114⟩,⟨Z1973,(R (R Z7130 u28 28) u74 74),Z1973,Z1973⟩,(R u121 Z2949 121)⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4819 u12 12) u76 76) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z5695,Z1341,Z1341⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7526 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3355⟩,⟨⟨(R u7 Z710 7),Z4996,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),(R Z6554 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z7799,Z2463,Z2463⟩,Z3641⟩,⟨⟨Z910,(R Z5373 u107 107),Z910,Z910⟩,⟨Z1833,(R Z6897 u74 74),Z1833,Z1833⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4211⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4344 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),Z5444,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1862,Z6941,Z1862,Z1862⟩,(R u126 Z2815 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4703,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5630,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2018 71),(R Z7253 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z461 u12 12),(R (R Z4847 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u84 Z1438 84),(R (R Z5754 u107 107) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2250,Z7612,Z2250,Z2250⟩,Z3420⟩,⟨⟨(R Z782 u8 8),(R Z5249 u107 107),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1737,Z6772,Z1737,Z1737⟩,Z2560,Z3732⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,Z5467,Z1046,Z1046⟩,⟨Z1905,Z7018,Z1905,Z1905⟩,(R u127 Z2856 127)⟩,⟨⟨Z295,(R (R Z4749 u12 12) u76 76),Z295,Z295⟩,⟨(R u84 Z1221 84),(R Z5663 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2053 u8 8),Z7309,(R Z2053 u8 8),(R Z2053 u8 8)⟩,(R u126 Z3200 126)⟩,⟨⟨Z623,(R (R (R (R Z4869 u12 12) u76 76) u107 107) u112 112),Z623,Z623⟩,⟨Z1558,(R (R Z5799 u107 107) u112 112),Z1558,Z1558⟩,⟨Z2313,Z7723,Z2313,Z2313⟩,Z3472⟩,⟨⟨(R u65 Z843 65),(R Z5283 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1760,(R Z6847 u28 28),Z1760,Z1760⟩,(R u116 Z2645 116),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4571,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1077,Z5509,Z1077,Z1077⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7075 u74 74),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z2914⟩,⟨⟨(R u71 Z327 71),(R (R Z4796 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1279 121),Z5681,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2091 57),Z7416,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3303 126)⟩,⟨⟨Z657,(R (R Z4892 u12 12) u76 76),Z657,Z657⟩,⟨(R (R Z1655 u94 94) u95 95),Z5858,(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2405,(R Z7755 u28 28),Z2405,Z2405⟩,Z3547⟩,⟨⟨(R u84 Z891 84),Z5340,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1815 u107 107),(R Z6885 u74 74),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u116 Z2704 116),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4644,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1126 u94 94),(R Z5589 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1977,(R Z7154 u74 74),Z1977,Z1977⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z4828 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,Z5702,Z1361,Z1361⟩,⟨Z2164,Z7548,Z2164,Z2164⟩,Z3373⟩,⟨⟨(R u7 Z719 7),Z5019,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),(R Z6713 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7823,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3647⟩,⟨⟨(R Z940 u20 20),(R Z5387 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1846,Z6910,Z1846,Z1846⟩,Z2757,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4462,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5448,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1871,Z6971,Z1871,Z1871⟩,Z2825⟩,⟨⟨(R Z268 u8 8),Z4722,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1182,Z5640,Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z7273,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4852 u12 12) u76 76) u112 112),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1464,Z5762,Z1464,Z1464⟩,⟨Z2259,(R Z7633 u28 28),Z2259,Z2259⟩,Z3427⟩,⟨⟨Z798,Z5253,Z798,Z798⟩,⟨Z1743,(R Z6808 u28 28),Z1743,Z1743⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4516,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R Z5473 u107 107),Z1054,Z1054⟩,⟨Z1920,(R (R Z7044 u74 74) u95 95),Z1920,Z1920⟩,(R u127 Z2866 127)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4775 u12 12) u76 76) u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1235,Z5667,Z1235,Z1235⟩,⟨Z2068,Z7332,Z2068,Z2068⟩,(R u127 Z3243 127)⟩,⟨⟨Z631,(R (R (R Z4874 u12 12) u76 76) u107 107),Z631,Z631⟩,⟨Z1574,(R Z5805 u107 107),Z1574,Z1574⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7741 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3500⟩,⟨⟨(R u65 Z851 65),Z5298,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1764,Z6856,Z1764,Z1764⟩,Z2655,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4583,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5523 u107 107),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1957,(R Z7089 u74 74),Z1957,Z1957⟩,Z2928⟩,⟨⟨(R u71 Z331 71),(R (R Z4803 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1296,Z5685,Z1296,Z1296⟩,⟨(R u121 Z2117 121),(R Z7454 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3321⟩,⟨⟨Z680,(R (R Z4901 u12 12) u76 76),Z680,Z680⟩,⟨(R u1 Z1663 1),Z6014,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2425 u63 63),(R Z7765 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3610⟩,⟨⟨(R u84 Z901 84),(R Z5354 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R Z6889 u74 74),Z1819,Z1819⟩,(R u116 (R u84 Z2710 84) 116),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R Z4659 u112 112),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u7 Z1132 7),Z5594,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1987 7),Z7181,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4833 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1389 u95 95),Z5715,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z7578 u28 28),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3380⟩,⟨⟨(R u7 Z725 7),Z5196,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1714,(R Z6732 u74 74),Z1714,Z1714⟩,(R u57 Z2512 57),Z3663⟩,⟨⟨(R u84 Z945 84),(R Z5399 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1850 116),Z6920,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2766 u125 125),Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4475,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5452,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1885,(R Z6994 u28 28),Z1885,Z1885⟩,Z2838⟩,⟨⟨Z287,(R (R Z4738 u12 12) u76 76),Z287,Z287⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5654 u107 107),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2035,Z7293,Z2035,Z2035⟩,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R Z4859 u12 12) u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1490,(R Z5772 u112 112),Z1490,Z1490⟩,⟨Z2282,(R Z7648 u28 28),Z2282,Z2282⟩,Z3443⟩,⟨⟨(R Z808 u112 112),Z5266,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1750,Z6832,Z1750,Z1750⟩,Z2611,Z3824⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4539,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1064,(R Z5478 u107 107),Z1064,Z1064⟩,⟨Z1924,(R Z7060 u74 74),Z1924,Z1924⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z318 71),(R (R Z4779 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1248 57),(R Z5672 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2078 u112 112),(R Z7354 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨⟨Z646,(R (R Z4880 u12 12) u76 76),Z646,Z646⟩,⟨Z1614,Z5833,Z1614,Z1614⟩,⟨Z2339,(R Z7745 u28 28),Z2339,Z2339⟩,Z3506⟩,⟨⟨Z859,Z5316,Z859,Z859⟩,⟨Z1773,Z6864,Z1773,Z1773⟩,(R u116 Z2693 116),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4600 u107 107),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1103,Z5527,Z1103,Z1103⟩,⟨Z1966,(R (R Z7109 u74 74) u95 95),Z1966,Z1966⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z362 71),(R (R Z4808 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1336 u94 94),(R Z5690 u112 112),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2131 u107 107),(R Z7491 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3328⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4992,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R Z6362 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2443 127),(R Z7777 u95 95),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3633⟩,⟨⟨(R u84 Z905 84),Z5360,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,(R Z6893 u74 74),Z1825,Z1825⟩,Z2719,Z4098⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4675,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1141 7),Z5606,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1995 7),(R Z7217 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z4839 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1421,Z5730,Z1421,Z1421⟩,⟨Z2207,(R Z7590 u28 28),Z2207,Z2207⟩,Z3386⟩,⟨⟨(R u71 Z742 71),(R Z5213 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1724,(R Z6743 u74 74),Z1724,Z1724⟩,(R u57 Z2525 57),Z3689⟩,⟨⟨Z969,Z5413,Z969,Z969⟩,⟨(R u116 Z1854 116),Z6924,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R Z2771 u125 125),Z4299⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4336 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1004 84),Z5435,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1859,(R Z6937 u95 95),Z1859,Z1859⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4688,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5615,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2012 71),Z7244,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z3021 57)⟩,⟨⟨Z450,(R (R Z4844 u12 12) u76 76),Z450,Z450⟩,⟨(R u84 Z1431 84),Z5748,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2245,(R Z7596 u28 28),Z2245,Z2245⟩,Z3415⟩,⟨⟨Z774,Z5237,Z774,Z774⟩,⟨Z1731,Z6760,Z1731,Z1731⟩,(R u121 Z2547 121),Z3725⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4486 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1038,Z5461,Z1038,Z1038⟩,⟨Z1900,Z7011,Z1900,Z1900⟩,Z2852⟩,⟨⟨Z292,(R (R Z4745 u12 12) u76 76),Z292,Z292⟩,⟨(R u84 Z1215 84),Z5659,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2044,Z7302,Z2044,Z2044⟩,(R u116 Z3115 116)⟩,⟨⟨Z618,(R (R Z4865 u12 12) u76 76),Z618,Z618⟩,⟨Z1554,(R Z5790 u107 107),Z1554,Z1554⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z7692 u28 28),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3469⟩,⟨⟨(R u1 Z817 1),(R (R Z5278 u107 107) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1757,(R Z6843 u28 28),Z1757,Z1757⟩,(R (R Z2635 u52 52) u179 179),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4560,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1074,Z5494,Z1074,Z1074⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7072 u28 28) u74 74),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u116 Z2909 116)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4790 u12 12) u76 76) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1274 121),(R Z5677 u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2083,Z7377,Z2083,Z2083⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z652,(R (R (R Z4887 u12 12) u76 76) u112 112),Z652,Z652⟩,⟨Z1651,(R Z5850 u112 112),Z1651,Z1651⟩,⟨(R Z2347 u125 125),(R Z7751 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3524⟩,⟨⟨Z882,Z5323,Z882,Z882⟩,⟨Z1792,Z6878,Z1792,Z1792⟩,(R u116 (R u84 Z2701 84) 116),(R (R (R Z4022 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4636,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1118,Z5549,Z1118,Z1118⟩,⟨(R Z1974 u110 110),(R (R Z7132 u28 28) u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z4823 u12 12) u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1352,Z5696,Z1352,Z1352⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7527 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3357⟩,⟨⟨(R u7 Z713 7),Z5000,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z6602,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z7800,Z2472,Z2472⟩,Z3642⟩,⟨⟨Z915,(R Z5375 u112 112),Z915,Z915⟩,⟨Z1836,(R Z6898 u74 74),Z1836,Z1836⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4423,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5445 u107 107),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 Z1863 116),Z6942,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4704,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5632 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2019 71),Z7265,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z462 u12 12),(R (R Z4849 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1443 u76 76),(R Z5755 u107 107),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2253,Z7613,Z2253,Z2253⟩,Z3422⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z5250,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1738,(R Z6783 u28 28),Z1738,Z1738⟩,Z2570,Z3750⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1049,Z5468,Z1049,Z1049⟩,⟨Z1911,Z7019,Z1911,Z1911⟩,(R u127 Z2859 127)⟩,⟨⟨Z296,(R (R Z4771 u12 12) u76 76),Z296,Z296⟩,⟨Z1223,Z5664,Z1223,Z1223⟩,⟨(R Z2054 u8 8),Z7320,(R Z2054 u8 8),(R Z2054 u8 8)⟩,(R u126 Z3201 126)⟩,⟨⟨Z625,(R (R (R Z4870 u12 12) u76 76) u107 107),Z625,Z625⟩,⟨Z1559,(R (R Z5800 u107 107) u112 112),Z1559,Z1559⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z7734 u28 28) u95 95),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3489⟩,⟨⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1761,(R Z6848 u95 95),Z1761,Z1761⟩,(R u116 Z2647 116),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4576,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1079,Z5519,Z1079,Z1079⟩,⟨Z1951,(R Z7077 u74 74),Z1951,Z1951⟩,(R u116 Z2916 116)⟩,⟨⟨(R u71 Z328 71),(R (R Z4797 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1280 121),Z5682,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2093 57),(R Z7446 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3305 126)⟩,⟨⟨Z663,(R (R Z4895 u12 12) u76 76),Z663,Z663⟩,⟨(R (R Z1656 u94 94) u95 95),Z5860,(R (R Z1656 u94 94) u95 95),(R (R Z1656 u94 94) u95 95)⟩,⟨Z2406,(R Z7759 u28 28),Z2406,Z2406⟩,Z3548⟩,⟨⟨(R u84 Z892 84),Z5342,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1816 u107 107),(R Z6886 u74 74),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u116 (R u84 Z2705 84) 116),(R (R Z4036 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4651 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1127 u94 94),Z5590,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1981 7),(R Z7159 u74 74),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121)⟩,⟨⟨Z386,(R (R (R Z4829 u12 12) u76 76) u107 107),Z386,Z386⟩,⟨(R (R Z1364 u28 28) u155 155),Z5703,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R Z2183 u110 110),Z7557,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3375⟩,⟨⟨(R u7 Z720 7),(R (R Z5022 u107 107) u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z6715,Z1706,Z1706⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7824,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3649⟩,⟨⟨(R Z941 u20 20),(R Z5388 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u116 Z1847 116),Z6913,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2758,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4470,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1013 84),Z5449,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1873,(R Z6972 u28 28),Z1873,Z1873⟩,Z2826⟩,⟨⟨(R Z269 u8 8),Z4724,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1184,Z5641,Z1184,Z1184⟩,⟨Z2024,Z7274,Z2024,Z2024⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨Z519,(R (R Z4853 u12 12) u76 76),Z519,Z519⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5766,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2264 u12 12),(R Z7644 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3428⟩,⟨⟨(R Z805 u76 76),Z5254,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1744,Z6811,Z1744,Z1744⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4520 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1056,(R (R Z5474 u107 107) u112 112),Z1056,Z1056⟩,⟨Z1921,(R Z7054 u74 74),Z1921,Z1921⟩,Z2874⟩,⟨⟨(R u7 Z314 7),(R (R Z4776 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),Z5668,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2069,(R Z7333 u28 28),Z2069,Z2069⟩,(R u127 Z3245 127)⟩,⟨⟨Z632,(R (R (R Z4876 u12 12) u76 76) u112 112),Z632,Z632⟩,⟨(R Z1577 u63 63),(R Z5812 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2332,(R Z7742 u28 28),Z2332,Z2332⟩,Z3501⟩,⟨⟨(R u65 Z853 65),Z5301,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1768,Z6858,Z1768,Z1768⟩,Z2656,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4584,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5524,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1960,(R Z7095 u74 74),Z1960,Z1960⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5687 u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),Z7469,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3323⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4940,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u1 Z1666 1),(R Z6030 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2426 u63 63),(R Z7769 u95 95),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3611⟩,⟨⟨(R u84 Z902 84),Z5355,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1820,(R Z6890 u74 74),Z1820,Z1820⟩,(R u116 (R u84 Z2711 84) 116),(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z4662 u112 112),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u7 Z1135 7),Z5595,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1990 7),Z7195,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z395 1),(R (R Z4835 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1390 u95 95),(R (R Z5718 u107 107) u112 112),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2194,Z7581,Z2194,Z2194⟩,Z3382⟩,⟨⟨(R u71 Z733 71),Z5210,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1717,(R Z6733 u74 74),Z1717,Z1717⟩,(R u57 Z2515 57),Z3665⟩,⟨⟨(R u84 Z948 84),(R Z5400 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1851,Z6921,Z1851,Z1851⟩,(R Z2767 u125 125),Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4476,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),Z5454,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1888,(R Z6995 u28 28),Z1888,Z1888⟩,Z2848⟩,⟨⟨Z288,(R (R Z4739 u12 12) u76 76),Z288,Z288⟩,⟨(R (R Z1205 u8 8) u20 20),Z5655,(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2036,Z7295,Z2036,Z2036⟩,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z545 u107 107),(R (R Z4860 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z5777,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨(R (R Z2289 u107 107) u112 112),Z7660,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3445⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5268 u107 107),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1752,Z6835,Z1752,Z1752⟩,Z2613,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4540,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1067,(R Z5479 u107 107),Z1067,Z1067⟩,⟨Z1925,(R Z7061 u74 74),Z1925,Z1925⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z319 71),(R (R Z4781 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1265 121),(R (R Z5673 u107 107) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2079,(R Z7355 u28 28),Z2079,Z2079⟩,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨⟨Z647,(R (R Z4881 u12 12) u76 76),Z647,Z647⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5838 u112 112),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7747 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3517⟩,⟨⟨Z864,Z5317,Z864,Z864⟩,⟨Z1787,Z6865,Z1787,Z1787⟩,(R u116 Z2695 116),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4603 u107 107),Z88,Z88⟩,⟨Z1105,Z5528,Z1105,Z1105⟩,⟨Z1969,(R Z7112 u74 74),Z1969,Z1969⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z4811 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5691 u112 112),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2136,Z7494,Z2136,Z2136⟩,Z3351⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),(R Z4993 u107 107),(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),(R Z6410 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7778 u95 95),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3635⟩,⟨⟨Z907,Z5361,Z907,Z907⟩,⟨Z1827,(R Z6894 u74 74),Z1827,Z1827⟩,Z2735,Z4108⟩⟩,⟨⟨⟨Z194,Z4679,Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5608 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1996 7),Z7220,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1422 84),(R Z5732 u112 112),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2210 u171 171),(R Z7591 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3388⟩,⟨⟨(R u71 Z746 71),Z5218,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1725,(R Z6744 u74 74),Z1725,Z1725⟩,(R u121 Z2538 121),Z3690⟩,⟨⟨(R u84 Z997 84),Z5431,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1855,Z6925,Z1855,Z1855⟩,(R u126 Z2800 126),Z4303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4340,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5439,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1860 116),Z6938,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4695,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5618 u107 107) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2013 71),(R Z7250 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z3022 57)⟩,⟨⟨Z459,(R (R Z4845 u12 12) u76 76),Z459,Z459⟩,⟨Z1433,Z5750,Z1433,Z1433⟩,⟨Z2247,(R Z7598 u95 95),Z2247,Z2247⟩,Z3417⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z5247,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1734,Z6764,Z1734,Z1734⟩,(R u121 Z2550 121),Z3727⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4487 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1041,Z5462,Z1041,Z1041⟩,⟨Z1902,Z7016,Z1902,Z1902⟩,(R u127 Z2853 127)⟩,⟨⟨Z293,(R (R Z4746 u12 12) u76 76),Z293,Z293⟩,⟨(R u84 Z1219 84),Z5660,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2047,Z7303,Z2047,Z2047⟩,(R u116 Z3117 116)⟩,⟨⟨Z620,(R (R Z4866 u12 12) u76 76),Z620,Z620⟩,⟨Z1555,(R (R Z5796 u107 107) u112 112),Z1555,Z1555⟩,⟨Z2295,(R Z7693 u28 28),Z2295,Z2295⟩,Z3470⟩,⟨⟨(R u1 Z819 1),(R Z5281 u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1758,(R Z6844 u28 28),Z1758,Z1758⟩,(R u116 Z2642 116),(R Z3947 u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4564 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1075,Z5497,Z1075,Z1075⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z7073 u74 74) u95 95),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4792 u12 12) u76 76) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1276 121),(R Z5678 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2086 57),Z7378,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z653,(R (R Z4889 u12 12) u76 76),Z653,Z653⟩,⟨(R (R Z1653 u94 94) u95 95),Z5854,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2401,(R Z7753 u28 28),Z2401,Z2401⟩,Z3545⟩,⟨⟨(R Z885 u20 20),Z5325,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1813 u107 107),Z6880,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u116 (R u84 Z2702 84) 116),(R (R (R Z4024 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4641,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1123 u94 94),Z5587,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1975 u110 110),(R (R Z7133 u28 28) u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u71 Z368 71),(R (R Z4824 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z5698,Z1358,Z1358⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7532 u95 95),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3359⟩,⟨⟨(R u7 Z714 7),(R Z5012 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z6614,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7808,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3644⟩,⟨⟨Z917,Z5380,Z917,Z917⟩,⟨(R (R Z1839 u52 52) u164 164),(R Z6900 u74 74),(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,Z2748,(R Z4227 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4430,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1010 84),Z5446,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u116 Z1864 116),(R Z6961 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R u126 Z2818 126)⟩,⟨⟨Z247,Z4711,Z247,Z247⟩,⟨(R u71 Z1171 71),(R Z5636 u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z7268,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R Z464 u12 12),(R (R (R Z4850 u12 12) u76 76) u107 107),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1447,(R Z5757 u107 107),Z1447,Z1447⟩,⟨Z2254,Z7614,Z2254,Z2254⟩,Z3424⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5251 u112 112),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1739,Z6786,Z1739,Z1739⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4507,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,Z5470,Z1051,Z1051⟩,⟨Z1914,(R Z7037 u74 74),Z1914,Z1914⟩,(R u127 Z2862 127)⟩,⟨⟨Z297,(R (R Z4772 u12 12) u76 76),Z297,Z297⟩,⟨(R u84 Z1225 84),(R Z5665 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2055 u8 8),(R Z7322 u28 28),(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩,⟨⟨Z628,(R (R (R Z4871 u12 12) u76 76) u107 107),Z628,Z628⟩,⟨Z1564,(R Z5803 u107 107),Z1564,Z1564⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7736 u28 28) u95 95),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3495⟩,⟨⟨(R u65 Z847 65),(R Z5294 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R Z6849 u95 95),Z1762,Z1762⟩,(R u116 Z2649 116),(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4578,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5521,Z1082,Z1082⟩,⟨Z1953,(R Z7078 u74 74),Z1953,Z1953⟩,(R u116 Z2921 116)⟩,⟨⟨(R u71 Z329 71),(R (R Z4800 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1282,Z5683,Z1282,Z1282⟩,⟨(R u57 Z2095 57),(R Z7448 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3317⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z4896 u12 12) u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1658 u94 94),(R Z5990 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2422 u63 63),(R Z7760 u28 28),(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3550⟩,⟨⟨Z897,Z5352,Z897,Z897⟩,⟨(R Z1817 u107 107),(R Z6887 u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u116 (R u84 Z2707 84) 116),(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4655 u112 112),Z141,Z141⟩,⟨(R Z1128 u94 94),(R Z5591 u112 112),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1984 7),(R Z7163 u74 74),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2957 121)⟩,⟨⟨Z387,(R (R (R Z4831 u12 12) u76 76) u112 112),Z387,Z387⟩,⟨Z1375,Z5705,Z1375,Z1375⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7568 u28 28),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3376⟩,⟨⟨(R u7 Z722 7),(R Z5027 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z6716,Z1712,Z1712⟩,⟨Z2507,Z7827,Z2507,Z2507⟩,Z3651⟩,⟨⟨(R Z942 u20 20),(R Z5390 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1848,Z6918,Z1848,Z1848⟩,Z2761,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4472,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5450,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1874,Z6977,Z1874,Z1874⟩,Z2828⟩,⟨⟨(R Z270 u8 8),(R (R Z4734 u12 12) u76 76),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1191,Z5650,Z1191,Z1191⟩,⟨Z2030,Z7283,Z2030,Z2030⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4856 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5768 u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2267 u12 12),(R Z7646 u28 28),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3430⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5255,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1746,Z6814,Z1746,Z1746⟩,(R u116 Z2598 116),Z3818⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1058,(R Z5475 u107 107),Z1058,Z1058⟩,⟨Z1922,(R Z7056 u74 74),Z1922,Z1922⟩,Z2878⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),Z5669,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2072,(R Z7334 u95 95),Z2072,Z2072⟩,(R u127 Z3254 127)⟩,⟨⟨Z635,(R (R Z4877 u12 12) u76 76),Z635,Z635⟩,⟨(R Z1579 u63 63),(R Z5821 u112 112),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2334,(R Z7743 u28 28),Z2334,Z2334⟩,Z3503⟩,⟨⟨(R u65 Z854 65),Z5308,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1770,Z6859,Z1770,Z1770⟩,Z2659,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4592 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5525 u112 112),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1962,(R (R Z7097 u28 28) u74 74),Z1962,Z1962⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4806 u12 12) u76 76) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5688 u112 112),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z7470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3325⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4979,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u1 Z1672 1),Z6074,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2427 u63 63),(R Z7772 u95 95),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3613⟩,⟨⟨(R u84 Z903 84),(R Z5356 u112 112),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R (R Z6891 u28 28) u74 74),Z1822,Z1822⟩,(R u116 (R u84 Z2712 84) 116),(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R Z4666 u112 112),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u7 Z1137 7),Z5596,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z7208,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u1 Z398 1),(R (R Z4836 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u95 95),(R Z5722 u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2196,(R (R Z7588 u28 28) u95 95),Z2196,Z2196⟩,Z3384⟩,⟨⟨(R u71 Z736 71),Z5211,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1718,(R (R Z6738 u28 28) u74 74),Z1718,Z1718⟩,(R u57 Z2518 57),Z3668⟩,⟨⟨(R u84 Z950 84),(R Z5401 u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u116 Z1852 116),(R Z6922 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R Z2769 u125 125),(R Z4287 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4478 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R Z5455 u107 107),Z1023,Z1023⟩,⟨Z1893,(R Z6996 u28 28),Z1893,Z1893⟩,(R Z2849 u63 63)⟩,⟨⟨Z289,(R (R Z4741 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1206 u8 8),(R Z5656 u112 112),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2038,Z7296,Z2038,Z2038⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z599,(R (R (R Z4861 u12 12) u76 76) u112 112),Z599,Z599⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5780,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7666,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3446⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5270 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1753,(R Z6840 u28 28),Z1753,Z1753⟩,Z2630,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4543,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1070,(R Z5481 u112 112),Z1070,Z1070⟩,⟨Z1928,(R Z7063 u74 74),Z1928,Z1928⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z320 71),(R (R Z4782 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1268 121),(R Z5674 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2080 u112 112),(R Z7357 u28 28),(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨⟨Z649,(R (R (R Z4883 u12 12) u76 76) u112 112),Z649,Z649⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5841 u112 112),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7748 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3519⟩,⟨⟨Z869,(R Z5318 u107 107),Z869,Z869⟩,⟨Z1788,Z6866,Z1788,Z1788⟩,(R u116 (R u84 Z2696 84) 116),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4608 u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z5529,Z1108,Z1108⟩,⟨(R Z1971 u110 110),(R (R Z7119 u74 74) u95 95),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z4814 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5693,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2140,(R Z7502 u28 28),Z2140,Z2140⟩,Z3352⟩,⟨⟨Z705,Z4994,Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z6538 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,(R Z7787 u95 95),Z2459,Z2459⟩,Z3637⟩,⟨⟨Z908,(R Z5366 u112 112),Z908,Z908⟩,⟨Z1829,(R Z6895 u74 74),Z1829,Z1829⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4116⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4683,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),Z5611,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1997 7),Z7223,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4841 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1424,(R Z5736 u112 112),Z1424,Z1424⟩,⟨Z2242,(R Z7592 u28 28),Z2242,Z2242⟩,Z3390⟩,⟨⟨(R u71 Z749 71),Z5220,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R Z6754 u28 28),Z1726,Z1726⟩,(R u121 Z2541 121),Z3691⟩,⟨⟨(R u84 Z998 84),Z5432,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1856 116),Z6927,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 Z2803 126),Z4321⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4342 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5443,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 Z1861 116),Z6939,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4699,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5623 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2016 71),(R Z7252 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3032 57)⟩,⟨⟨Z460,(R (R Z4846 u12 12) u76 76),Z460,Z460⟩,⟨(R u84 Z1435 84),(R Z5753 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2248,Z7605,Z2248,Z2248⟩,Z3418⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5248,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1735,(R Z6769 u28 28),Z1735,Z1735⟩,(R u121 Z2551 121),Z3729⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R Z5466 u112 112),Z1044,Z1044⟩,⟨Z1903,Z7017,Z1903,Z1903⟩,Z2855⟩,⟨⟨Z294,(R (R Z4748 u12 12) u76 76),Z294,Z294⟩,⟨(R u84 Z1220 84),Z5661,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2052 u8 8),Z7308,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3120⟩,⟨⟨Z621,(R (R (R Z4868 u12 12) u76 76) u107 107),Z621,Z621⟩,⟨Z1556,(R (R Z5798 u107 107) u112 112),Z1556,Z1556⟩,⟨Z2310,(R Z7698 u95 95),Z2310,Z2310⟩,Z3471⟩,⟨⟨(R u1 Z823 1),(R Z5282 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1759,(R Z6845 u28 28),Z1759,Z1759⟩,(R u116 Z2644 116),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1076,Z5504,Z1076,Z1076⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7074 u74 74),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,Z2913⟩,⟨⟨(R u71 Z326 71),(R (R Z4793 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),(R Z5680 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2089 57),(R Z7413 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3301 126)⟩,⟨⟨Z654,(R (R Z4891 u12 12) u76 76),Z654,Z654⟩,⟨(R (R Z1654 u94 94) u95 95),Z5855,(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2402,(R Z7754 u28 28),Z2402,Z2402⟩,Z3546⟩,⟨⟨(R Z887 u20 20),Z5328,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1814,(R Z6884 u74 74),Z1814,Z1814⟩,(R u116 Z2703 116),(R (R Z4028 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4643,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1124 u94 94),Z5588,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1976 u110 110),(R Z7153 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z369 71),(R (R Z4826 u12 12) u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1359,Z5700,Z1359,Z1359⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7547,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3372⟩,⟨⟨(R u7 Z716 7),(R Z5014 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z6638,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7822,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3645⟩,⟨⟨(R Z938 u20 20),(R (R Z5383 u107 107) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1845,Z6901,Z1845,Z1845⟩,Z2749,(R Z4228 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4440,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5447 u112 112),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1866,Z6964,Z1866,Z1866⟩,Z2821⟩,⟨⟨Z267,Z4716,Z267,Z267⟩,⟨(R u71 Z1174 71),Z5639,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2022 71),Z7272,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z514 u12 12),(R (R Z4851 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1461,(R Z5759 u107 107),Z1461,Z1461⟩,⟨Z2256,Z7623,Z2256,Z2256⟩,Z3425⟩,⟨⟨Z787,Z5252,Z787,Z787⟩,⟨Z1740,Z6789,Z1740,Z1740⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4508,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1053,Z5471,Z1053,Z1053⟩,⟨Z1919,(R Z7041 u74 74),Z1919,Z1919⟩,(R u127 Z2865 127)⟩,⟨⟨Z298,(R (R Z4774 u12 12) u76 76),Z298,Z298⟩,⟨Z1232,Z5666,Z1232,Z1232⟩,⟨Z2057,Z7325,Z2057,Z2057⟩,(R u127 Z3242 127)⟩,⟨⟨Z629,(R (R (R Z4873 u12 12) u76 76) u107 107),Z629,Z629⟩,⟨Z1565,(R Z5804 u107 107),Z1565,Z1565⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R Z7737 u28 28) u95 95),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3498⟩,⟨⟨(R u65 Z849 65),(R Z5296 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,(R Z6852 u95 95),Z1763,Z1763⟩,Z2651,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4581,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z5522,Z1088,Z1088⟩,⟨Z1954,(R Z7083 u74 74),Z1954,Z1954⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z330 71),(R (R Z4801 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1288,Z5684,Z1288,Z1288⟩,⟨(R u121 Z2115 121),(R Z7449 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3319⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4899 u12 12) u76 76),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1659,Z6002,Z1659,Z1659⟩,⟨Z2423,(R Z7763 u28 28),Z2423,Z2423⟩,Z3606⟩,⟨⟨Z899,Z5353,Z899,Z899⟩,⟨Z1818,(R Z6888 u74 74),Z1818,Z1818⟩,(R u116 (R u84 Z2708 84) 116),(R (R Z4041 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4658 u112 112),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1129,Z5592,Z1129,Z1129⟩,⟨(R u7 Z1986 7),Z7176,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4832 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1388 u95 95),(R Z5710 u112 112),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2187 u74 74) u110 110),Z7570,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3378⟩,⟨⟨(R u7 Z723 7),(R Z5040 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1713,Z6724,Z1713,Z1713⟩,⟨(R u57 Z2509 57),Z7843,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3661⟩,⟨⟨Z943,Z5395,Z943,Z943⟩,⟨Z1849,Z6919,Z1849,Z1849⟩,Z2764,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4473,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5451,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1879,(R Z6993 u28 28),Z1879,Z1879⟩,Z2832⟩,⟨⟨Z272,(R (R Z4736 u12 12) u76 76),Z272,Z272⟩,⟨Z1197,Z5653,Z1197,Z1197⟩,⟨Z2031,Z7289,Z2031,Z2031⟩,Z3071⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4857 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5769 u112 112),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2268 u12 12),(R Z7647 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3441⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5256,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1749,Z6822,Z1749,Z1749⟩,(R u116 Z2602 116),Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4535,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1060,(R Z5477 u107 107),Z1060,Z1060⟩,⟨Z1923,(R Z7057 u74 74),Z1923,Z1923⟩,Z2888⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z4778 u12 12) u76 76),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u57 Z1245 57),Z5670,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2077 u112 112),Z7346,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨Z644,(R (R Z4878 u12 12) u76 76),Z644,Z644⟩,⟨Z1606,Z5826,Z1606,Z1606⟩,⟨Z2336,(R Z7744 u28 28),Z2336,Z2336⟩,Z3505⟩,⟨⟨(R u65 Z856 65),Z5315,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1771,Z6863,Z1771,Z1771⟩,Z2665,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4594 u107 107) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5526,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1963,(R Z7107 u74 74),Z1963,Z1963⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z361 71),(R (R Z4807 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5689 u112 112),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),Z7479,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3326⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4989,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u1 Z1675 1),Z6206,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2441 127),(R Z7776 u95 95),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3632⟩,⟨⟨(R u84 Z904 84),Z5358,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1823,(R (R Z6892 u74 74) u95 95),Z1823,Z1823⟩,(R u116 Z2713 116),Z4084⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4668 u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1139 7),Z5598,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),Z7211,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z424 65),(R (R Z4838 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1393 u95 95),(R Z5723 u107 107),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2198,(R Z7589 u28 28),Z2198,Z2198⟩,Z3385⟩,⟨⟨(R u71 Z740 71),Z5212,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1723,(R Z6741 u74 74),Z1723,Z1723⟩,(R u57 Z2524 57),Z3670⟩,⟨⟨(R u84 Z952 84),Z5406,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1853,(R Z6923 u95 95),Z1853,Z1853⟩,(R Z2770 u125 125),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4482,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1024,(R Z5457 u112 112),Z1024,Z1024⟩,⟨Z1894,(R Z6997 u28 28),Z1894,Z1894⟩,(R Z2850 u63 63)⟩,⟨⟨Z290,(R (R (R Z4742 u12 12) u76 76) u107 107),Z290,Z290⟩,⟨(R (R Z1207 u8 8) u20 20),Z5657,(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2041,Z7299,Z2041,Z2041⟩,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z609,(R (R Z4862 u12 12) u76 76),Z609,Z609⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z5784,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7668,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3447⟩,⟨⟨Z811,Z5272,Z811,Z811⟩,⟨Z1755,(R Z6841 u28 28),Z1755,Z1755⟩,Z2632,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4548,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,Z5486,Z1072,Z1072⟩,⟨Z1931,(R Z7064 u74 74),Z1931,Z1931⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z321 71),(R (R Z4787 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),(R Z5675 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2081 u112 112),(R Z7359 u28 28),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨⟨Z650,(R (R (R Z4884 u12 12) u76 76) u112 112),Z650,Z650⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5845 u112 112),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7749 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3521⟩,⟨⟨Z873,Z5319,Z873,Z873⟩,⟨Z1790,Z6874,Z1790,Z1790⟩,(R u116 Z2697 116),(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4610 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1112,Z5530,Z1112,Z1112⟩,⟨(R Z1972 u110 110),(R Z7122 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4817 u12 12) u76 76) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5694,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2151,Z7515,Z2151,Z2151⟩,Z3353⟩,⟨⟨(R u7 Z707 7),(R Z4995 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z6542 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,Z7798,Z2461,Z2461⟩,Z3639⟩,⟨⟨Z909,Z5371,Z909,Z909⟩,⟨Z1831,(R Z6896 u74 74),Z1831,Z1831⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4191⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4685,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z5612,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2007 71),(R Z7228 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3018⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4842 u12 12) u76 76) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1425 84),Z5741,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2243,(R Z7593 u28 28),Z2243,Z2243⟩,Z3412⟩,⟨⟨Z758,Z5223,Z758,Z758⟩,⟨Z1729,Z6757,Z1729,Z1729⟩,(R u121 Z2542 121),Z3694⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5433,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1857,Z6928,Z1857,Z1857⟩,(R u126 Z2806 126),Z4323⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26463 ok26463)
