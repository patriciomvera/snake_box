import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s45889 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293535) (lf 57349) (lf 57349)) (node (lf 87971467526284) (lf 11543593004) (lf 87971467526284) (lf 87971467526284)) (node (lf 136902151184537) (lf 136354877866086) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066955) (lf 1130525565549002822) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 13490135177) (lf 123154362876000) (lf 13490135177) (lf 13490135177)) (node (lf 12013854883) (lf 8043699252721969889338) (lf 12013854883) (lf 12013854883)) (node (lf 15235342531) (lf 1130485979774369812) (lf 15235342531) (lf 15235342531)) (node (lf 4353927054535982596134) (lf 7010429357724455305228) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 1204243) (lf 981868288764755992) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 8265060189303468556360) (lf 102816082665643) (lf 102816082665643)) (node (lf 57730333810761) (lf 1130534358689366042) (lf 57730333810761) (lf 57730333810761)) (node (lf 974931) (lf 96764003287088) (lf 974931) (lf 974931))) (node (node (lf 48930482233367) (lf 119857237147676) (lf 48930482233367) (lf 48930482233367)) (node (lf 11879686289) (lf 981901274113589332) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 1130507971483648042) (lf 53331750412361) (lf 53331750412361)) (lf 3178765))) (node (node (node (lf 1597573) (lf 900803497418096664) (lf 1597573) (lf 1597573)) (node (lf 10671579287) (lf 8486403092794760036404) (lf 10671579287) (lf 10671579287)) (node (lf 1126002723126591642) (lf 1130494775062216712) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321375) (lf 138003608223832) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293049477) (lf 8264843990133075312664) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229436579) (lf 9150611983537613340730) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311491) (lf 1103490770289606676) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 675621314945531924) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 29139004465171) (lf 9150620972045170425880) (lf 29139004465171) (lf 29139004465171)) (node (lf 26391299260428) (lf 8855419050058031251528) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291179273090748661770) (lf 137999447359520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1126034062429536434) (lf 891820483728162884) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 101715631349897) (lf 136349911810076) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 1117009263874359380) (lf 12148170899) (lf 12148170899)) (node (lf 14698586323) (lf 134701986218032) (lf 14698586323) (lf 14698586323)) (lf 3162395))) (node (node (node (lf 4630814725) (lf 1008905281637974068) (lf 4630814725) (lf 4630814725)) (node (lf 87046200935750735069642768) (lf 8412697181293080428596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864796144299262110) (lf 137997836812296) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17181712544) (lf 5903633718300100444168) (lf 17181712544) (lf 17181712544))) (node (node (lf 647199) (lf 8486313005409049673752) (lf 647199) (lf 647199)) (node (lf 10847144907794593103878) (lf 8265060184905422045248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412670172895966150788) (lf 1130494776001740822) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080994217999302828) (lf 82470352125974) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 99516071190661) (lf 9150395794262824747036) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243499) (lf 9150620998433449492552) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 1130512369127571492) (lf 44535388872717) (lf 44535388872717)) (node (lf 140754200461496) (lf 130849266532432) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85232590957989897477251082) (lf 864785693569187884) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1098977826827436180) (lf 1117012562409242714) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134154714497220) (lf 16443179096) (lf 134154714497220) (lf 134154714497220)) (lf 3162411))) (node (node (node (lf 1122439) (lf 1080973870792310856) (lf 1122439) (lf 1122439)) (node (lf 123708011454609) (lf 126455917625396) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194036617376) (lf 1130496974353940492) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57181383196708) (lf 882780300735184904) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 2214731789) (lf 8265042148516679974936) (lf 2214731789) (lf 2214731789)) (node (lf 12416491657) (lf 8412724209487914467392) (lf 12416491657) (lf 12416491657)) (node (lf 1646665) (lf 1130534358420930582) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 1071944679627227168) (lf 1974385) (lf 1974385))) (node (node (lf 1252013892092182534) (lf 8855337961075482624028) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1450033) (lf 9150593979034708475980) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 1103489671985922086) (lf 6376005711) (lf 6376005711)) (lf 3162371)) (node (node (lf 1286173) (lf 9150539918246993887276) (lf 1286173) (lf 1286173)) (node (lf 12953526453) (lf 131956428636256) (lf 12953526453) (lf 12953526453)) (node (lf 66526426865737) (lf 1130512371275055172) (lf 66526426865737) (lf 66526426865737)) (lf 3227973)))) (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 4228128799) (lf 8412553066105004310580) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 136355548954736) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967331868826) (lf 138002265931850) (lf 1126021967331868826) (lf 1126021967331868826))) (node (node (lf 352267) (lf 1117018060974129252) (lf 352267) (lf 352267)) (node (lf 8338730055520019054755) (lf 112162668904506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1613893) (lf 1103472078591655956) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 666609716033650700) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 8486511163792654336024) (lf 10134659219) (lf 10134659219)) (node (lf 95669055742114) (lf 9150503904843137646664) (lf 95669055742114) (lf 95669055742114)) (node (lf 110514274869385) (lf 1130494776672829472) (lf 110514274869385) (lf 110514274869385)) (node (lf 679987) (lf 107764488405060) (lf 679987) (lf 679987))) (node (node (lf 48929945329673) (lf 123155772080156) (lf 48929945329673) (lf 48929945329673)) (node (lf 132503030833297) (lf 1008922871877861460) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192781) (lf 138000118448170) (lf 62128917192781) (lf 62128917192781)) (lf 3326221))) (node (node (node (lf 1335443) (lf 1116976279532273688) (lf 1335443) (lf 1335443)) (node (lf 14966579351) (lf 7822338320538517733428) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244511) (lf 1130500272620437512) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 138004682096728) (lf 1843297) (lf 1843297))) (node (node (lf 774704907479523460) (lf 85772107743256) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12148056197) (lf 126456320278586) (lf 12148056197) (lf 12148056197)) (node (lf 112713432342661) (lf 137998642053140) (lf 112713432342661) (lf 112713432342661)) (node (lf 13282160193960349040712) (lf 720657310145576980) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 29138736029701) (lf 10201415704) (lf 29138736029701) (lf 29138736029701)) (node (lf 97318390243469) (lf 8486511190180933402696) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 137999447556128) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007221) (lf 107759119499332) (lf 2007221) (lf 2007221))) (node (node (lf 828746454143238280) (lf 8412526040109193527340) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12550824099) (lf 136353669906516) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 1130525564072607792) (lf 1728707) (lf 1728707)) (lf 3293467))) (node (node (node (lf 13221568645) (lf 102261695397899) (lf 13221568645) (lf 13221568645)) (node (lf 123705863954589) (lf 9150566944242804670516) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362584096) (lf 1103512759717183496) (lf 4362584096) (lf 4362584096)) (node (lf 7181492323) (lf 675614716802023432) (lf 7181492323) (lf 7181492323))) (node (node (lf 1302673) (lf 7527109335172172431384) (lf 1302673) (lf 1302673)) (node (lf 15503581351) (lf 112163071557696) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 138001058545686) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856929839) (lf 792721500716531744) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 117108525670533) (lf 8412553052910864777244) (lf 117108525670533) (lf 117108525670533)) (node (lf 7449600047) (lf 13422641224) (lf 7449600047) (lf 7449600047)) (node (lf 43985633050636) (lf 134701180977188) (lf 43985633050636) (lf 43985633050636)) (lf 2056429)) (node (node (lf 120407194837147) (lf 8265042159511796252716) (lf 120407194837147) (lf 120407194837147)) (node (lf 12416606359) (lf 136354072559706) (lf 12416606359) (lf 12416606359)) (node (lf 14967005383) (lf 134706147819630) (lf 14967005383) (lf 14967005383)) (lf 3178801))) (node (node (node (lf 1122313) (lf 1008922873824018516) (lf 1122313) (lf 1122313)) (node (lf 8265006124671624773776) (lf 131953475846196) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027619828400288) (lf 1130507969470382092) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1099004218327990436) (lf 74772696924168) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3288473609) (lf 8855337958876459368472) (lf 3288473609) (lf 3288473609)) (node (lf 96768164659336) (lf 1026926275271098432) (lf 96768164659336) (lf 96768164659336)) (node (lf 48933703852103) (lf 1130496975293464602) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454063665) (lf 1071946878650351652) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893331) (lf 8412634117704157593628) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672337) (lf 9150611993433217990732) (lf 62125695672337) (lf 62125695672337)) (node (lf 7449731147) (lf 1130514568285077542) (lf 7449731147) (lf 7449731147)) (lf 3227907)) (node (node (lf 18143888187405) (lf 119858310889516) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581241) (lf 126459138850916) (lf 1581241) (lf 1581241)) (node (lf 53332287234073) (lf 134703328460868) (lf 53332287234073) (lf 53332287234073)) (lf 3260743)))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 7527136372163099492404) (lf 6375596059) (lf 6375596059)) (node (lf 32438948806682) (lf 1130484879457419272) (lf 32438948806682) (lf 32438948806682)) (node (lf 12913153249393756454942) (lf 138002266128458) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 80999653353768227677749252) (lf 131948912394247) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528357404677) (lf 9150539925943575281722) (lf 55528357404677) (lf 55528357404677)) (node (lf 55531042054213) (lf 1130496974890811412) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387475110) (lf 8781316788803793485836) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (node (lf 1417261) (lf 8486457146985404858440) (lf 1417261) (lf 1417261)) (node (lf 110514207752328) (lf 134702523744288) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007251) (lf 12348751952) (lf 2007251) (lf 2007251))) (node (node (lf 84122774184073) (lf 125354795368476) (lf 84122774184073) (lf 84122774184073)) (node (lf 132504104607889) (lf 8486529211176512684116) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901283135817486237712) (lf 138000118644778) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260687))) (node (node (node (lf 1089541) (lf 954848891969896476) (lf 1089541) (lf 1089541)) (node (lf 53330676293663) (lf 8486421107193269551156) (lf 53330676293663) (lf 53330676293663)) (node (lf 1432179320012783646) (lf 1130507969201946632) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332287299617) (lf 134706147213416) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 918828892453707908) (lf 8264916047727113371672) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125905692565637) (lf 131953878499386) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 137998642249748) (lf 125908377247941) (lf 125908377247941)) (node (lf 60480320782378) (lf 909808493958610964) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 99516071190675) (lf 8486276978811053899804) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062944631225090188) (lf 123158724870216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 113263389532354) (lf 1103475378200330276) (lf 113263389532354) (lf 113263389532354)) (node (lf 66528373178456) (lf 108857557385286) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 32437539397651) (lf 7379535393577343860780) (lf 32437539397651) (lf 32437539397651)) (node (lf 3557179412) (lf 123159932829786) (lf 3557179412) (lf 3557179412)) (node (lf 1744981) (lf 1130534360165761072) (lf 1744981) (lf 1744981)) (lf 3178789))) (node (node (node (lf 11074183301) (lf 12886007872) (lf 11074183301) (lf 11074183301)) (node (lf 106113677893785) (lf 9150593965840568942644) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115691389089) (lf 1130485979237498892) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504007363) (lf 720650713075810312) (lf 15504007363) (lf 15504007363))) (node (node (lf 1433735) (lf 8855274908481676066840) (lf 1433735) (lf 1433735)) (node (lf 11879637157) (lf 954868681233039424) (lf 11879637157) (lf 11879637157)) (node (lf 13490512067) (lf 1130512368188047382) (lf 13490512067) (lf 13490512067)) (node (lf 132507192058063) (lf 101165807894560) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7822122132367603810436) (lf 8043645193033766928412) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040468655) (lf 8412670172889455689804) (lf 16040468655) (lf 16040468655)) (node (lf 129756131049668) (lf 1103512761596231716) (lf 129756131049668) (lf 129756131049668)) (lf 140754267570412)) (node (node (lf 120407194820755) (lf 8043699245025388494892) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819259559) (lf 125359358771296) (lf 12819259559) (lf 12819259559)) (node (lf 14899888326) (lf 1130514569895690302) (lf 14899888326) (lf 14899888326)) (lf 3309873))) (node (node (node (lf 9740205138888510980100) (lf 14227767303) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 2617548835) (lf 8855301948771138011194) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 134699570298892) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616135) (lf 5534689831825006821388) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436219409) (lf 112160387203096) (lf 5436219409) (lf 5436219409)) (node (lf 1400875) (lf 9150620994035402981440) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 1130511268944838682) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303419363505) (lf 882796793409601574) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10671546515) (lf 8412670146501176623132) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333678096) (lf 1080976068272013388) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 13893198023) (lf 137999850078246) (lf 13893198023) (lf 13893198023)) (lf 3318163)) (node (node (lf 17594132365324) (lf 123156845821996) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711622809) (lf 9150666049822886068324) (lf 16711622809) (lf 16711622809)) (node (lf 1794139) (lf 138001863475268) (lf 1794139) (lf 1794139)) (lf 3293515)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 7822320306140008218676) (lf 10805829787) (lf 10805829787)) (node (lf 102816351084699) (lf 1130491476527284232) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101321435) (lf 16442523728) (lf 15101321435) (lf 15101321435))) (node (node (lf 86321394720901) (lf 16107044871) (lf 86321394720901) (lf 86321394720901)) (node (lf 11611185315) (lf 981886980462428218) (lf 11611185315) (lf 11611185315)) (node (lf 112713432342723) (lf 138001058529300) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498697) (lf 1071933684510949388) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161240211) (lf 9150611964845915668504) (lf 14161240211) (lf 14161240211)) (node (lf 26941055082509) (lf 116561655005256) (lf 26941055082509) (lf 26941055082509)) (node (lf 50032947060803) (lf 1130511269347491872) (lf 50032947060803) (lf 50032947060803)) (node (lf 2056371) (lf 130854232637528) (lf 2056371) (lf 2056371))) (node (node (lf 101715094462601) (lf 1116978477548781596) (lf 101715094462601) (lf 101715094462601)) (node (lf 3557187603) (lf 8855473099850629562452) (lf 3557187603) (lf 3557187603)) (node (lf 1728595) (lf 1130507971886301232) (lf 1728595) (lf 1728595)) (lf 3227927))) (node (node (node (lf 4630585349) (lf 10470088732) (lf 4630585349) (lf 4630585349)) (node (lf 35736342700049) (lf 8412670159695316156468) (lf 35736342700049) (lf 35736342700049)) (node (lf 12953575599) (lf 1103492968507588616) (lf 12953575599) (lf 12953575599)) (node (lf 17181712606) (lf 5903624711100845686792) (lf 17181712606) (lf 17181712606))) (node (node (lf 385035) (lf 94568200896536) (lf 385035) (lf 385035)) (node (lf 1324083581831888902) (lf 8486403099391829803072) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 8412670172896167502018) (lf 1130491477466808342) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175177901) (lf 720658410730946582) (lf 16175177901) (lf 16175177901))) (node (node (lf 117110136283283) (lf 8264952078723155656732) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 9150611991234194735176) (lf 3288719399) (lf 3288719399)) (node (lf 1679437) (lf 134702523777060) (lf 1679437) (lf 1679437)) (node (lf 17181909236) (lf 111057654382666) (lf 17181909236) (lf 17181909236))) (node (node (lf 50031738740763) (lf 9150422824656682041388) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973625493) (lf 1035947768177016922) (lf 101716973625493) (lf 101716973625493)) (node (lf 48384216547396) (lf 138001998348358) (lf 48384216547396) (lf 48384216547396)) (lf 3227943))) (node (node (node (lf 73735) (lf 1008916276754251848) (lf 73735) (lf 73735)) (node (lf 123708011454621) (lf 9150611980239078457396) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744801) (lf 1130493675819008012) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731139018789) (lf 101164197412872) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695919) (lf 864774698452910104) (lf 1695919) (lf 1695919)) (node (lf 11879637129) (lf 8412697187890150195264) (lf 11879637129) (lf 11879637129)) (node (lf 15503794375) (lf 134700241453078) (lf 15503794375) (lf 15503794375)) (node (lf 1080995317645164718) (lf 891800693055733792) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 7822230220957885309060) (lf 105563585773596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819226791) (lf 8855419052257054507084) (lf 12819226791) (lf 12819226791)) (node (lf 129756131000460) (lf 1130500274633703462) (lf 129756131000460) (lf 129756131000460)) (lf 17248952545)) (node (node (lf 981871590655615122) (lf 112161729380396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 104465954128022) (lf 1080987063388291168) (lf 104465954128022) (lf 104465954128022)) (node (lf 122059885166742) (lf 1130525565012131902) (lf 122059885166742) (lf 122059885166742)) (lf 3309887))) (node (node (node (lf 13490004101) (lf 119853881704455) (lf 13490004101) (lf 13490004101)) (node (lf 11476967587) (lf 8412616119798322495546) (lf 11476967587) (lf 11476967587)) (node (lf 14161584323) (lf 1130525561656688652) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 6124985642184786214924) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10805715081) (lf 954846691000483864) (lf 10805715081) (lf 10805715081)) (node (lf 90067113590792198824411146) (lf 12885770304) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535120437257) (lf 137999044771866) (lf 44535120437257) (lf 44535120437257)) (node (lf 1153054011731837104) (lf 891806191687614506) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 18143619768341) (lf 116558702215196) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460911) (lf 131955086458956) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 1130534359494672422) (lf 16040714439) (lf 16040714439)) (lf 3227913)) (node (node (lf 88521223348365) (lf 9150620983040286703660) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416622745) (lf 1117019159479009382) (lf 12416622745) (lf 12416622745)) (node (lf 51683154083914) (lf 134703462613062) (lf 51683154083914) (lf 51683154083914)) (lf 3293521))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 9150666019036560490540) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 1117024657037197418) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 134703462809670) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 7379382255801213173892) (lf 1117015861950873696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15235080355) (lf 8265060181606887161914) (lf 15235080355) (lf 15235080355)) (node (lf 14161633475) (lf 1130488178797658132) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1543675923) (lf 9150566928849641881624) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 8412634141893413404744) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933703852041) (lf 1103472079396962336) (lf 48933703852041) (lf 48933703852041)) (node (lf 974899) (lf 1071953475720118320) (lf 974899) (lf 974899))) (node (node (lf 48929945346057) (lf 8412724189696705167388) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174686381) (lf 119860995244116) (lf 16174686381) (lf 16174686381)) (node (lf 62127843434569) (lf 1130511270018580522) (lf 62127843434569) (lf 62127843434569)) (lf 3195149))) (node (node (node (lf 1204359) (lf 954846692946640920) (lf 1204359) (lf 1204359)) (node (lf 12819095707) (lf 8855337974269622157364) (lf 12819095707) (lf 12819095707)) (node (lf 9224227823600260169882) (lf 1103475376321282056) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070927) (lf 16442523736) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479093893) (lf 8412417942723020161048) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148121765) (lf 125356808634426) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 1130512368053829652) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227529) (lf 828747003763834900) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 46732801122323) (lf 126454038577176) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390292645) (lf 9150566955237920948296) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291233317385855918090) (lf 134700912541728) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2040053) (lf 891820484265033796) (lf 2040053) (lf 2040053))) (node (node (lf 6789122479188201341064) (lf 7084360466799689891884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1532083) (lf 14227947604) (lf 1532083) (lf 1532083)) (node (lf 14295916739) (lf 138000521101360) (lf 14295916739) (lf 14295916739)) (lf 3195163))) (node (node (node (lf 9463472261) (lf 1026919680147488820) (lf 9463472261) (lf 9463472261)) (node (lf 87046201075363972919820304) (lf 8486484157588052852788) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1581121) (lf 1130525561388253192) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 6272568599774962565128) (lf 1859683) (lf 1859683))) (node (node (lf 647215) (lf 8855247886883911794712) (lf 647215) (lf 647215)) (node (lf 1368227) (lf 8412634137495366893632) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167501956) (lf 1130496975025029142) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1957999) (lf 720660608680460314) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235077) (lf 98966515908636) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449468971) (lf 126457259802696) (lf 7449468971) (lf 7449468971)) (node (lf 43985633099844) (lf 1130514568150859812) (lf 43985633099844) (lf 43985633099844)) (node (lf 2056411) (lf 130849266532440) (lf 2056411) (lf 2056411))) (node (node (lf 85232590957989897410068490) (lf 9150449846254446313516) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098979476296204436) (lf 14630600794) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134154714497172) (lf 138003608961118) (lf 134154714497172) (lf 134154714497172)) (lf 3195179))) (node (node (node (lf 1237127) (lf 1117002667811340360) (lf 1237127) (lf 1237127)) (node (lf 7084274890716363292816) (lf 1116991671688314932) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1153027620231119024) (lf 1103478675124649996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 125909316706469) (lf 891787498379329544) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 3288473613) (lf 8412616101106624823320) (lf 3288473613) (lf 3288473613)) (node (lf 12416589961) (lf 1008911876761583680) (lf 12416589961) (lf 12416589961)) (node (lf 44535120453701) (lf 1130491477735243802) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129856913489) (lf 765702102512386084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1252017190694215686) (lf 9150485866255372320796) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 35737416622125) (lf 123158993305676) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 1130511269750145062) (lf 7449747535) (lf 7449747535)) (lf 3187075)) (node (node (lf 18143888236565) (lf 116559775957036) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515701) (lf 136354475212896) (lf 1515701) (lf 1515701)) (node (lf 48933972287513) (lf 1130514570298343492) (lf 48933972287513) (lf 48933972287513)) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3244399) (lf 286727) (lf 286727)) (node (lf 6375612447) (lf 837768493851426868) (lf 6375612447) (lf 6375612447)) (node (lf 32439015923739) (lf 1103458883646619656) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126021967331803290) (lf 138002265997386) (lf 1126021967331803290) (lf 1126021967331803290))) (node (node (lf 614411) (lf 126450951569419) (lf 614411) (lf 614411)) (node (lf 1351717) (lf 8412670162993851039802) (lf 1351717) (lf 1351717)) (node (lf 55531042021443) (lf 1130493676355878932) (lf 55531042021443) (lf 55531042021443)) (node (lf 130857387704518) (lf 666609716570521612) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 10403094675) (lf 1008889886529028120) (lf 10403094675) (lf 10403094675)) (node (lf 102266259734699) (lf 112163608428616) (lf 102266259734699) (lf 102266259734699)) (node (lf 13490503876) (lf 1130496975696117792) (lf 13490503876) (lf 13490503876)) (node (lf 64877763379250) (lf 108863999901766) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 48930482233353) (lf 8486529180390187106332) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953460881) (lf 8855446078252865290324) (lf 12953460881) (lf 12953460881)) (node (lf 53331750395921) (lf 138000118513706) (lf 53331750395921) (lf 53331750395921)) (lf 3162383))) (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (node (lf 14966841503) (lf 8043699249423435006004) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893935505438) (lf 134702523547656) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018385) (lf 134705073422430) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 918820095555379332) (lf 6641602569237720039448) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15369412773) (lf 1080966172667363386) (lf 15369412773) (lf 15369412773)) (node (lf 125908377215173) (lf 134700107235348) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 720657311219318804) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801155093) (lf 9150666008041444212760) (lf 46732801155093) (lf 46732801155093)) (node (lf 792728653582860428) (lf 1008916274808094792) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 120410282221763) (lf 1130534359092019232) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 107759119564868) (lf 8121147495) (lf 8121147495))) (node (node (lf 828750302635278472) (lf 9150395803058917769260) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12550824083) (lf 8412724223781565628506) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 134701986414640) (lf 1728659) (lf 1728659)) (lf 3178785))) (node (node (node (lf 10000375941) (lf 900825487650652224) (lf 10000375941) (lf 10000375941)) (node (lf 106113677910169) (lf 119858847760436) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738289045536) (lf 1130534357481406472) (lf 35738289045536) (lf 35738289045536)) (node (lf 15504023779) (lf 675614717875765256) (lf 15504023779) (lf 15504023779))) (node (node (lf 1433745) (lf 8043618169236979400728) (lf 1433745) (lf 1433745)) (node (lf 1892519) (lf 8265096213702441074752) (lf 1892519) (lf 1892519)) (node (lf 12027736542807803314182) (lf 1130507970141470742) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110620845065368920025317422) (lf 792721502327144480) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 837755299711893532) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702699) (lf 9150666034429723279432) (lf 11879702699) (lf 11879702699)) (node (lf 130305886871749) (lf 1130525563267301412) (lf 130305886871749) (lf 130305886871749)) (lf 2105589)) (node (node (lf 102814874558611) (lf 8486403088396713525292) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819308711) (lf 8486529217773582450784) (lf 12819308711) (lf 12819308711)) (node (lf 14967005335) (lf 138004682702958) (lf 14967005335) (lf 14967005335)) (lf 3211569))) (node (node (node (lf 40133852274697) (lf 1026937272333533268) (lf 40133852274697) (lf 40133852274697)) (node (lf 8265006124671624741008) (lf 136351522422836) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1597507) (lf 1130511268005314572) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 74773770665992) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5435957257) (lf 9150485864056349065240) (lf 5435957257) (lf 5435957257)) (node (lf 101166211170440) (lf 9150611986836148224064) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729796874311) (lf 1130500273828397082) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129789796400) (lf 891813892429758502) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10671562903) (lf 8486421093999130017820) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446929) (lf 125358016593996) (lf 62126769446929) (lf 62126769446929)) (node (lf 6375989319) (lf 134701315129382) (lf 6375989319) (lf 6375989319)) (lf 3252619)) (node (node (lf 17594132414484) (lf 8412724198492798189612) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953526425) (lf 1080989262411546724) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769369) (lf 1103503967650562116) (lf 66526963769369) (lf 66526963769369)) (lf 3293511)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 4228112407) (lf 9150449850652492824628) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276715) (lf 1103464381204840456) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 1130534361910591562) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 81000833945388945089052676) (lf 1106026) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 55528894275589) (lf 116560715481146) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 1103478675661520916) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 101164465848332) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 12013723795) (lf 8486529178191163850776) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131685) (lf 954873079279550536) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490503816) (lf 138001058627616) (lf 13490503816) (lf 13490503816)) (node (lf 2007219) (lf 12348883024) (lf 2007219) (lf 2007219))) (node (node (lf 101715094462613) (lf 8855473069064303984668) (lf 101715094462613) (lf 101715094462613)) (node (lf 8855301943827497320592) (lf 8855464092651374805076) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901350691461298487312) (lf 1130534359763107882) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3293455))) (node (node (node (lf 872488965) (lf 1026906486007955484) (lf 872488965) (lf 872488965)) (node (lf 35736342732825) (lf 9150503893848021368884) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953575611) (lf 1103489669972656136) (lf 12953575611) (lf 12953575611)) (node (lf 53332622901280) (lf 138004682096744) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 253969) (lf 8412490000317058220056) (lf 253969) (lf 253969)) (node (lf 125906229436549) (lf 136351925076026) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 1103512760522489876) (lf 117111747289221) (lf 117111747289221)) (node (lf 58830449360938) (lf 828750302432985110) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 117108257235091) (lf 774704904928591900) (lf 117108257235091) (lf 117108257235091)) (node (lf 1062946280693858444) (lf 8486529204579442917448) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 119860593524939) (lf 1130496975964553252) (lf 119860593524939) (lf 119860593524939)) (node (lf 8121139304) (lf 108858631127110) (lf 8121139304) (lf 8121139304))) (node (node (lf 50029725442067) (lf 7527109346167288709164) (lf 50029725442067) (lf 50029725442067)) (node (lf 29140413874196) (lf 1026940568922259546) (lf 29140413874196) (lf 29140413874196)) (node (lf 48933972369429) (lf 138001461477438) (lf 48933972369429) (lf 48933972369429)) (lf 3195173))) (node (node (node (lf 13221666949) (lf 12885426187) (lf 13221666949) (lf 13221666949)) (node (lf 123705863938201) (lf 123157382692916) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197744825) (lf 1130488178260787212) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007331) (lf 720650714149552136) (lf 15504007331) (lf 15504007331))) (node (node (lf 1695879) (lf 102264782405656) (lf 1695879) (lf 1695879)) (node (lf 12416508069) (lf 9150539929242110165056) (lf 12416508069) (lf 12416508069)) (node (lf 127007083520195) (lf 1130514567211335702) (lf 127007083520195) (lf 127007083520195)) (node (lf 132507192058031) (lf 101165808025632) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7822230220957885309074) (lf 8412580074508629049372) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11745452199) (lf 8855392030659290234956) (lf 11745452199) (lf 11745452199)) (node (lf 112713499443340) (lf 1130534359360454692) (lf 112713499443340) (lf 112713499443340)) (lf 17249018097)) (node (node (lf 120409073901723) (lf 8265060173910305767468) (lf 120409073901723) (lf 120409073901723)) (node (lf 12013854871) (lf 1035951066711900256) (lf 12013854871) (lf 12013854871)) (node (lf 14899888278) (lf 134702925742142) (lf 14899888278) (lf 14899888278)) (lf 3326257))) (node (node (node (lf 9740205143287027277830) (lf 14228185172) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 2885984291) (lf 9150449853951027707962) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 137998105182220) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616103) (lf 5682263784414951669772) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9731940489) (lf 8265096191712208519192) (lf 9731940489) (lf 9731940489)) (node (lf 58827026571307) (lf 126456722931776) (lf 58827026571307) (lf 58827026571307)) (node (lf 57729259986953) (lf 1130512368456482842) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753663541484) (lf 891803992664358950) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1237139) (lf 8486457122796149047324) (lf 1237139) (lf 1237139)) (node (lf 11216124835161333661712) (lf 1117004865827848268) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966972619) (lf 1130525563401519142) (lf 14966972619) (lf 14966972619)) (lf 3350935)) (node (node (lf 88521223397525) (lf 9150611975841031946284) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 131956697071716) (lf 12953526453) (lf 12953526453)) (node (lf 52232909905947) (lf 1103512763743715396) (lf 52232909905947) (lf 52232909905947)) (lf 3342667)))) (node (node (node (node (lf 1106053) (lf 702645113813434392) (lf 1106053) (lf 1106053)) (node (lf 10805829783) (lf 8043681235024925491252) (lf 10805829783) (lf 10805829783)) (node (lf 1126004372998078634) (lf 1103472077786349576) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123710025195727) (lf 16845176912) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 95118293082253) (lf 16644104312) (lf 95118293082253) (lf 95118293082253)) (node (lf 12148056227) (lf 8855419042361449857082) (lf 12148056227) (lf 12148056227)) (node (lf 117111478853827) (lf 1130507970007253012) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642343) (lf 5903633724897170210836) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 7748434236364146507923) (lf 125354526933016) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26391299309604) (lf 8412697192288196706376) (lf 26391299309604) (lf 26391299309604)) (node (lf 58829979623499) (lf 1130512368859136032) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859795) (lf 130854232637544) (lf 1859795) (lf 1859795))) (node (node (lf 88520954912905) (lf 10469851164) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482931) (lf 9150621005030519259220) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 1103489672657010736) (lf 6107603027) (lf 6107603027)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 981879282806915079) (lf 1409392645) (lf 1409392645)) (node (lf 53330676293657) (lf 954862084163272756) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 1130514566271811592) (lf 12953575583) (lf 12953575583)) (node (lf 15101313184) (lf 828743704423596040) (lf 15101313184) (lf 15101313184))) (node (node (lf 647179) (lf 7379508360984463310872) (lf 647179) (lf 647179)) (node (lf 10847144907794593103878) (lf 900825485704495168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7822338331541218279556) (lf 1103472078725873686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676941) (lf 101165136740374) (lf 15906676941) (lf 15906676941))) (node (node (lf 86321931657349) (lf 8412526031313100505116) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921925) (lf 138001058660388) (lf 44535388921925) (lf 44535388921925)) (node (lf 140754200461496) (lf 1071967769371410506) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 50031738707987) (lf 7379562415175108132908) (lf 50031738707987) (lf 50031738707987)) (node (lf 1098979476296319140) (lf 8855473103149164445786) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48384216547348) (lf 138002266783818) (lf 48384216547348) (lf 48384216547348)) (lf 3260711))) (node (node (node (lf 188423) (lf 1026930675263766600) (lf 188423) (lf 188423)) (node (lf 106113677861009) (lf 125356405981236) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115288670369) (lf 1103473177566429196) (lf 106115288670369) (lf 106115288670369)) (node (lf 57181383442500) (lf 7305793433487435923464) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 927837191354318982) (lf 9150449835259330035736) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416508041) (lf 981890278997311552) (lf 12416508041) (lf 12416508041)) (node (lf 15503777987) (lf 1130525562327777302) (lf 15503777987) (lf 15503777987)) (node (lf 131957436039342) (lf 87967910199328) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1237015) (lf 8412616103305648078876) (lf 1237015) (lf 1237015)) (node (lf 16040452263) (lf 9150566957436944203852) (lf 16040452263) (lf 16040452263)) (node (lf 1695823) (lf 138001058676774) (lf 1695823) (lf 1695823)) (lf 17248952513)) (node (node (lf 981886983952629915) (lf 8265096202707324796972) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 101167016493206) (lf 1117015860944126048) (lf 101167016493206) (lf 101167016493206)) (node (lf 53332287332425) (lf 134702925938750) (lf 53332287332425) (lf 53332287332425)) (lf 3350935))) (node (node (node (lf 10268844169) (lf 119855827992666) (lf 10268844169) (lf 10268844169)) (node (lf 12013838499) (lf 8486403096093294919738) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 134699570495500) (lf 15235326147) (lf 15235326147)) (node (lf 65428391780423) (lf 6272559594774731063308) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 11879456905) (lf 8855392002071987912728) (lf 11879456905) (lf 11879456905)) (node (lf 90068884478223274941366282) (lf 9150666030031676768320) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333745221) (lf 1130525562596212762) (lf 57730333745221) (lf 57730333745221)) (node (lf 140753663541424) (lf 1071950177185366058) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 13745439023113) (lf 8412697168098940895260) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686383) (lf 136353133035596) (lf 16174686383) (lf 16174686383)) (node (lf 16040845519) (lf 1103478677137915946) (lf 16040845519) (lf 16040845519)) (lf 3260681)) (node (node (lf 87971467575444) (lf 126455380754476) (lf 87971467575444) (lf 87971467575444)) (node (lf 16711622837) (lf 15435907174) (lf 16711622837) (lf 16711622837)) (node (lf 51683154083866) (lf 138001997496390) (lf 51683154083866) (lf 51683154083866)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 2214846491) (lf 131952938975276) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 16107044970) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 138001997692998) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 106507) (lf 15033491552) (lf 106507) (lf 106507)) (node (lf 12013887651) (lf 918836585679126586) (lf 12013887651) (lf 12013887651)) (node (lf 15235375299) (lf 1103469879568367636) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 7305577262904345001996) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 8486421118188385828936) (lf 102816082649251) (lf 102816082649251)) (node (lf 57729796874249) (lf 1130493677161185312) (lf 57729796874249) (lf 57729796874249)) (node (lf 811091) (lf 1071953475720249392) (lf 811091) (lf 811091))) (node (node (lf 18143619751945) (lf 1008892085552283676) (lf 18143619751945) (lf 18143619751945)) (node (lf 106114751766673) (lf 8412724220483030745172) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750395977) (lf 1130512369530224682) (lf 53331750395977) (lf 53331750395977)) (lf 3244301))) (node (node (node (lf 1335431) (lf 1008889888475185176) (lf 1335431) (lf 1335431)) (node (lf 14966579355) (lf 9150485879449511854132) (lf 14966579355) (lf 14966579355)) (node (lf 1564735) (lf 1130496974085505032) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 16845176920) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552835717) (lf 702645111867277336) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611185285) (lf 1035930175990972474) (lf 11611185285) (lf 11611185285)) (node (lf 117111747322053) (lf 1130514567077117972) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 828750302298767380) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 29139004497941) (lf 1080947480969691160) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318390292621) (lf 119860189937736) (lf 97318390292621) (lf 97318390292621)) (node (lf 99740291233317385788735498) (lf 1130525562998865952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007269) (lf 909834883848290372) (lf 2007269) (lf 2007269))) (node (node (lf 720660063086346376) (lf 7822230229749414133804) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1466531) (lf 9150666041026793046100) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 134701986283568) (lf 14295916691) (lf 14295916691)) (lf 3244315))) (node (node (node (lf 10000343173) (lf 12080021511) (lf 10000343173) (lf 10000343173)) (node (lf 87046201075363972919787536) (lf 981883681927544884) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 35738356162593) (lf 134699302060040) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 828744803935240200) (lf 6913040483) (lf 6913040483))) (node (node (lf 81605370723245044590002182) (lf 9150395792063801491480) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503515811) (lf 8486421113790339317824) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 1103478675795738646) (lf 1630279) (lf 1630279)) (node (lf 62129856929895) (lf 747685504979615776) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 117110136316053) (lf 7527109337371195686940) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228243495) (lf 1080973869248757832) (lf 4228243495) (lf 4228243495)) (node (lf 43985633099788) (lf 134701180911652) (lf 43985633099788) (lf 43985633099788)) (lf 2056379)) (node (node (lf 87421711769747) (lf 105564659515436) (lf 87421711769747) (lf 87421711769747)) (node (lf 12819308723) (lf 9150666044325327929434) (lf 12819308723) (lf 12819308723)) (node (lf 1098995421161226388) (lf 16443179112) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3244331))) (node (node (node (lf 1368199) (lf 13422878792) (lf 1368199) (lf 1368199)) (node (lf 8264866511433774596240) (lf 12080463924) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1153027620231119008) (lf 1130500272888872972) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1099008066820260036) (lf 891787498916200456) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 5435957261) (lf 8486403077401597247512) (lf 5435957261) (lf 5435957261)) (node (lf 828759099600830600) (lf 9150593972437638709312) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166964805) (lf 1130493676758532122) (lf 48933166964805) (lf 48933166964805)) (node (lf 62129856913457) (lf 101166076330020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1252017190627065862) (lf 109961632350236) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 35737416605713) (lf 1026932872340865100) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 1130512369261789222) (lf 5302214727) (lf 5302214727)) (lf 3195139)) (node (node (lf 18143888236557) (lf 981879283881033772) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 8855473108646722584676) (lf 12416622745) (lf 12416622745)) (node (lf 66526426865689) (lf 134703328395332) (lf 66526426865689) (lf 66526426865689)) (lf 3211591)))) (node (node (node (node (lf 155659) (lf 3260783) (lf 155659) (lf 155659)) (node (lf 2080595991) (lf 9150422829054728552500) (lf 2080595991) (lf 2080595991)) (node (lf 34088820293674) (lf 1130480481410842632) (lf 34088820293674) (lf 34088820293674)) (node (lf 1126020317460381850) (lf 1130525565817438282) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 1155085) (lf 15435874311) (lf 1155085) (lf 1155085)) (node (lf 55528894275619) (lf 8486457139288823463994) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412161093) (lf 1103473178103300116) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857387704486) (lf 8191020978444014092300) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 12013707411) (lf 8855446045267516456984) (lf 12013707411) (lf 12013707411)) (node (lf 102266125508770) (lf 8265096218100487585864) (lf 102266125508770) (lf 102266125508770)) (node (lf 110514207752328) (lf 1103478676466827296) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056437) (lf 108864000032838) (lf 2056437) (lf 2056437))) (node (node (lf 396334361072533512) (lf 1026906484061798428) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 16174817457) (lf 9150593983432754987092) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192777) (lf 1130525563669954602) (lf 62128917192777) (lf 62128917192777)) (lf 3211535))) (node (node (node (lf 1597603) (lf 810733703893778460) (lf 1597603) (lf 1597603)) (node (lf 8191210140627843104918) (lf 8265060178308352278580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11732417495893935505438) (lf 138001058430984) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 53332690018337) (lf 138003608305758) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 918828891648401540) (lf 6862963498122637312024) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15369281669) (lf 12483117114) (lf 15369281669) (lf 15369281669)) (node (lf 117111478853765) (lf 1130525562193559572) (lf 117111478853765) (lf 117111478853765)) (node (lf 60480320979018) (lf 101165002588180) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 46732801187861) (lf 131951596797976) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062946280693907620) (lf 8855446071655795523656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 981897982156300482) (lf 1103473179177041956) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2039929) (lf 1071964470836527172) (lf 2039929) (lf 2039929))) (node (node (lf 828750302635262088) (lf 98967589650476) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1482805) (lf 1008926170412744794) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 138000521297968) (lf 14698569923) (lf 14698569923)) (lf 3244321))) (node (node (node (lf 11074117765) (lf 981890277923356679) (lf 11074117765) (lf 11074117765)) (node (lf 123705863954585) (lf 8412724202890844700724) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362469408) (lf 1103463281961631756) (lf 4362469408) (lf 4362469408)) (node (lf 15369789635) (lf 8781325793804024987656) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 8264979098121896673304) (lf 1695889) (lf 1695889)) (node (lf 15503515811) (lf 8412670166292385923136) (lf 15503515811) (lf 15503515811)) (node (lf 12027736546106405347334) (lf 1103489670912180246) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13503521126143666798638) (lf 8781442900588476366880) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117110136283269) (lf 9150422815860589019164) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702695) (lf 131954818023496) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 134701181108260) (lf 112713566560397) (lf 112713566560397)) (lf 2105581)) (node (node (lf 120407060603027) (lf 9150485875051465343020) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819308695) (lf 1026943867457142880) (lf 12819308695) (lf 12819308695)) (node (lf 14161600663) (lf 1130511271360757822) (lf 14161600663) (lf 14161600663)) (lf 3244337))) (node (node (node (lf 9739988966106397196292) (lf 116557293109332) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8265006124671490523280) (lf 8043645209526441345082) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4765294659) (lf 1130512367516958732) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820014244) (lf 74773770731528) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 3288604689) (lf 109961363914776) (lf 3288604689) (lf 3288604689)) (node (lf 101166882275464) (lf 125357211287616) (lf 101166882275464) (lf 101166882275464)) (node (lf 44535120453641) (lf 138001058578458) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129386946608) (lf 101166210547750) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 10671562903) (lf 918820093004709916) (lf 10671562903) (lf 10671562903)) (node (lf 11215908654132681342992) (lf 8855473095452583051340) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 137999850012710) (lf 7449731143) (lf 7449731143)) (lf 3285391)) (node (node (lf 17594132414476) (lf 1008900881645305900) (lf 17594132414476) (lf 17594132414476)) (node (lf 1515673) (lf 1117018059967381604) (lf 1515673) (lf 1515673)) (node (lf 66526426767385) (lf 1130525565414785092) (lf 66526426767385) (lf 66526426767385)) (lf 3342663)))) (node (node (node (node (lf 548883) (lf 3252619) (lf 548883) (lf 548883)) (node (lf 6375596055) (lf 105565196386356) (lf 6375596055) (lf 6375596055)) (node (lf 105015911276699) (lf 1130485978969063432) (lf 105015911276699) (lf 105015911276699)) (node (lf 1576312652513787934) (lf 16442392656) (lf 1576312652513787934) (lf 1576312652513787934))) (node (node (lf 81000834017446539126980612) (lf 868363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10773132750418740527108) (lf 8265123232001670463546) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 97926090784102505085681668) (lf 1130500273425743892) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243941) (lf 891789699013197836) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14161207443) (lf 1026904285038542872) (lf 14161207443) (lf 14161207443)) (node (lf 26941055131661) (lf 8855392028460266979400) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490487432) (lf 1130507970812559392) (lf 13490487432) (lf 13490487432)) (node (lf 2056419) (lf 130854232637520) (lf 2056419) (lf 2056419))) (node (node (lf 88520954929289) (lf 126454307012636) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466419) (lf 9150611997831264501844) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 134702523875376) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326223))) (node (node (node (lf 1409359877) (lf 85770967531548) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777241) (lf 112162266251316) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691405487) (lf 1103490769484300296) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332220182560) (lf 5460866824533992112136) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 647185) (lf 8486276976612030644248) (lf 647185) (lf 647185)) (node (lf 8412526040113556504708) (lf 7822320312737077985344) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 1130534358286712852) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177957) (lf 7453205264187376533526) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626131) (lf 9150359765465805717532) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 1026930673317609544) (lf 1433647) (lf 1433647)) (node (lf 119860459299010) (lf 1103478676735262756) (lf 119860459299010) (lf 119860459299010)) (node (lf 8121139288) (lf 108858631192646) (lf 8121139288) (lf 8121139288))) (node (node (lf 50031738724379) (lf 8043618180232095678508) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557064724) (lf 9150612001129799385178) (lf 3557064724) (lf 3557064724)) (node (lf 46734814781461) (lf 134703329247300) (lf 46734814781461) (lf 46734814781461)) (lf 3162407))) (node (node (node (lf 13221798021) (lf 918844284206678088) (lf 13221798021) (lf 13221798021)) (node (lf 106113677893777) (lf 8486529193584326639668) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 1130491476795719692) (lf 106115691323553) (lf 106115691323553)) (node (lf 1035953273856082082) (lf 101164197216264) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1433759) (lf 8412580072309605793816) (lf 1433759) (lf 1433759)) (node (lf 11208532105) (lf 116561118134336) (lf 11208532105) (lf 11208532105)) (node (lf 13893181639) (lf 134700241387542) (lf 13893181639) (lf 13893181639)) (node (lf 131957436235982) (lf 855771896036704288) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7822230218758660702340) (lf 8486367050803601473564) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226795) (lf 9150539935839179931724) (lf 12819226795) (lf 12819226795)) (node (lf 129756131049612) (lf 1130496976098770982) (lf 129756131049612) (lf 129756131049612)) (lf 17249018081)) (node (node (lf 120409073868947) (lf 918828889097732140) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819161239) (lf 8855473106447699329120) (lf 12819161239) (lf 12819161239)) (node (lf 14094483606) (lf 138001460625470) (lf 14094483606) (lf 14094483606)) (lf 3244351))) (node (node (node (lf 10268778629) (lf 14227767307) (lf 10268778629) (lf 10268778629)) (node (lf 2886000675) (lf 105565599039546) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 134699570364428) (lf 13356277955) (lf 13356277955)) (node (lf 57731273252903) (lf 5903624713299868942348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715085) (lf 8412670144302153367576) (lf 10805715085) (lf 10805715085)) (node (lf 58827831877675) (lf 1080969471202246720) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933703852101) (lf 1130514567479771162) (lf 48933703852101) (lf 48933703852101)) (node (lf 1153054011731837104) (lf 91266445082662) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1302679) (lf 954848890023739420) (lf 1302679) (lf 1302679)) (node (lf 11879702701) (lf 13691076684) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 134701315325990) (lf 16040714443) (lf 16040714443)) (lf 3178761)) (node (node (lf 88521223397517) (lf 125355869110316) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288703129) (lf 136354743648356) (lf 106115288703129) (lf 106115288703129)) (node (lf 52232909840411) (lf 1130534361507938372) (lf 52232909840411) (lf 52232909840411)) (lf 3178833)))) (node (node (node (node (lf 1204357) (lf 774702707851493400) (lf 1204357) (lf 1204357)) (node (lf 12819112095) (lf 8265042163909842763828) (lf 12819112095) (lf 12819112095)) (node (lf 1126004372998078618) (lf 1130493675550572552) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025195679) (lf 134706147213392) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 112710479126669) (lf 16643981323) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369281699) (lf 119859250413626) (lf 15369281699) (lf 15369281699)) (node (lf 125907571876035) (lf 1103489670777962516) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129454243913) (lf 828744804740546580) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1220629) (lf 1035911484293300248) (lf 1220629) (lf 1220629)) (node (lf 26391299309580) (lf 8486484168583169130568) (lf 26391299309580) (lf 26391299309580)) (node (lf 58829979607107) (lf 1130514567882424352) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859763) (lf 891817186803892286) (lf 1859763) (lf 1859763))) (node (node (lf 101715631349909) (lf 9150666010240467468316) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550840499) (lf 126458065109076) (lf 12550840499) (lf 12550840499)) (node (lf 6107586579) (lf 1130512369932877872) (lf 6107586579) (lf 6107586579)) (lf 3293463))) (node (node (node (lf 2483134469) (lf 864790093561856052) (lf 2483134469) (lf 2483134469)) (node (lf 53330676293649) (lf 9150539922645040398388) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819325103) (lf 134699301863432) (lf 12819325103) (lf 12819325103)) (node (lf 140752589668512) (lf 666607517547266056) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 253959) (lf 7527082313574408159256) (lf 253959) (lf 253959)) (node (lf 1324114368157466630) (lf 9150485886046581620800) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 8412634141899923931268) (lf 1130493676490096662) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676909) (lf 101165136805910) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516339658901) (lf 8486313007608072929308) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449485359) (lf 1035937872572366920) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 1103486373316771876) (lf 44535388921869) (lf 44535388921869)) (node (lf 140754200461496) (lf 6980042832) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85231410240267290920763402) (lf 8412580083304722071596) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098979476296319124) (lf 126458467762266) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 46734747664404) (lf 16443179088) (lf 46734747664404) (lf 46734747664404)) (lf 3309863))) (node (node (node (lf 319495) (lf 1035937874518523976) (lf 319495) (lf 319495)) (node (lf 123705863905425) (lf 8855473082258443518004) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197695665) (lf 1130494775330652172) (lf 141300197695665) (lf 141300197695665)) (node (lf 57181383442468) (lf 882780299124572168) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1187857) (lf 105563317338136) (lf 1187857) (lf 1187857)) (node (lf 12416589989) (lf 9150566950839874437184) (lf 12416589989) (lf 12416589989)) (node (lf 15503843527) (lf 134700241584150) (lf 15503843527) (lf 15503843527)) (node (lf 1080995317645164718) (lf 1071944679627030560) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10256524826167014998022) (lf 8486403079600620503068) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16040583343) (lf 119860458373196) (lf 16040583343) (lf 16040583343)) (node (lf 5436465227) (lf 1103486373450989606) (lf 5436465227) (lf 5436465227)) (lf 17248821441)) (node (node (lf 981886983818403986) (lf 8412670155297269645356) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 104465954029718) (lf 15033253984) (lf 104465954029718) (lf 104465954029718)) (node (lf 66526963769429) (lf 138001460822078) (lf 66526963769429) (lf 66526963769429)) (lf 3178821))) (node (node (node (lf 110511187435657) (lf 1117012563415990362) (lf 110511187435657) (lf 110511187435657)) (node (lf 15235063971) (lf 9150485882748046737466) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 137998105378828) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780391) (lf 6493920523659648335884) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 11879587985) (lf 9150539907251877609496) (lf 11879587985) (lf 11879587985)) (node (lf 90068884532267570048622602) (lf 131954281152576) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48933166948361) (lf 134700510019610) (lf 48933166948361) (lf 48933166948361)) (node (lf 140753663525040) (lf 891809490222497840) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 48929945346069) (lf 8486484144393913319452) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607919) (lf 8412697198885266473044) (lf 132504104607919) (lf 132504104607919)) (node (lf 1071978770998051014) (lf 1130500274902138922) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3293449)) (node (node (lf 87971467575436) (lf 1080958476085968940) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526425) (lf 9150666050922397696102) (lf 12953526425) (lf 12953526425)) (node (lf 51683154018330) (lf 134703462678598) (lf 51683154018330) (lf 51683154018330)) (lf 3342681))))) (node (node (node (node (node (lf 286725) (lf 3342697) (lf 286725) (lf 286725)) (node (lf 2214846487) (lf 136350985551916) (lf 2214846487) (lf 2214846487)) (node (lf 34638576115739) (lf 16643981418) (lf 34638576115739) (lf 34638576115739)) (node (lf 1126021967331868874) (lf 1130534361642156102) (lf 1126021967331868874) (lf 1126021967331868874))) (node (node (lf 221195) (lf 1080989263955099748) (lf 221195) (lf 221195)) (node (lf 15235113123) (lf 9150503897146556252218) (lf 15235113123) (lf 15235113123)) (node (lf 8338874188302428700867) (lf 1130491477332590612) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 7453151215494289850380) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1812127763) (lf 8412724187497681911832) (lf 1812127763) (lf 1812127763)) (node (lf 837765199746654370) (lf 8855355999663247949896) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 57730333745161) (lf 1103473178908606496) (lf 57730333745161) (lf 57730333745161)) (node (lf 811059) (lf 107764488208452) (lf 811059) (lf 811059))) (node (node (lf 48930482233365) (lf 9150593952646429409308) (lf 48930482233365) (lf 48930482233365)) (node (lf 132504104607917) (lf 8486511196778003169364) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843418185) (lf 1130514568553513002) (lf 62127843418185) (lf 62127843418185)) (lf 3260685))) (node (node (node (lf 1597575) (lf 1080947482513244184) (lf 1597575) (lf 1597575)) (node (lf 12819095703) (lf 109963242962996) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 1103478674856214536) (lf 35738356244527) (lf 35738356244527)) (node (lf 1008928926708908190) (lf 134706147213400) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 112711552966797) (lf 9150287705672744402968) (lf 112711552966797) (lf 112711552966797)) (node (lf 15369347237) (lf 8855473085556978401338) (lf 15369347237) (lf 15369347237)) (node (lf 125907840344261) (lf 134700107169812) (lf 125907840344261) (lf 125907840344261)) (node (lf 66528037642313) (lf 720657309608706068) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 46731190542357) (lf 1116976278525526040) (lf 46731190542357) (lf 46731190542357)) (node (lf 95119232770189) (lf 8412724213885960978504) (lf 95119232770189) (lf 95119232770189)) (node (lf 113813212455107) (lf 134700912672800) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007253) (lf 107758045757508) (lf 2007253) (lf 2007253))) (node (node (lf 828750302635278484) (lf 8264952087519248678956) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1466515) (lf 131955623329876) (lf 1466515) (lf 1466515)) (node (lf 1794259) (lf 138000521166896) (lf 1794259) (lf 1794259)) (lf 3277083))) (node (node (node (lf 11074084997) (lf 12080701492) (lf 11074084997) (lf 11074084997)) (node (lf 88521357631641) (lf 8855419039062914973748) (lf 88521357631641) (lf 88521357631641)) (node (lf 4362584112) (lf 137997836943368) (lf 4362584112) (lf 4362584112)) (node (lf 7181475939) (lf 7453160220494521352200) (lf 7181475939) (lf 7181475939))) (node (node (lf 1187975) (lf 98966247473176) (lf 1187975) (lf 1187975)) (node (lf 1433767) (lf 9150503900445091135552) (lf 1433767) (lf 1433767)) (node (lf 12027628456416746422278) (lf 1130500273559961622) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129856929871) (lf 765699903489130528) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 99516339626117) (lf 8043618171436002656284) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449468967) (lf 1117002666804592712) (lf 7449468967) (lf 7449468967)) (node (lf 42336164282380) (lf 137999715794980) (lf 42336164282380) (lf 42336164282380)) (lf 2105595)) (node (node (lf 102815008792731) (lf 7822320301741961707564) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416606375) (lf 131956025983066) (lf 12416606375) (lf 12416606375)) (node (lf 134154714382484) (lf 16845832296) (lf 134154714382484) (lf 134154714382484)) (lf 3309867))) (node (node (node (lf 1630343) (lf 13691314252) (lf 1630343) (lf 1630343)) (node (lf 8265006124671624773784) (lf 9150666023434607001652) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620231053472) (lf 138001058463756) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1099008066820260004) (lf 891787499989942280) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 2214731785) (lf 900803495471939608) (lf 2214731785) (lf 2214731785)) (node (lf 101166882275492) (lf 123158187999296) (lf 101166882275492) (lf 101166882275492)) (node (lf 40136939708425) (lf 1130494776270176282) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129856716849) (lf 909817290588504100) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 7822338307344378200092) (lf 10268893331) (lf 10268893331)) (node (lf 62126769446957) (lf 8855464088253328293964) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 1103492970520854566) (lf 6375989323) (lf 6375989323)) (lf 3219847)) (node (node (lf 15944730714125) (lf 9150566939844758159404) (lf 15944730714125) (lf 15944730714125)) (node (lf 16711622837) (lf 9150621013826612281444) (lf 16711622837) (lf 16711622837)) (node (lf 66526963769417) (lf 138001863278660) (lf 66526963769417) (lf 66526963769417)) (lf 3227975)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 4228112411) (lf 102266661453876) (lf 4228112411) (lf 4228112411)) (node (lf 34088820293658) (lf 1103463281693196296) (lf 34088820293658) (lf 34088820293658)) (node (lf 1826911) (lf 134703731245130) (lf 1826911) (lf 1826911))) (node (node (lf 42334217805837) (lf 15435874315) (lf 42334217805837) (lf 42334217805837)) (node (lf 55528894341157) (lf 954865382698156090) (lf 55528894341157) (lf 55528894341157)) (node (lf 55530505183301) (lf 1130494775867523092) (lf 55530505183301) (lf 55530505183301)) (node (lf 127008761233574) (lf 666609717644263436) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 14161191059) (lf 9150593950447406153752) (lf 14161191059) (lf 14161191059)) (node (lf 102266259726498) (lf 8412670170690432434248) (lf 102266259726498) (lf 102266259726498)) (node (lf 110514207752328) (lf 1130500274231050272) (lf 110514207752328) (lf 110514207752328)) (node (lf 2007267) (lf 1071965575314260038) (lf 2007267) (lf 2007267))) (node (node (lf 88520954929301) (lf 9150611967044938924060) (lf 88520954929301) (lf 88520954929301)) (node (lf 16174686353) (lf 123159530176596) (lf 16174686353) (lf 16174686353)) (node (lf 101553310987325458780586000) (lf 134701583761450) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3244303))) (node (node (node (lf 873787397950718084) (lf 900805696441352220) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1318945) (lf 8412634130898297126964) (lf 1318945) (lf 1318945)) (node (lf 1432179870104141854) (lf 1103486371437723656) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 53332689952801) (lf 1130534363252768862) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 918828892453732493) (lf 7822194189957278826520) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 99517413499013) (lf 9150666026733141884986) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907571875973) (lf 134700107366420) (lf 125907571875973) (lf 125907571875973)) (node (lf 60480320978986) (lf 1071957876316946452) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 86321931657363) (lf 136349643374616) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062946280693907596) (lf 9150593976835685220424) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 981897982156300482) (lf 1130494776941264932) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 66528440295513) (lf 909835983359918150) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1269787) (lf 7084387488397454164012) (lf 1269787) (lf 1269787)) (node (lf 3557179428) (lf 9150593986731289870426) (lf 3557179428) (lf 3557179428)) (node (lf 14698569875) (lf 1103512762401538096) (lf 14698569875) (lf 14698569875)) (lf 3277089))) (node (node (node (lf 13221601413) (lf 1116998269764829248) (lf 13221601413) (lf 13221601413)) (node (lf 88521223381137) (lf 8486511179185817124916) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691389105) (lf 1130484879725854732) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789603) (lf 828750301493461000) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302663) (lf 837753100688637976) (lf 1302663) (lf 1302663)) (node (lf 15503581351) (lf 8486457142587358347328) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106338197510) (lf 1130511268676403222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503521126143398363182) (lf 101165807829024) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 6641530511650192507012) (lf 102265050841116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819243183) (lf 136352864600136) (lf 12819243183) (lf 12819243183)) (node (lf 130305886822541) (lf 137999715991588) (lf 130305886822541) (lf 130305886822541)) (lf 2007277)) (node (node (lf 120409073885339) (lf 109962706092076) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416508055) (lf 9150612004428334268512) (lf 12416508055) (lf 12416508055)) (node (lf 14966907031) (lf 1130512370872401982) (lf 14966907031) (lf 14966907031)) (lf 3260721))) (node (node (node (lf 79791760533807327459983364) (lf 1080980467862077524) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1335331) (lf 864793390150582330) (lf 1335331) (lf 1335331)) (node (lf 5570601027) (lf 1130514566540247052) (lf 5570601027) (lf 5570601027)) (node (lf 1892455) (lf 1071931485487693832) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 8412634115505134338072) (lf 5436088337) (lf 5436088337)) (node (lf 101166882259080) (lf 1035933474525855808) (lf 101166882259080) (lf 101166882259080)) (node (lf 57730333745223) (lf 1130507970409906202) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507192107185) (lf 1071957877524906022) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1253527) (lf 9150503880653881835548) (lf 1253527) (lf 1253527)) (node (lf 11216124826914795126800) (lf 126457528238156) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449862223) (lf 134701315194918) (lf 7449862223) (lf 7449862223)) (lf 3293443)) (node (node (lf 15944663597068) (lf 9150593961442522431532) (lf 15944663597068) (lf 15944663597068)) (node (lf 2039993) (lf 15301689444) (lf 2039993) (lf 2039993)) (node (lf 12691900407449987383320) (lf 134703328591940) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3195211)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 7527172400960118521908) (lf 6375858207) (lf 6375858207)) (node (lf 105015911211163) (lf 1130488177992351752) (lf 105015911211163) (lf 105015911211163)) (node (lf 1576312102422429726) (lf 138003608223824) (lf 1576312102422429726) (lf 1576312102422429726))) (node (node (lf 81000834017453136398098442) (lf 1117024657037197319) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 10773348923200854310916) (lf 8412697184591615311930) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 97926681079912863791333380) (lf 134702523645972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 76971720179724) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013756563) (lf 8855464059666025971736) (lf 12013756563) (lf 12013756563)) (node (lf 24741897609229) (lf 9150539933640156676168) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 1103489671583268896) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 12348883032) (lf 2056403) (lf 2056403))) (node (node (lf 101715631349911) (lf 1080949679992946716) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 125358553464916) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461164236816) (lf 138001058758704) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 1116978478555529244) (lf 2483101701) (lf 2483101701)) (node (lf 53330676293661) (lf 8265096207105371308084) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691405471) (lf 1130512367248523272) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345490593) (lf 5534689829625983565832) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 253963) (lf 9150359763266782461976) (lf 253963) (lf 253963)) (node (lf 1368103) (lf 8265042170506912530496) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 1130488178931875862) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177933) (lf 720658409657204758) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108525670547) (lf 7527082315773431414812) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 8855464086054305038408) (lf 3288719403) (lf 3288719403)) (node (lf 119860593516738) (lf 1130500274499485732) (lf 119860593516738) (lf 119860593516738)) (node (lf 8121024600) (lf 1071965570348154950) (lf 8121024600) (lf 8121024600))) (node (node (lf 50029859659795) (lf 837764095804915756) (lf 50029859659795) (lf 50029859659795)) (node (lf 99517816152213) (lf 125358956118106) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972254741) (lf 134703463465030) (lf 48933972254741) (lf 48933972254741)) (lf 3211559))) (node (node (node (lf 7231862348606289805445) (lf 954873081225707592) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863938193) (lf 8855464075059188760628) (lf 123705863938193) (lf 123705863938193)) (node (lf 141300197744817) (lf 1103472078054785036) (lf 141300197744817) (lf 141300197744817)) (node (lf 1876069) (lf 101164197281800) (lf 1876069) (lf 1876069))) (node (node (lf 1695903) (lf 8486367048604578218008) (lf 1695903) (lf 1695903)) (node (lf 12416589991) (lf 8265123235300205346880) (lf 12416589991) (lf 12416589991)) (node (lf 127007486189767) (lf 137998776270870) (lf 127007486189767) (lf 127007486189767)) (node (lf 131957436235950) (lf 882793493264105504) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822230220957683957892) (lf 9150449837458353291292) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452267) (lf 116561923440716) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 1103478676869480486) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17249018049)) (node (node (lf 837756402579759250) (lf 9150503889449974857772) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104465954128038) (lf 126458870415456) (lf 104465954128038) (lf 104465954128038)) (node (lf 14899789974) (lf 138001460691006) (lf 14899789974) (lf 14899789974)) (lf 3277119))) (node (node (node (lf 110511187370117) (lf 1008926172358901850) (lf 110511187370117) (lf 110511187370117)) (node (lf 11208532131) (lf 8043681238323460374586) (lf 11208532131) (lf 11208532131)) (node (lf 13624713411) (lf 137998105247756) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 6051198665889813790732) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 11879456909) (lf 8486457120597125791768) (lf 11879456909) (lf 11879456909)) (node (lf 58827831894059) (lf 1116998268758081600) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729796874309) (lf 137999044706330) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507124990128) (lf 1071947978162110502) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1253401) (lf 9150539909450900865052) (lf 1253401) (lf 1253401)) (node (lf 132503030849709) (lf 9150666036628746534988) (lf 132503030849709) (lf 132503030849709)) (node (lf 14966972615) (lf 137999850209318) (lf 14966972615) (lf 14966972615)) (lf 3211529)) (node (node (lf 86322065875085) (lf 8855473077860397006892) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184565) (lf 1080990361923174502) (lf 136902151184565) (lf 136902151184565)) (node (lf 50033349713947) (lf 1130514570432561222) (lf 50033349713947) (lf 50033349713947)) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 810731504870522904) (lf 1335429) (lf 1335429)) (node (lf 14966595743) (lf 8412616116499787612212) (lf 14966595743) (lf 14966595743)) (node (lf 1126004372998013082) (lf 1103473177297993736) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321423) (lf 138004682096720) (lf 15101321423) (lf 15101321423))) (node (node (lf 112711552868493) (lf 6641530511643681980440) (lf 112711552868493) (lf 112711552868493)) (node (lf 125905692565667) (lf 123157785346106) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289283) (lf 1130511268542185492) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 675621313871790100) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 29138736029715) (lf 8855473066865280729112) (lf 29138736029715) (lf 29138736029715)) (node (lf 24741830492172) (lf 981894677043822664) (lf 24741830492172) (lf 24741830492172)) (node (lf 99739700883462732043010058) (lf 134700912476192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1728691) (lf 104459510874174) (lf 1728691) (lf 1728691))) (node (node (lf 101715094446217) (lf 131951865233436) (lf 101715094446217) (lf 101715094446217)) (node (lf 12148170915) (lf 1080980466318524500) (lf 12148170915) (lf 12148170915)) (node (lf 1745107) (lf 1130514568956166192) (lf 1745107) (lf 1745107)) (lf 3326231))) (node (node (node (lf 4630618117) (lf 954862086109429812) (lf 4630618117) (lf 4630618117)) (node (lf 87045020344130017658339344) (lf 116560312827956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819325087) (lf 137997836746760) (lf 12819325087) (lf 12819325087)) (node (lf 140752589668512) (lf 666607518621007880) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 385055) (lf 8412526029114077249560) (lf 385055) (lf 385055)) (node (lf 1324114368627269638) (lf 109964048269376) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8412670170696942895236) (lf 1103473178237517846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906480301) (lf 101165136936982) (lf 15906480301) (lf 15906480301))) (node (node (lf 117108525703317) (lf 810733701947621404) (lf 117108525703317) (lf 117108525703317)) (node (lf 3154468903) (lf 8855473093253559795784) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 1130507971080994852) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712106168) (lf 130849266401360) (lf 16712106168) (lf 16712106168))) (node (node (lf 85232590831888008332066826) (lf 8486367059599694495788) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9002839869819446395028) (lf 1080983764853407834) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48384216432660) (lf 16845832272) (lf 48384216432660) (lf 48384216432660)) (lf 3326247))) (node (node (node (lf 581639) (lf 109960223342664) (lf 581639) (lf 581639)) (node (lf 123708011454617) (lf 9150620987438333214772) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197630113) (lf 1103475376589717516) (lf 141300197630113) (lf 141300197630113)) (node (lf 55531914428452) (lf 882780299661443080) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1140957193) (lf 7822320290746845429784) (lf 1140957193) (lf 1140957193)) (node (lf 11879620745) (lf 119859653066816) (lf 11879620745) (lf 11879620745)) (node (lf 8486430125394151096454) (lf 137998776467478) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 87967910264864) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 10256524826167014998022) (lf 900805694495195164) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715651750) (lf 1008918473831350348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436465223) (lf 1130507971215212582) (lf 5436465223) (lf 5436465223)) (lf 1157561459784024256)) (node (node (lf 981886983952621714) (lf 8855392013067104190508) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 104465551376534) (lf 9150666047623862812768) (lf 104465551376534) (lf 104465551376534)) (node (lf 53332287332377) (lf 1130534361105285182) (lf 53332287332377) (lf 53332287332377)) (lf 3195205))) (node (node (node (lf 13490069641) (lf 14630838362) (lf 13490069641) (lf 13490069641)) (node (lf 11476983971) (lf 109963645616186) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1130534357749841932) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 828743704692031500) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 792721505079361672) (lf 116558433779736) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 90068884532267569981440010) (lf 136352327729216) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729259970569) (lf 137999044902938) (lf 57729259970569) (lf 57729259970569)) (node (lf 974947) (lf 96762929479728) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 981870487788011548) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953460909) (lf 8486484175180238897236) (lf 12953460909) (lf 12953460909)) (node (lf 44535523156041) (lf 138001058709546) (lf 44535523156041) (lf 44535523156041)) (lf 3326217)) (node (node (lf 86321998758028) (lf 1116987273641803820) (lf 86321998758028) (lf 86321998758028)) (node (lf 16711688377) (lf 131956831289446) (lf 16711688377) (lf 16711688377)) (node (lf 50033282596890) (lf 138001997561926) (lf 50033282596890) (lf 50033282596890)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p45889 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x416c6c98331205a08ac11382231c5e3384680904102fe417a820c05b1ff2402c82080c5067e0b446bc502d8b0641641a787452059417e16f8c4aa05b40b4220505d90321e8a82dcc7f0b0641648238d2b01c2402c1a7808506221d143a18323061e354c014802d007a40c468081e501221e043b187a120b6110406b822b044e14dc7178ce11c26041c2fa81bea0b7160c81690598e921d14197833306aa415a82ac5830e921d1406480cb08820e1482a832f0666415e13c830ea0ab160c3a280c9019611041c28db10886033418887470e86027c07a80f30a66387c69584691896384c80583cb00b2022c6bc83391ffd3da629c87431f4215347038df51c3e017c2af846d09c6414471785730c4e18a47b45053902e1f8a828c55f00be0844827c0c50f1e1dac826c7e7098d412e06290498f4620643c65047843a1d141a784550881160e2c18dcaa08b1d8c821c7ab04814106083805b206d409681287929feb1d1c3a28ff4a07f1d1422080db0886156c11f80c520021eaa81ec7450e86076a80ec71900c601941ed4583a02a364c80e883b1a56160c6d883cd079633846bc805b04ea0cfc16e82e30572354c62587b5006e039c0bf90298ec61dd4036483b8e8a087422884408b0740546c9883b0626354c18a8c7f009a0cdc80e87450e8634ac80582e11896160c0f080a90192076c1e683cb1a0233846bc810704ea40a22c1c05901da402c19b80890b0608ac11382231c5e33846808ff902fe40ee0839039818a40de3c790358ed640ce3cc815e8b070cdc044874508820f341e5844319c235e40bf8582a063088c7f5458381da402c02e823f0f561eb43d787630ed61db43c587790f9e031403983710b06387a80ec0cb202a364c41d834f1b620c4c6a9831518fe013405483591af209d419a83cd19c20b84625902b1a5607d40fc901ca057017415c87b50ec61dd4074900b205205fc002806ca05301740bf815d0572407e3cd880f0f7540766808107041a017465a82e1189605ec01a80e9201f05740368fe78f2e279640b877490773f9c80f883b2056403c80a90291b2520ee3a1883b201e40546c98717019208ac1138223043a38bc6708d01020e279480e502f9a5611446e55029a0523382816c44f1b95407e7f3901f201e1d14670902b08820d546c99029a0523fbe08081071fdd40ae1f48dcaa053016c3a28441066a0d640b28d79204f1e7413a90258572408e3b887bca043191c356501f8e861c5c1158227044638bc68085f5203b384c80dcfa10bb140663de80c50ee21e4a80bc7450e86402280ac74520230d54185500fa022403c6805011a01634ac10180b701661d143a181db03e607840fa8cb518fe00ec04887830ece1f2c8058d2b040602fc059874520221104221845506da36c2805c2030e8a1d0c1028207201502f605f80bd202709d415c5011840602fc05e87450e860d641aa8d791b2609d415c87bb0eda1e6c8078d0103be0404088810b19c232d40b0817d1c51403e106900d9fce3382805cce11a02402608881dea00f0db4802c0c520071f24800c8170f153ffe3a180f106da1f243b1878b018a15742af8ff693cb34046958ffd1ff2021c3a287430bea27944da82f7037e1e8c3b3878d018a03bc70f4ffd83c2078c0f28cb518fe3fee02580a89ff31d0c2b585671fef381c7d08e128e771d1c38683ef0e753fd606580fb1fe711a42204ff18e2a0b2c3464fef9fd634027f6c2ab1f3d3fae3a2874303bd3fa61e58dca9fcf0f346e54fe58e2e17527f1c74506ba1b7c06b84409fc31d243a38fdf871a1bf27eec6a70e613f6e39384a50b811cf6393873c85030a0414187209fb30e2c2344fd780f606aa7eac16f07b53f4e24485589fa31cac34f87309f9f06d40f54fcb8e523f2a7e6c361088d3f2e1cd83bc9f930e9401747398e461d4c39c4fc78e460fc439f4fc59f0200ba7e1c59b0bf53f06393859f027e170a7dfc23708913ef604085129f771d5c39183ff0e793ee639187389f6f1d1420e841f07520c227dacfb30e410df61c8837d01b53ece014802b0ca93ec604e825703f93ebe143868186ae0c222cec355060d11be2fc865b0cba1c0423780410d0209c42ce4fad86a60c227d5c6bb096215422cec59b0b3a125400c87dd102e1d827d4c01d005612ea13dc27b04f210827d3c41d084209e47d2c35506113e8e2e785c902353d8623e8f609f4315c423e85369f3f1ca41f983ba9f3b063c7cdc109029d3e667cc8e6909d639923a0c7550e813e667c78e6b09de398a000c00700020ce415d8f9786de3e563da8f93902e1f22210c74508413e4606680d704c93e3e28084e91ccd3e3603080f90336020a7c5c15f1f131fa47c3c80f0f353e161ce83ba9f07034c0174f8184f609f43904f7f98863df62b985369ef703e410d819504c53de637986fd06a23dde2bd80da9eeb1c6c2e94f738eae1d022c9c55d0b2509b60c7810902a1099e13680c904cd3dc6391873c9edf03541344f6d8e8a2ab27b5c0fd07253da6263858f1ecf1f8c7b2c8170fe93d8e1a886dc9ec315c42974f5f987617d462142a185660a840174f5d8a3617e27adc27f060d3d6638b87110d7e1d427abc71f07da3d5616583da9ea7146c2ff4f51823207627a7c5a30b4a00ba7a6c7351e971c0c1d74f4986ce1bb27a3c36706353d162c3858d16c1) (q (ReplayFast.packedGroup 6 0xbb23b6d08901ba02cc81b8fe9001635641a3805d198e42dc85e8d7d04ea27dc61480e71a1e416c67582b9020e1eec3b6879b02ba05dc0bd8d97192a11440fc826293ef002c7f49037216e42f46cb8d591afa09d4854834700ba1d243a387450e2a0b8437a868d1b5a0cb433982bb0f721dac4058da30dc627dc36590bf85ea2a9a85bd089043a343c0778da2a1671c641ed50ad88e2133a844cfe92152002c6ac834700ba1d1484480d50406088c6758087018a1e3c3b587b91b5a19cc15d826f04ea0c3c6be5089a06e002c6ac8fe9216e42f46be90ad211242ca856c275068e0174856901719d642a41a3805d0f721ef43b587710f1e1fac06282111b52427c6d150bd8e8a0d541858327088242ee1f482e6a17319fc26450b78e8a021c0448ceb1afa3fac1aa90b580520c3a859d0a9068e0174062878f0ed61ee4857c05d0e8a0ae4809826f1afa0d541875089a15e4224858d05b1a1d42be102820719d6405c66350ad857642ae3398daca06f002c7f490371b4542a63a185690ada429e6cf8fa11b39429635584710bea149281bcd5920b240546be8275068e017415c87bb0eda1e6c3dc876b0f1e319404280e50ac603141019037202e33ac1088da90f7a1dc43f5909f8ac601742e78da71b3a13a433f84cca06f080c6ac805d198e42247f58101021632540b0817d1b4d002e7f4874506b240dc82c909f0016080c22083e91b2e319c18a87490e8e1be450290a38dce1b9470d506b8dce24b2005cfe9213e40dc82c901506b201943a2906b043a20ec22083d51b2e319c22187430016156c2b1856f01b609843138e16a0d70d643a38745079611a422083d50456365c1a1808918ce0c540718dc3199215bc02d80c50f161d8c3e4906a8017022418a80e3001542867d08e00a13f40dc82c9015205942762b18d88a1370404083903119d1420e036800502b941ce40c87caa06f41cc169907306b23fbc7f49083040608ac1138223043a0b5466490371b2d426683a80c4a06f423481b5091902a1e6283ac799102a1e3a81bcc2d00b60cf40748d1319da41d40bf8107206d420e1ac8ff320e63fbc0328fe90e8e1d1422080db088611a41ea905b21060c4484847d18ee21f42848c55b0e921d1c3a28743212202cc05f908721120db43e487631012425c2bb85730df242641068cd719a61b9c3558aab03722efa84cccf719ea33cc37386ab0d9619c467f5097a12a33ec10a8cb6a12b08341088cdaa12342446cb509380121322848d08d0ab6002c16a908a80170cf43a1836d200e1f24005805b00be1d8c6618cd10f823e8417d908f8d56334a846c087011233a2845c0f101d230fa841c277009a1d2438c87170e2a1c340569085077a046c15a8f8309421992839c3591fde01947f487470e8a41cc220844307960f547f9846901b6416c8418d7f1992365c6768343041a021c2ad805b200e03c46df508999d60834663508799d2083466150839b2e420c69d508583f23fea841c3131afd420640b8796a0e70d647f78fe9040608ac1138223043a40b4044834320e634dc65e8ce51a0a352c076856f207605fc69d82db183941fe0f081e30152012c64550739fd20d647f7902d0686022410e82270456080c8398d0f198e36a42b7907d20fe30a281dc05b207541fe16d8d96a0fb016c01b80e702fe41ee0369079818a40068008774a0e73fa41ac8fef205a0874113822b04060c4c1e5907320ef03b40788d20a0e70d0c04490730f921d8c3c590759992370c02d856f018941ce1a1906b86de1b9c6df502d879635fa805c6e51b211e9e40787a69fe71d1c3a280c901ea3fca7f7c74504fe0c3a7f4cfe90b073fbc6a98d7904e201742c183110e921d1481680b3017e080c8058d2b208e36c419683550882418e2219060a0ab3e541b6502d9fde354c6bc827100ba40b482a85830e8a418c6d8834f064a364c044833f20d641cc220844f05721ee440a901d0f1e036c2ad80c4a0e7160c81683251b260cfc044805d045638bc7fc9071818a41be3c7906d8ed61ee4809506b8b06418c6d890471a56039c6259069044e1c6417183daa0d30d3c3a2837f0881418e7f78d531af209c42c187490e8a0d841968355061e00a48188d01010e418c81780ed1a5620ec6e550638e8a0d54187802520aa156c7fc80db045638ba817c33920570174812d025018940363dc82b89fdf40b42c183270652364c6d88089066e3fbc101822b044e08747178ce11a563fe402d80ed018a1e3c3b587b91fd2404c6bc49e593ca1ed27f7d02f02ee40b48068d2b20b634048318c4b00b2160c1948db1064e364c19b902b0ec61e5c3da90131af20f546708fef20cf08340ae502ba05e05dc8168583065236c48318c4b01d201648068d2b064e364c19b83110e8a1c643ba87c900da40ac1b68035088632d4220819d20cb0d641ed502fa05a160c1948db120c6312c0748059201a34ac1938d93066e41543a2902f0882098c1ac81f91af232d480980350f6a1d8c3ba806d1b9605ec1e68ce0a05f4034817505b83ea40f2815c05902ee063c03680351969403680690631895403682d83591af240b42c183291b620c9c6c98275066e40ac806506385c2372a830c36d1f2a0ae282fc8170f69416e117902d0b060ca43a38745088241061f48468a05b31fc2c19059208e34ac07080850e92) (ReplayFast.packedGroup 6 0x1d0c6b48d771f421b946b2867117ed0da607680e918310d963b6800b1fd243e488189930d56439c076836508a2443a1b2d0e721f2264c13a8fe90d560174045876d067a1d243a390130f6e1d9c3e182fb06ca0da437a8af4a1cf3fa44c986ab2216440c87c856901161db419e800b21ce080c103820d222a0c5488784510e921d1c38a86f50d1a2be41b38bf70ce631f482d8cfea22b09d402e911385f61f0c3b387b72025443e3a487470e2a1bd434691051a51439e13a902e9327442c88190f900ba3fa42b4808b0eda0cf44c9901521ce443c6858207018a1e3c3b587b9222630941708d911a6619cc13882baa227017410380c50f1e1dac3dc878b0ec61dd40bf806d000e364433982baa21f3fa43b685f7011615a487c91032216264c873910f202a426c02e833d00161d243a38715043a20ec22880cb07da098c889905b03e6318464883191a660b8437a868d1b223094372867302f6247a889c08b210e4446062878f0ed61e640b250e7a02a439a887d0152222081c843910f1a15444602e833d20164012887d01504463fac0858c91207a078402e833d20b6318401d80910f021e0c3b187670f6a1f2c15f836f0d8a28024c9d10b220643e402e8fe90ad2022c2fb876d067a1d24188905913260cb41708d91184a1b9407490050406081c843905b1a15264e82c910b21f23fa42b4808b0bee1db400587490e8e1d143a1871506aa0c3c448802904de40c4886902f01da338c37a868d1a521b943398bbb13262fdc28d80a716d94436103820d19c5442e87c8fe90ad2022c2fb876d00161d148858cc306aa0c3c448802904de32e481880ed196e0814817510b8d56441a884c7c320e60dba883c7490e8e1c5437a868d19be4416372867317ed440e00585f7216544060f081bea1ff0c4c62c4f8d808a3e3287cc00b21f2356a87dc03500d943e67f4800b0eda109487c8d0908a21d243a386f51aee1b942248afca1f33fa4005876d0bee43e46aa86ab1982016c2b4808b067a1d243a380ed040e1bd46bb86e5200a0c4c69782e107da30840bf8924a1f3330402d856901160cf43a2835506160c3c18880292062339c10688911a1203b480286e51aed224638c883b07b517de00588910bed21e66b4867f1bed17de43c800b0bee43e487d8d68a1fb20643c15005a00a0dba87dc00b1fd21d0c7d08d650ce235da87ccfe910f217dc3a1867321f23e8470850f99fd243de33f86731c0943963a18ce719ea19fc7d08cf28bef089c80b887900163fa42fb8ce70ce633fa2fbcfe921ca21e400590f70bed43c60788d6c8bef1aac8788d730b9e359433d86770d5617da87bcfe921ca1aac43c867d0cf217de87b85f70e16102c7b650f78e862f0a87acdfb0b9e385a879cc6d0b9e31e2878c7430bea2f0a872c227202e423443c8fe90eda0cf400587431aaa33a402e867f1b0a3e842e790e71b0e36342b482110bea03143c6878f0ece1dac3f787b921ca0ae2875c6c5178543963a1867f1b0a3e846c385690e921d1c00b85250d8a1be45e350d3809a02a243cc227202e3fa43b6833d00161d0c8728fa10b9e21e44488d551b1a33a46c3856f0116439c02e85cf21a5431686280c4a1cf03c46c450c58f1e1dac3dc82be91231d141aa830b061e0a648624879844e43942e790171fd21db419e800b10f2224435590eb19ce439c6b950eb8112017413a89f705f61edc874c8190f85439e7f4800b0eda439444886ab0e861c542fa868d1771224604482270b9e1d0c7d0901719ea35a4706821104ea15bc873902e90f302242e787431f42405c19e88910dce1b941b4887919ea35a4706821100ba27dc2b7901890f31d0c3558e1721d201748758878a1d315a470b808921d21dac3dc89f71aed43be12c8468a1d31e3c062821119ed22462e79017067a43a42b486ab0d96202c3b587b9112235cc876c05d13ed22463a487470dea1d0c4488bbf13ee43ae2fa8ce6a1d302242e787431f42405c19e8cf51ad2383402e89f70ade08443dc876b0f1e0314873c0f11c1142fe3a290bf17ed43963a4800b0e2a1a4c7f4876d0e8e1be48518bfea1c735a461d89f701d23e5a870c20503ca031404990df8f16205c3c050dd809e02b24c5c4f11b1524f602180a8926324c449e828f1315436e3a28aa893271d143a18bbb154e06d44c950d980c6435c0418195032207ea86bc043008a07fa86ac0330ee201c415d8775002e1d8c3f184c8a12715a42b68df68ee71fb406287730f291dc63da87bd0ec61dc43ba87eb2125434e15f8d8d0f720844868c76b219f1e3c06250cda1160cf43a28743211a33a46c28d89184a15b43738bbb154e06e4865c0c50f161e3c3b1876b0eea1f9c849d09300e1432640a87e6a18f189c2e850c5879a0b9a861c7bd10061faa860c05d00be359285ec089067a1d143a190bd0ac61b9c5fb8bbb154e0bd41b787c90ec61e2c3da80c513ee06e467350bd9ada37ec4fb856d0f7a1dc43f584cca16f0aec84fc26f061d422638b85d0a06f0f346e149f784ea0aea3b6c00b1fd2356402e8347215240dc84480dd0eda018c1139017217a33ac6be827513ee010c6d180ef1a1e065404184e1213e36a485582bb0f7a1dc43f590b7099a367285bcd5921561d0c38a8fa11b3e1a3435585f51771427e1a3909f0fd61dc43de90aea15b19fc85649f7879a))) (q (ReplayFast.packedGroup 6 0x111457c4f97a2ae103c3a2912f06ca452c675911b19ce017419c900d08823f8c06b821d0cde1b6c67182bf0dc203b47cb500da2ae103c8a58ceb2236339c19c805d0fe241641b2912f0e8e1d14221915b203a3fcc234821d01b615d467a8cf7011603c488a836d19d21f34187881504de40328adcce70672017489787430ece20ec06b82030456338c8928cfb01da3e8467a808b0ace401a8abc40f22ad45662278ceca2af456c897870d0e321c543a4874514020e0c1bf8c050882088c113915722b20f6a8adc70d0e321c543a4915114020e0c602915707ae456616882cb19fe199c5fd869517dd455e38687150e920b741f78cff0cce301c3508beea2ab1a3434785790db5103e2078f6ca2a70b441eb51518e32405c1ec90170e32453e16b83dea29b1b8436b514ba25e088c88c87671b2d45266d982d305ae34fc1898d98a28f439c6e851459ba215a46ef51318e8a0c34185802901aa3faa207d131081d450e1f483d8a2831b9c6025131a2621c3438a8749228633948a283e32281451638687190e2a1d241dd9140a28733b43a3874905ba0fa46758af906ce1bf4602514194ca0a3c3338beea263405c2129130a27f0b4c1ef513da02e1c641ec513b8432416a898c70d0e321c543a483d907be0fbc16982cb180e199c5fd872b17de1a5c399440f8e1a1c64207839714ca0f8c1de83bb226241dc80b83d8a2631c643a28cef225e44c4220822707b64444168800aa273421423450178442405a89ac7430e8a44d289bc7430e8a00cc01a8c69193644d608581f703b944ce2b585670ac2439c67a513187d233b2897c35d225b0d3c1b251198446405c38c874506c20d941ae8767088244641ed508581ea4212895c17f02f6321c82d8c4ea25333a43558cf49feb032407c8ff49ebf3d7c60b51278b12146c704511f8e8e1d242bd908aa05f041c1b547f1a02a40bc88d836106ca0d7438c87470e921d141ed82270882110c3f8857921171bf436d47f1a02e423489090c1223e037405a80e301e2362489285750af6422c6b68c7319ee385c7048dfb2026010c05684710bea1ef429c88030fe2147a892c71522471a3c36f5121866e0ce46aa511fa1820db43e688150f72447c8098d5aa23f43046aa8d85057e19d46c8511d8af6189a88dc36106ca0d74888911985963f8436b509b80b6363484d821502c9445e2388018a2230b2c7f1502fa02a0d84817836506ba20ec1e6876701ae080c111822b0dbe1b6c84686e105961d0c38a8cc11aaa34246b9868f00b60cdc0768fa1200a159c6b4510f8ad6159c2fb510d81e624f283bc10b20613fee0648ffa83d341dc0f48c4f03c6314a0f4c1e903ca320a83bcc8719c6079c62a502fa21e44341ae883b202a41dc1ae8339056e017438a876701ae08ac36f86db0dc2088c347908d098a40bc80290fb0ace36323b3c7450ecd40be1ae833900ba09d4817855b0dbe1b6c33786e11f2e27da887d10d06ba1d141018766a21b0d841b251079a3a081c6695105a21a32dc1028cb8a207080c6858205040e33a480b8cc2a1ff205c3e04aef95de43fc63050fb8e86361c7d08d84a1f30d543a2830f04de40ba871c44306e142fe13a867f058142ce40a87b8a10f330c6488c251a9f05ec0ae4bf781d2038c6064aef86320c546994aa78f5a264e40a87789017017487d476d82fe08fa3b5c7430ad215b42fbcd691f4235921b5c05b22210d960058fe90e861c543b6833d0bee0d941b58d69198243c47d0805b0d2635942b690b310163554044876b1a1220ec06c8537005640c4673820d020e44423b5c0890ada016c19e87490e8e081c37a8d770dca19c485f900486d717dc005871906d60f6a3b1c0f101890dae02e836b06ca17dc7f4876d067a002c3a487470e2a0fb43b182e10dea1a343b58cd3187638443728673123e05fc68e883b06aa361c85f90e28ed70a2c3a287431f4243dc3b589fb0546428c5538a5d11170e5c1d7476b8e863e8487b880b17fe1b9486d82f51b211d8e1b583650bee1db40058fe90e921d1c38a86f50d1a1d8c6a18d4f10161b94339832d1a6642fc4fd47638e2a1c343a4866705d20fb43b5876310160cb444586e50d8a364418989fa9117281418983191b0a31846c8867f01e6010c5f280ad0cb215346c1480b8e8a1d0c1aa830f005a14dc06b876787d211023b1c27100ba0cf43a488791c221d9c15d89fb0dca1ed4196876306aa1f24448836f01da34723b5c0610e863e8470887670dca19cc5028be520b2196407980431bc61424041476786220c4c80a8d8686d717dc7f4876d00160dac8838cc086d7002c3b683651fd21d0c38a876b1f421a4c1b587490e8e1bd44c9436b80161c543a18fe90eda0d9487c85f706d6016c3b58fa10d26022419e827520261edc3b387c305f61d243a386f515f244141b38e050cfe2fda3b5c7490e8e1c546b486f50d1a4414708436b9fd21d14887836b1b0e35a41aa830f112211041378d1d040608ac11180ed1c1a33d42b78087205d0dae02d8fe9067a1d0c38a8fa10d26440c06c83550a6e35546c2802b0ada19fc8188aef11160afc84387b90ed61e3c40580c506d61b2a881c7431f421d1438b91030881443e3a2874319a6330c1aa830f088200b4885c0d70a6d43e62fb800b21f1440e11585d8a1f30fa485950e78e862bd67d08dfa9327) (q (ReplayFast.packedGroup 6 0xcc62e90d3015235641939120a32700cc8e147878e32443c3c3503382fe039c15b820323ae40cc67591a919ca46348c98ce8a35305fc07382b70406035c06a805904e2403c8418347100634043de91c8a067080c8eb903302fe039c02c91810f2e205c3ba91a918ca00cc03651d782fe039c19c900ea35301640bf820323021e6c40787bb0f2e205c3ba80e701ae03548d4900f00da0d1c00380372366472615e91c78cde1b7a8e1c1e5012146ce6c9918d1aa546a60bf820301ce464e19f900ea2771b7c6d84c8f991e08bc15b81fd206701640bf8203206646043cb88170eea1e6c40787bb02fe039c10180d701aa0164807806d06720cfc1a38007006e415c15e83250cde1b7c6c9503382fe039c15b820301aa403c19c833f19d60c946744c8f845e0adc0fe81e102fe039c0ad820301ae01643a18ce7010e041c8c087970f32205c40a87750f4a06fc6478d691f4214cc2a68d651ada358c276803900dd323e38c85f50f0f35cc217c22b07bd0ade10180d701aa1d0c3a28223044a086415b842f206644ec6af8d731a12471c8e48d5522620c3c1888029005a077429b81e11ad2022c64784451ab246cc192880f18ba1e1c0484c8f82fe471c89d823f22da1ebc8c9880f191e1e1c89a809118b940ce112901701ae03548b891a9238640cc2b785610ad63fe48eac6df0d1237ea8e1c7430e2e02240459169a036361a819d171085e08641128223202e080c02c91691b02342c073817f23aa03143c791c3102a001481951d5a2e2035c06a8717069247646c951c3885e08648b88d0b02fe039c8145169885e08641119017040601643a1874523aa476c8b4817f1a2634548eb8c87068200cc08580c503ba1e2c0f088170f02024418a91c2a3b747542178223040601648ed8005226e05741a09098a0f7016483d51dd86820cdc6cc51db844a088c80b820301ae035402c871723aa40a406283410686377c8ecc6df0d121762814c0592051475e62a9135190d475610c91d381ce47460758d20a35345c42178219044a088c10180591bb234946c680e701120d048e880c50f161e3c40b88150f561e648d484451b860b5c6d451d1844a1d0c8e78e0d1f4238042af8e16a39f035c06a85650ad2380471791cd8d121b7a8e5c6ab1c19472615b91c7221e10bc10c8d0902fe088c6af913b04060164044834120f5471e019803518ba44d4647510f8e86443a8e2c3491b25470e16b8d0ea38311141b851bfa0fa34ca8dec4e7099110be80b822519b646ac1118ccb056e33048b88cc30682086465c80e70406016404480c50f22203c3eb842f088a332416b8cc6a37718bc2ca509f81aa1d1480982b9213e342a807c0592106200c3de82b90026001c80751b9a13e3632841c0590efa1e7484151b78ade3fe215bd01704461c6415b83dea36b34747d08d1aa3671e6c10191b180b205fc0b151af901e1f5a8d4c20300b21d0c3a2817f02ba08fc08091a8a05340a43c551ad864a31428d5c7430ace15ac6698fa119a146a60f081dca34f159c06251a5837a46048d1d0910f49415e3a28d3720ae35f28d0c3510dbd467e8cf8d00a31b09e48c6519f8812364a8cec5371b3d1f8640a87e0a3371f6c3f643258e8a0c941855199a1be0312824c409018a41240de5197818a16547b2878aa32b0d44379513b81ce037c684913b18b9464e082810319ce405c66051919afa10246cc518f893a0a828c6c74506460c328b4c17b22d1462e1e58466a2ab1c548aa5189881206f28c2c05901be46128c3c17b1931322e01980351916313c8698c94a30b0244037918393261e128c0c10702b945fe3a2822322fb0d3c220517b81120be28bcc7470e921bca8bbcfeb021608028bac219040145ce1a5830ea2e31d1447c516fa02e1c640d1907707b145b602c80e7040e45ae11f815d0f5b42443d6512b8e861d140ed8feb021608040469017225632048b4c1851971459e3fd87898fb61e22869c0f70652434a8b2d04719d523e613f8353061d22964528125025625d2452c8f9025a22928b1c4e719e14006062900100dd45864078790a2bf1d1c0c9818f08c945762cd85e50b75456e3c980c4a2af33bc80b8cca9f2f3324467d01719d9103e1cb83b0823f103c8ab8f97119e047a88dc5371ba1444e2bd900d8af217627f7c7470e92422a7c9cddf0dce3752641c30f1b01233e80b87190e920f7c1ec82c71fde0b4c1968a008edf1f047c9836c823f047c8ab8ceb1f2e33bc19d840f0e320b1c67383d707c61dbc1788357119e340467587470e921d1467b86f9150b1b9c55548cf94ca21261cb84108edf0174674908d04ea444a08fd157081e1dbc08f8ce68edf3fbc5008749065a0b4c676411fa2ae3e5c3a382b7023e04a61f48462823f339c02e915719d63e5c677833b081e1d0c3a4874522364034671915b153226dc424914b19da1ef43dc83e307da200c40a8a0b119e1dbc3e282fd19d20c3c016826f04f20ccc07a826303f2029c6418535150a04a408f8cf50a3200628adcf9719ce455c6758cef081e456c0788cf6a2b7017419d915b0852452c3de87b51006205c3c987c906de1b848ae8895018945762ad86db1a02158c67b514b80ba1d148a5515b80ba1d141b687cd102a1ee48a5d0130572427c674511b9f2e4454806821b19c5445638c83dea01b455c6758f9719de) (ReplayFast.packedGroup 6 0x1e1c10d91f7056e01648da8cfb1a4a021c07391b901ae035436f87430e2a1a3c70b8fa10aba38328dcc203018a1e3c40a87b901aa1d1480c89f7237146d68c980d701aa214c36f866f0f0e086c15b820300b21d0c3a291b519c6039c8999203061e00b413785372032022c67a5203a11a33a48e8c275203146d68c980d701aa214c36f866f0f0e086c10180590e86021c90191e923a240642b3856b236947a606a874504de09d48f45203810e464c06b80d510a61b7c337820300b21d0c38a874501ce1a3c2628fa1240609bc13a830f21f6159c8625203a03215848fcc5671c11400e062844520060dc28dec4ed0b2946b63a185670ad637447d08dcea327035c06a88530db61e1c113874523260d1419c833f1b0242e46cc519381ae035442986db0f0e089c3a28d5f06820cec6aa8d5921730e0c18548538f0e089c4298c8399060d1c1a48d5e990735e41a28dde90a746b43c3821b044e47dc15b820301aa01643a288531af234046958ddf1c5e3fe404380c50f16205c3ba87b11906364c187830b04de09e41888d53006e406403882970d3238ca641c2b71a02021c10180591ff203143c688190f861e8c06b80c90e86102413a82f906223ff40de81c1002a17d47098fa10a6e381c23b8df509ce414470f4853a35a1e1c11391f7056e1d0c4298d731bb233ec6418d8d081242e42b4856d2143428470650b99906363413a82b719f6021c10180d700b21d0c062878d0f1e206440a87c30fce0bfc3558e0d1f4214dc700846b08ee19fc8de8dec99070adc67d80870406035c06a80cf00b21d0c3a2830f005a09bc13c85371a96383401b856920320314337867f0f16380440b91ee90a746b43c3821b044e080c02c87430e8e15bc8c984672172214c04380c50f1e20543f391f9190634246af8d69240a3562641d2030e8e089c10d846701aa1d0c3a2826f04e2320c18790571a16361c902c4450bea2b7a901c56f040647ae02c80872049214e3a38787044e086c233856f056e080c06a874519ce33bc6718ceb19d21114187885304de47aa85cc7470f0e089c10d919308ce15bc15b8203011242e46738cef19c633ac13a844523d5464e2b791ad056e080c06b80590e86464c08f8ce7240642346749129018a1aac7d085370f1e4394679846b08ee205467887e72379480e15b820301ae035406780590e8a0c3c192802d04de314c0428033018a40643c5866f0cfe205c67991ef8eea47ba8c9c56f235a1e1c10d820300b2021c062878f0f22205440787e70ffe42e48fc9193240234728c9c56f235a080c02c8087018a1e3c40a87e7217247e43c8880f0ffe1e2c40b878101aa1d1490185f51b0e0c2c1928311232631ba901c2030c2d48062fa8616a3f3035c06a80590e861d1428b8537005a11ac23b830f1b0635548fe90faa17315bc8d6820300b2021c0628791101e1f5c3c382270e861c548fc8fa10d2642e28fec67f237942e606b87430f0e089c10d856f0406016404380c50f22203c3eb91f90a6e11ac7d0878f102a1f9c8fe8d091a42346c27690b8a3fb47dc3c3821b0e8e18fc3a180d7044e15bc1018059010e03143c8880f0fae47e429985391f421e2c40b87f50e8a47f42048aa9153e18bc87391ff8cfe35b28fecdd51b9e18bc276858ea3f3080c3a191f523fa37428fac409086146ae3a18745235634528f9c6ab153146b63c3821b23a546ae68e84090d5617d454c4787a3ee1e1c15b820301aa016465b8cc119b6021c8f991ab23f2330c8ff8ce1068e47d480c80e901be46b466351ff8f0e0adc65b91f719b6035c3a280d523f2330c660830b235647cc043820300b21b7c36d866f23fe406419c8383198d406680c82baa3f31e1c8fb8cdb235633048f982b7196e021c10180d701aa016419f91f919c21b7c33782bb0f7a200c3c980c523ff03ac66b51f98f0e330419f91f719b646ac15b8cb70e8647e466991fd8bea47ee3558bc2a3f347cc15b8cb7010e080c06b80590e863e84299853719a214e4015802108d611dc33f8ccf0072139c26487e30fca1f9c40b8819102a1f743b2878f092a006406285b1020a039c06f8c8119723144664819d03f205428fbc229045644528fac67319bd47ce06a874504de09d41878cc2a3e31d0c2b4856d236947ae1a3805901d203143c5878f102e20543e487b906e20aec3628af8a3d30c3c685509f8d860d923c3c78702b60adc06a91e9213e33bc4488ce2a3c7087c1158d14a13f47a48f1909f23d547be26f84e100e147b63398ddca3d7320c083820300b247b48f582b8a3db035c06a874506720cfc1a38d991b02377c8f6830aa13f478c3c3815b01ae0354448909f06720cfc1a38d0f1a1634ac80a91ed87061b6a8f5c7bd10061e740b251e982b61c6421283dea3cf09d420491e586220be284fc107040601640b2879b101e1eec84f51e38f0e056c06a87191a1222441ef51e186223fea8e1c0592385477e1a2900ea3b7102421551d993261f328d2c107010e46928b5c1e122d541e683c8072a3930adc677810702fe039c10191a980b201bc3ba88170f2e057a641c0d50e8a09bc13a8c82a06b37542818dd6a06701640394c8fa06a1e923c3c17f01ce056c15b820300b2323c8198ce7010e46043cb879b102e203c3ba87910f0e03148d48d2f238700dc03651a981ce032402c806d0062)))) (q (q (ReplayFast.packedGroup 6 0x341265eccc318a232f4917cffb23cb09cc8f2522d80b205fc0af522983ca342c6828273062e0be268ccf9314f2469415b878722e242341018059238a03140da9225036607843c688190f861d9421280d7019e1c343a187490e2e08b468c81e303ca48b40848c6b245248bc2e0849f0a6e00bc2aa826f1ff60064188847105f2361a917c1090e1a1c640a8815703260eea916c745195232b4915c62f153d48a606b80c90e8614cc0558c6f0bea31e2635c78722e229e48e291a5056e423410180530096487c6354d198f0e45c453c91c5084a469415b908d0406035c3a18d2b1a16349490f91ab1a32489e23b8536a44b0b443c35223a0fe13cc910c2d71b8d41fe15b878722e242348d2820300b229e48e280c50f1a20643d1878b102e1dd47c980c905a201c40028033006e06f4682907f18b1487e02c9218a43b1e1c8b882b72437047c8948d008a4b1aac292520d856e1e1c8b88ce904060164906520f8f0e45c468582b719d2080c02c8c6103fa079490787430bea26028e2c3412389486690880c4a42f183c90ac4c524271c5c2ec52118f16205c3ba8059239300e42738070a34b29e489dc56d0abe387a66fc17f234929e62628f930f0e45c415b820301ae0164034870d0e861c543a4874519be15ac2b2855f1c2e362467b8e1b1c12087c115822909e614cc29b8d211baa335c23b840902fe143c3328de70ab2469453c81e10cb2434c6a34cdf81ae035436d86e10dbe19bc3c382b722e2423410180590e86337c89d8d911c360d0427680c522361e3c2c888150a721f9c29984c908e2384289dccdf01ae035436f866f056e1e1c8b8805909e644ec266908d04061f9c3f48815101e1e3c3cd80c50682342c674821b1986041c0b2513b80b2035c101878722e20adc84680d50dbe19bc66f84f3227647243f387e9102a203c3c7879b018a0d04674920f9b1a483611492071985472602c84cca277016406b82030f0e45c415b908d01aa1b7c3378cdf09e6446c36d86e1237636241a090caa2371d0c3fb87fb102a1f6c3f387950992031423584710682440629b8d869f1718bc8cb4cdf8f0e0adc66f8cef079633b266fc0d701aa1b7c33782031f16377470d821d044e13b4694913b19bd3e2e7c980d701aa1b6c37086df0cde0adc3c39171211a080c02c874309e63e2c88d91c91a2a375410d8ccb020e13343f187e50fd2205c40c880f0fea1e8c3cd85910b2a057c29c862902ee14cc6d98dd108b617d48808266a3931e1c1e5821d1a25446e8f18dd9043a34927c5c4f301ae035436f866f0406016488d860f045648140bf810723923e2c26451c98012472288dc78722363764904c3cb1b85446e27980d701aa1b6c37086df0cde080c02c911b044e482489dc1072275446e06b87431baa18bc2ca87f7102a1f9c264846b08e2446a904c22f0f0e0adc11691ad8796332289dc05902fe46b27c9c787056e080c06b80d500b23e4c675913b1b320874113822b0016343c6638da90dbe47340bf81070cde36b46ce84f30ad646b60af8f89099944ee7c980d701aa1d1c3a4913b2152422c6d8513b8f0e45c47c98d7d056e33ac20480d701aa1d0c3a2913b1b3a3e846cf91cd1b6246763558aac8a3b0d042048015002e070c28e82fea2770adc3c39171211a3e4c6be834104060164062878f102a1f9c06b87431b5a13cc89d84c908d611c48ce513b81ae0354337867122753e4e06b80d50e8e1d248458f92a21f13cc865c059219542763b984cc9ff315a48d64f938f0e45c400588531f260adc846820301ae01643a1910f213a3404695919f0436087c6708e2f020e3fe4062878d0f1e206440a87a30fce070c2fa8e131f4214dc703846b08ee458e26384e71be9427602c82b70f0e3e4c005917110a6443c846820301ae1d0c904909d0d5646b4062878f102a1f9c9068cf51f4214dc679846b08ee458c26351ad8e8647c42b791aca41b102415b878722e24234101916980b203143c8880f0fae10c284ed08d04061d0c38b8d0b19d2427410d821f018a36343c8880f0ffe48048b45209a11a080c08f92091a16427410d920ba05e330a904c4091ed946b62b6821f214145267d08e0ca21f45c484691e31a2a33bc6ec821b1996041c887514788161c2a887c203235a0daa805c78722e2360415b908d01ae01643a1803704e6006417d846b0d56446a7c9c78701ae035488786db0016451c80584451f25402e887878701ae035436d800b0e8e08bc2339147201645c442982b7211a080c02c91491ffe387a8a4c2b70f0e45c4846820300b2401c3638af8a017035c06a86db1f260d9c57c83670e8a29d406b80d50db60adc3c39171233e0bd480551478e8e08bc3c380d701aa443c36d800b08ce451c8a48afca2db05fc8b65149a2e211148a48d80a28f1e1c8b880d701aa443c36d800b10a61d1c117846715fa11146ef92090ac615a42b69146a4130adc3c39171211a080c02c9004a21f1d1c3a4910f0de9481e0bf9180a127424c70385651c2548166ec8229199547de1898d80a36b1e2c0625193800e01c2887c78701ae035416586de935f111420489ae90a7477419d8d808f0f1e1c10d91b51a12039c15b8ce7010e464c101805923ee35cc88780c50f16205c3fa80d701aa214c36d86e11aee35b48dcc62f0a0a16528dad19301ae035442986df0cde) (q (ReplayFast.packedGroup 6 0x1484640d1c524511486216822b0452402c0da81e102b63e4c15b878722e2423410180c900b21d0c062878d0f1e206440a87a30f861fbc3cc907d234a3e846408d2b23c6347428e86ab0a420bf429c808f062202bc62a4c81836606d40f082291f260adc3c39171211a080c0f181e5245a320462890d3197946960f08d1b03c607946518c6d21a63fec8f28d40a0fb0adc3c39171211a080c02c80c50f1e20543cc815b1f2643ec6858cc3241e434c8df500b83c2056c7c982b70f0e45c4846820301ae03548e68d1b19a236146e781e5068231b4869907d1a8110b60ad82b70f0e45c4846820300b206c4667842d045a3fdc7f48343018a1e3c40a87992016336c9038d24a0171e1c8b8815b03620adc216822d1fee3fa41a18ccf211a080c3a185f5234a3e8468e900b19a546960ad82b70f0e45c484682031a363344805c17f20753fde3c382b7045a0f2c0ad80d701aa47346dc4cad8ef201ca216c78702b6333c8b881b1056e423410180590e86089c0f4840906820314656878b0f1a205c40c87f50f461f0c53c81bd000a004c17c82ff062210b47008e2f1f42472a216c2b70f0e45c4846820300b203143c9880310221e4440787d70f16205c3ba815b1f26032406a870d0e2a1d243a285f5191610b4221839305a2488437080710cce1b3c34c8aa2999f035c06a8743199e46dc70091cf2291333e8e68e010ac237ea656c1e10f0e45c40ad81b1044e07a41a08409056e423410180590e8603143c5878d0f22205c40c880f0fea1f0c3eb8a79199e38047178d251f42078c0f28e0d195a31e43558ffb06220bf2667c1e9068210243a185f5191610b46678d1b1f4246aa667c7470e8a08dc31e8a9e99171d0c7fb4a7982b61e1c06b80d50db647343708e011a3638148dc8dfa83d31d0c6e78dd91f4217d46e841b1a1f617d46c6415b856e1e1c8b8908d0406016453c91a502b634046748c8b068603120adc1e914f21e1c8b887430e8a46b40d88ccf1532056c1158d811bbe48943558dd082b7056c90a4ccfa35a06c40ad81e9040601648058ccf0456478c66f8cca999f46b40ad91a514f20adc3c39171211a080c02c822d1fd2333c06283432422041c6614ccfa35a333a805d1ad02b6469453c81b3201608ac908921ea35b056c8f041b18362056c0f491a514f20adc3c39171211a080c02c9205235a03149179214a35b056c0f482b70f0e45c484682030f1a20643d181bf020e46b4665520582b607a48d28a79056e1e1c8b8908d040601640dd9205018a4844917c22b245336041a18ddea4231e1c8b882b70406035c02c8743045a3fa41a18d0b198636342fa922d1b0e1e6c29b880f08d611dc3f484c709ce360a902c1e904061e3c40a8799199e183c11591e3214b48b49024ccf8f1e20543cc815b0f0e0adc1018059045a0f2c689920702b6035c3a18cdb0bea334c29b921108ee333a0adc1e9234a29e415b878722e24234101805902b6089c9028d811bbe0d0c062878d10321fbc91290a51ba1489615b878722e242348d2820300b207a453c8ddf1b020d0c06280d70e86488e29b921108ee37320d8c4c50e2e06c4911821b043e1762911d00b0456402c1139214a43f402c11387870796469415b9171211a080c02c80c50f1e20543cc8d13242748b4664500b83c207a48d28a791f260adc3c39171211a080c02c8d811bbe34541a181e303ca031464d8c690f1a434c7fd88191a7e0c443b287c32015478610f921483d31e1c2628a79056e45c484691a5040601648e280c5191607a410d821f242541fe0628d338f16205c3ba8070991729e415b80d70e86487429b921108ee33c20f4c2b70f0e45c484691a50406016453c91c5018a1e4440787ff0f1e20543cc81e91b12342c645920d1b1a327e317861283d307a415b878722e242348d2820300b229e48e280c50f1a20643e187a31f2610240de801305f20c449114c8b856e1e1c8b8908d234a080c02c8a79238a03143c788150f321e2c40b87f501ae1d0c6c48d0b09da48346c685f50c5e361c2c78c6b8a7214ca0f4c2b70f0e45c484691a50406016453c91c5018a1e3440c87c30f4603240f08c8b18d607a46828409243e070c009810505f2327c1888d19809e02a2682cd0b03c63242635cc8b03c20adc3c39171211a4694101805914f24714062878d10321f0c3d18f93019234142049225038648a40098c6b05f20c44054907f09da31ca682c1e1056e1e1c8b8908d234a080c02c8a79238a03143c588170fea1dd47c980c91b12342c27681e518c2434c02580ab1a6614e401b858f046a01ba645c1e1056e1e1c8b8908d234a080c02c8a79238a03143c688190f863e4c1b081b5244a48a46828007006e322c6998c5923c20be2682c2b70f0e45c484691a50406016453c91c5018a1e2c40b87750e8e346431f82291a0a48bc6908cb9190e13b40bd806ea45f06cc15b878722e242348d2820300b229e48e280c50f1e20543cc922e9a0b1d1c68c863f04521e1c8b882b7211a29e48e291a504060164062878d10321f0c0da8f930f1e20549129229036607843cc8d049a331e1c8b882b7211a29e48e291a504060164062878d10321f0c0da8f930f1e20549129229036607843cc8d19045234149178cb91a9e321a917c1e3245a3202682c2b70f0e45c48468203197a48b462a8d0b245e) (ReplayFast.packedGroup 6 0x3824075821100b21584062878f102a1f9c3c688190f861e8c3c588170eea03342bc8df709da3fcc17c80af037a40d600a84c69fe701648c940af83c21d241888ff3015202bc02785509fe71d243a2855518de023c5444c8f8bea0844043883b20a21e1e3c390fa90771d147048d870ac245c4187842d04de40d21c8c1b9036a06ec1c88c8f10760d747f98dd89077336c0ad87451fe63764220844322da349441d8dc2995b1b841b84c8f991e021c3a191010aea14dc23591b9066a0d746ea8cad03d146e63a491010e8615d4299853708ee1564013815b01b646b607b8feea34b0c4c3f85101991e17d41c881bb036a056c3a285211ba20d74220844322da347441d8dba991f17d43a187450812323c012802701a2034c1879100872306ec0dc83911fe640dc6ec51179c2e021c2ae91171b1a0cfc83851179c2e15740438745061643e41bf8da89fe7021c3a284091b1a45c41ab9051061e35cc706826f04f20d146a580371c2e0164075855d20320314337878d0dbe20642bc8765222e38021c8c74500c6323c8d281e906ba056c22083cd0bea1d0c3a491890aea14cc29b80db0db611dc1c88ff30ab146ae1ea868ea34b17d40318c8f0e8646242ba853708d6469419a835d197a37528d2c7490bea46243a185750a6614dc23b855900c6056c3a386db01b6467607b86fca31337441e68dba991f17d40dc80870e8a102464781b122e20d5c187826f206a41463a28357061e00b43a185750a6d40d602c8df71c1235a42bc80eb0ac20d147fbc6df1a6719bc80c4c8f881206e43c3c7870ad617d4043815b0e861d2421685750a6614dc016846b08ee156464780f5197a036c1ab8d88885b01643a28d871c1245c41ab80eb08591e1e2b585f5010e056c3a187490e8a1e1c2ba85330a6e00b423584770ab2323c65e8d89199f0d5c1874cbd810e32b607584ed20a1323e3a283350676036c18780f71af91e1e02c87451a3a361c70480e722e20d5c216c30f09da35a413c83451a860ade06280371a65056e0ad81e3843e086c38b85d282b7474c3c382b701ae03543a1815b03c633cc7d091cd2439078e0ad82b70f0e45c4846820301ae035402c842d03c6086c10e821f214a333c062878d0f22206440787a30f861fbc3ff8cad239a1d0c6568fa1197a323c83e810703861024682d1fb1ba1323e6708c8f1bbd32f687d92011b1932b66688d851b9e323e0838a798812070a0f1c42d02b60adc3c39171211a080c06b80d500b21d0c3a281e3045608a48528a79195a323c7d08cbd1a0a1e8c40c878d206a0312682c1bf0382041c2048cca997b035406b878702b608ac85282b722e242341018059197a46ac0624cad94f2078c115842d02b61d0c3a281e1195a34147fb8fa1206b3ff48a24ff79c0e424c7c9c56321cd34160f08cad14f2035406b878702b6078c11590a5045210b47c982b722e2423410180c900b21d0c062878b0f1a205c40c87750f461f0c3f78ff71a0a3e8483e81070386102468a8dd1206a05fc292800900dd41f66658cd30a3a1492682cdcf08124692656ca7901aa035c3c3815b03c608ac852822922e232f483e4a7981aa035c3c3815b03c608ac852822922e247346c28c8f1b9e102465641e38f0e45c40f18a7901aa035c0ad90a51fd20d0c81641e394f21e1c0ad8ccf085a0adc8b8908d0406016406281e30796089c7f482b70f0e45c4846820300b203143c688190fde10b43a18d0523123e848ce8015020e1494669519d9a260adc3c39171211a080c02c80c50f1e20543cc9212a313056c6dc4d058f0e08b68b88d7e83c71e4440787ff0f1a20643f787c30f4642341018743045a078c0e081bf002a34142048dcf1bbe3e842928dd09a0b1e4440787ff1a163634309862d1b15078e10180c90e8607846828ff722be373c68a8fa103c607946e88c9b18d21aac02585230a7202aa8afc7430e8a3ff62048a9c9fef34ac6ef8ffd08120c440e1801305f134163a18d0b1a0a36343098237046a2b7c8af890494f31e1c0ad8ccf056e45c4846820301ae035402c8a791fee1fec11387db214a423e3ca80c4885b056c15b878722e2423410180d701aa0164216821d043e07a485281b1199e03143c8880f0fae47d27fcc40919bf1d148ce452199b617d4669442d82b61e1c10180d701aa1d0c216822b04521484852908f235a323c7d091cd228a10248c48cdf1ff14626670856919a5337e02c8cde991f08a4115815b056e1e1c8b8908d0406016468d8cd12312041c0bf8c8ea35b45c46c291cd1979429685283410686373c8e68ddea14b45c46c08d85239a4712847c521085a08a4115815b056e1e1c8b8908d0406035c06a80590e8603143c688190f461f0c8c48fa1239a46ac85281bd0026041c17f908f19c1429621691ab0f1e20543cc822b0c1e080c0dd8409214a34528d5c78f102a1e643c39171241a342a8c4ccd11b0a373c08391888a4310b411481b50a42030c65691ab1ff33fe469551ab8f0e45c40ad8cbd018606cc0da81e11f260adc846820303c607948d585630ad2439c6698ca518de434c7fd8d43062209cc17c87c5102a1e6491651ab9916402e2ae8e1e997b43ec2b48d92995b056c7c982b70f0e45c484680d701aa01648e68e051a3633446c28dfb0a0a05fc8d287c5102a32b2290c42d045208ac3c391712016))) (q (q (ReplayFast.packedGroup 6 0x32f67f48dde836319f405791b70422021c02c8d931aaa36041a381b11ed2434484d41b1815e364c6aa8347036206dc3a180d90a6e11ac65e509b8f32426c66183cd1afd19f60db80af236e084404380590e8619f406c83350a6e11dc8f09171069a06c46c18d7d0072139c074907ea3c306dc3a1867d01b214dc01683350e8a47841a5830d23de03a40758da2a3df02bc3a181b71f421c54349853708ee14cc8db8211010e0164062878b102e1dd48e991c8a3cb19fc86251d38e8e1d243a285590df2029c8e981b5155a2aa43628ab0a393016470391c91be947860db87430cfa036429b846b066a06c465eccbd1b1119f60578f690cfa45c48f081b0880f1d0c7d087470e921bcc20351e1a2e236248db8087042201648e280c50f1e20543f38d93232619c46c84f6981d2037c0758d891b460c94639467d815e10946418743036e3e8438a8693236e084404380590e8e1d243a280c50f16205c3c0867d1ed20c2c1878311005a14d429c91e1036a2ab455486c515621be419291d123c700cc04a51e18a720c4402c80c50f16205c3c087150d261d1c3a4809723a20c9405386f923a7267c4cd86c5132947466398c5d18da13b48e7c67f21953da605791b7010e08442128c8300b203143c788150fce06c46aa867f2326362233ec08702b61d0c3a28d9306160c3c188802d04f214d46a985391ed200dc04a8c7e8cf319cc70844078e8a2ab438a8ab10d8a0bf63458aa8836f02bc2fa85f3236e084404380591c1203ac0db8335018a1e4440787d7080e361c17e912f1ba10bf62fa82fd1c25101e8db8087042238240758059066a03143c988031022384c3a387490e8a0d548b8834b1ba235a437c8d9f0dce2ac436784070cfa19e438541b78bea382407580af1c2646dc108808702b601640db87611b0e0d0c062878f102a1e643dc91cf00ca47446e8800b07aa411c29092071a3947467048e130e8e1d243a2840901b6474407e86f91b3e1b9c55851d19c121d1c3a2863f245634728e7c3431bdb37b46b4476180b21d148b8830f1ad20094016826f04f20d1c6a180c5006e1e2c80c88170cde47bc43c41b78bea382407580af1c2646dc108808700b215f426281b71b0e0d0c062878f102a1ee43b081e91bda35a48e5c3cb1b7537b602c90128ec317d47098e090e8e1d2420486f30e8a2ac43718e1085fb08441a191f4836f02bc2fa8e13236e084404380590e8a45c41878d6904de0d1c81240af8e8602bc0db8fa10aea14cc29b8e010a7211ac23b8ded0072139c70b808700b203ac2af82fd066a0d746ec820f20fd0bf62af80eb0db61b7c370866f0b223d9c8dc41b7815e383404380591c2e03ac2ae81b7066a0d6c1ae83571ae637646c6820f20e106de0578e1701d6056c02c8745036e1b6c37082fd1b1a1d8405f820f212a08146ec8d250882411c1ea84431b5235cc7cac3711f2a404a3b0c6df0cde02bc706855d01d6021c02c91bf1bb21d846f88e01239a35cc19f91d09be3157402c84711be146fe36f866f0aba03ac0438059068203143c6878f103220543d187c30fce1ee428e91b91c0247344fb8d72a37301646f8c4ed09910bf636d815b0e8e1d243a2830b061e009406d83890df906de0578e0d1c2e03342bc8e0108e213b46f88dd9036e363417e9037a06e4252656d0130f6a1dc41c8c8170cde1f2465686d685fb1d140ad844109da02bc70684710aba03ac1c8808700b21d84264866f0dae1b8417e83371b52352e2278dc285fb1574062878b0f1a205c40c87f50f860bf23b0ce0d0aba03ac04380590fce1fa440a880f0f1e1e6c0628337067e36a46b9904707aa34949038520836f056c3a284411c2e03ac043805922e20c3c6b9826f04f2352c01b80710eea205c3b08019036e445a6f8c0af0af238042768471019a15740758391010e01641078df11b1a0d04062878b0f1a1e3c40b8819102a1fd43e187e7099219bc36b86e105fb164429c851b0a7614f417e8ded18f2443e18890dc9be301643a29171061e35cc13c8345056e352a647c4f309ce37c241dc0e901be31923c3c0e90ad619d488740af815e0d7419a80d90bea1d0c3c381e91ba2375429b846b19791e1e057835b06a20cd406c85f50422021c02c87430f0e20ec7d085330a6e14e42358477191e19bc36a86e12372368c6fd8de701d215ac90c51b98422021c02c80eb0ac232f40628de10f1613e440b91ad8fea1642647c211010e323c6d18dfb1bce03a42b5918989ce432a647c211010e01640758561197a47446b2483b80b238246b480eb0ac241c23c3c0af06ae03442fa82110f0d02be0ad87430e92323c41d8c8f0db602bc2fa815b0e8a37442208ff30e8e44063a486fc9fe70df4227901c991f02bc2fa87170af215d48c485d8815f056c3a18749015e15d441dc5330a6e009c8d640af90760d0488085f504220e4404380590a42382408380eb0ac203143c5878d0f1e205c40c88150eea1e8c3e187e70f7206f48dc8e0901d603342bc8df709da3fcc05782f8907717d410880870e8620ec6478575004e14da4d7c315135d4406031839102b61d0c3a48c8f068244042ba85330a6e46b606d8477235a1562880c5f50422021c02c8e0901d61584062878f102a1f9c3dc910123731b7c33791b91bee47344fb8d68a37315848c9c05909da1332880c0870bea) (ReplayFast.packedGroup 6 0xbf262cc0591b4e331c0c1816285fb1e3c40a87b90f16205c3e4834900b21d146ce82fd06920dbc3738dfa8a330d24043820f00b203143c788150f721f9c26281b71ad221e415d8017099d06de0438059018a1e3c40a87e708e206dc26384f11ae106de2388059018a1e3c40a87e70a3106ce0438059018a02bc0ad874506964634192830b061e0c44012826f036607a40db8df683d31d0c3a3857703d2189a3b2c0fd0c8106de3c688190eca1e2c40b8781010e01646a08c6d006e06da0d9c08700b203143c688190eca1e2c40b878118b200dc6a18d6918ba11c40d94d4380b23da262cc78d10321d943c588170f02021c02c8d4318b211c401981b383660242906c349010e083c02c80c50f1e20543f38d871aaa42b46c285cf241542b602c90aca40f02bc20384250e32364c7099171240e424c904c5cf07bd481e6c99171084a320c107808700b203143c788150fce458c70385cf205e33828b1c47122c646ce2788e28a2c70164263467d8f1e20543dc8d9322e235e42128c8300b246cc13882b8880f083c043815b0e8615ec3138629080e45c41ad91cd0db636148ff86e10cfa36443f184f3102e1fd42ca8d88880f056c2bd820f080e47448b191ff0b9e42dc6aa8d8b198648160c1900ea3ff47f46fb855d1bf547f62b2855f1c11474619d83451ab1458e0ad84070af6083c0438059018a1e3c40a87e70f7219f48688d85206e0d5c8e350d18af6083c04385cf241642de3a3874906ae422a81bc0590e8a35946c28357216d19f62bd8059085a11c426784c70cde13c436f83571b15101e3a1857b0c4e1c543a383510dbe1a3c03381e98c8206c607e80da815f1d0c05781b103d23e84700867d22c6101c6ec9037219738bc86883430ada021c02c82751ed319fc80c44078812101a558c7470e921d1437386f91561101e2038e2e8cfb02bc0d88e2f0e8607a47d08e010ada021c6c691711ae60d1c33f8f690cfa376410790ca9ed306c46c680e91ed20d2c6d450cba3a21d0c7d090cb1c0147463a18fa11c0213b470b41e9836207a48b1c0eb1c2d44b63498d4b8cfe2a92192c34b064907a60d88e0d03d2352c6ec50d1a41235ca6a5c0af03620d94385c15b0e8a0d3c6a584408cfb021c0ad80590e8a45c41aa90151ae60c3c2208311068e09bc22182b90f7a1ed440188170f261f24062836d040a36a48238d2483d302bc0d88e2f03d245c47fc8d8c83d302bc0d88e2f0ad2021c1078059069203143c688190f8635cc0f48d8d0d56102413a82fe83d306c46b980af1c5e15a4043820f00b20d2406281e91b52102e20586e51c59146633f84ce88170d24062878f102a1ee43a2900505fb0c44186826f057107a63c688190eca1e2c40b87810362021c02c874506960c94185830f18f20c441378033036f478c0488519036706cc00c41b1815e06dc0d8867d05fa07a407380eb1baa474c00541e9836202bc0db867d05fa32f41a191b70422021c02c80c50f161e3c3c98817102a200c3fa87e71022102c0058d9903d2375433bc6e70be61b32205c0af236e021c10881b1036e19f417e8cbd06860164062878f102a1f9c3c588170fea102c38587431f421d1c3a28aad240a17ce02c874309da464c36291628817021c10883430be606d420586770e17375433dc3cb1b7d19de1a68059018a1e2c40b87ab0e863e840ad90d1225a19ec33b870aa2c7164429c84c708d614d217ec211010e10243a18fa122c603ac70f82fd01d61d0c7d08dfb0ce2386a17ec7150e8a0bf28b1c34122c545a63748e32a2c746dc8b4512d89da432a33ec1b1036e02bc33e9163225a03a40758dd5069e368a896c0af036e06c433e91630e86036429b847708d60cd48db8211010e0164062878f102a1f9c89680af197a01640f48d5f23fa37328b1c74301b214dc23b846b066a3e8438a869305e246dc108808700b21d14212840906be458c06280eb21ce387c8ff8aa8a2c71c54349874522c62aa455686c506f62ac28b1c78f102a1f9c8db805922c6381a33ec67d23a2480607380e901d637546d191d3a08e34828e8c1b1015e19f43a181b71f4247448e991b7010e084465e834300b203143c788150f7242fc1b28d5ea3a70d946e751d1815e46dc0438211036219f465e834300b203143c788150f721e2c40b87f50e8606dc7d087150d261d1c3a291d123a62aa455686c5240248166e790471a3618fc915520189da19fc8dd8d5f208e34228e9c08704220d0c02c80c5036a474c8f051f59b9e11048f7c44f1b7147468e88dfaa3a71e2c40b87ab02b6474c868cdcf21a2411c3178d1aa3c3056c3a2909b9abe426c22051d38f1e20543f3867f232547461a18059217e35b2868c7451b9e110482384430486346a33ec0af036e06c420490d10cf9462623b917981ee1562868c745155a1d0c7d087150d262aa43629179156119f66bc87431f421c5434987431f42381c3a28aa90cea38ca0d8c743036e3e8438b867d036245c46c08ddf87aa17620d8c0af0cfa32f40db91b70422021c3a181b11bbe036419a8355069614dc0f48d5f1b3211dc33f80e9231237326efc1b1015e19f465e81b702b61d147b48ddf19060cf41a384411ab2426e2278d5a9bbf1d0c3a2830f005a14d429c830b06223e8438a8693236e08440438059018a1e2c40b878123c647442a6832523a5)) (q (ReplayFast.packedGroup 6 0x1be485e800b1ba236643559140a17b02bc2bd87470e9206ec37c82fd197a06cc1a184ed0ae615dc2ad8087035e016438a87450d2642f4355909b018a06e455650bd80b2367c43c90bca1371e3c40a87e719bf13b402c90ac83770bf40578573213606ec8e58dd0837706ec17e80af0af632f466f81b28377426c057857301b20bf40ad8745036a06ec8668dd10882411c1ea84431a3a45b466950cd8ab6021c17e80af0af632f40d9834300b206e485fc0c50f1e20543f384ed215b11c4263509b85fa02bc0d9857301b2056c3a290ad21363744220844f1b75426e057857b0aee1c5434982fd197a03640ad87450d562a9433f909aa15b0bf4057857b197a06cc1a1855b01b2021c02c81b9018a1e3c40a87b9217e47820d9c0af0af60bf40d990ad22e2002c6c050ad815e15ec3a3874903661be427682fd197a15cc2bb855b01b206bc38a87450d2611cc1858311036e06e4816d0db0cfe2ac46ac41b78a32021c02c81b71b3e2a2637390048a330cf41a38d5888e701640348d7d1aaa19fc86641b385fa06cc8b8902d1b0106ce17e80af0af632f42b985770ab6021c02c87150d2611cc544851903660c946c08d55208e0d1c85691030ee506ce17e8c690366411c1028c548a331d24046853d0aaa1462544c87921b514663a28a8888e70bf42ad80d9010e056c3a281b9036a146423981b3064a3604220844f1afd06ce17e80af0af632f42b9855b18c206cc62e451985fa02bc2bd8cbd0ae6156c6c38d6903670d1c0d94473806611c429e80930f0a20543f3851885fb02bc0ad82fd01ba03a40758da308e629ec896921ea24743d41ef4a7b8aee37ea239c2fd01be03ac63980e91b46439c20480dd02b601a43a187150e8a1314239912d1b06448c70f86930a6635b42a6867f191e143453d512d80ca0d3406d4473815e15cc2395123898a360c237ce091c3e1aac23750e798e60c946c44d838e2a448a239c2fd01d6037c07480af1a8238246d18c73064a3fe46c4446f898a1c543a2912d1ad90bf6057815b05fa0d0420484730a2e15cc8fe922b08de489487387c18e8e1d242b18f93191511be3a180af0ae614dc23b8fa11bc2056c313862908d614cc29c85170c1e021c6b28d830d86439c13a803900b213e403887750eee1de440b8819102a1ed43e087df0fee0aec17f84970b2e192434a846e9b07145c6c1522ba3fa02bc0ad84730ae60bf43a387490ada157c70f8de706b648948454de78e8615cc29b8477068201646b68de70072139c0388775102e1ed4809522989f2163a912c7430a6e11dc01385330e920d348bcd17901b547f62398743015e15cc29b84771f42056c31385330a7211ac17e8341010e083c02c80c50f16205c3fa878f102a1f9c8fe862921ce37fc281858ea3fb016464784c688e70bf410780af08e6156c8fe92251bee173c6698e0b030648a48e68e130ac638228e6c35b239948a66698341201e35a2912c0af08e647f42ad85690aba487c70f835b23a9487e2128719154f48246fd4a6f888a29ba039c073154e0912239c2fd0682083c057808700b203143c788150f3211cc90f8ff91bee173c669810702be060c705521f88e60bf41a08087041e0164062878f102a1e643c588170fea02bc6b19215243e48863a1815b0c4e18a41ad8e05223d485602c9215020e057c0c18e289c0b0d348ea91cd0db61b842ca85051c09487e05782fd0682021c1078059018a1e3c40a87b90f32404c660521da1ea335a90cc0591a65485670385cf19c140be1078087205d484e03381e89fef01647fb4d638aee15ec703447385fa0d04043820f00b203143c788150fce02bc3078d631ff2484423984c6a42313c4705447388e617e2903c059237b0024038513b809a02c26b1c0af0e8e1d2489d91bd1ac6384c2bd8f9386b6422a6b1c2fd0682021c1078059018a1e3c40a87e70f1a20643e187a30a3a358c1ad8f92a37b0bf41a08087041e0164062878f102a1ee48de8d6913ee19d470851bd85fa0d04043820f00b203143c788150fce1e3440c87c30f46147426384f309e2389289dc2fd0682021c1078059018a1e2c40b87f5015e056c3a1913b069a358c709857b0db6189c3708e090c5246f26b1c2fd0682021c1078059018a1e3c40a87e70f1a20643e187a3015e147428c8d62a277131405787152276384c2bd912386a2448a89dc2fd0682021c1078059018a1e3c40a87e70f1a20643e187a3015e147428c8d6306a23e4e8d984c69ac701646a084c7099e13c433786df1c5135062bd8e1e8a3301646a042fd841e02bc04385190a2e0bf46b190512276360e7c98c8a9ac7145c87d898b8abe362217ec7430ae614dc23b846b005a3e8421280590e8a262c8b89051061e320c1a580c50f161e3c40b88150eea1f9c8e48d6305fa35926b1c059098e133c273867f1ac5262e3a1815b0ae6189c314853708ee11ac29985390a2e43ec6c1898b09ce1f8c40b87f50b1e362228cd2070a32158c2b48e088a33481c1a4820f015e021c02c80c50f1e20543f387990a3245c46c38da7241f36142e78cc3020e057c0c18d8a9b4f45c4238898a9a8313b4263498b80b2262c2634519a40e0d2410780af241a06cc28c80af041e0d240438059018a1e3c40a87991a82330602c8d650b9e3304083815f030635c26a0c34900b2031421287192412) (ReplayFast.packedGroup 6 0x21c0ad867d10f2184c3158d8b06961d8488f851f0b122f1a6bbc7430e2a1d147038693177a2a745e1887f0d8a10245e38d850696447a63ec0af02b61d0c3a28d8306a21b6c36f80671f421b84337911f213a31f46bb8d550a0a102426c8a7698fb083c057808702b601641a280c50f1a20643f790b90a0a384428f853d18fa03dc06d50b980b203143c588170eea01c40039018a13b083c04380590012005484e8d731aee14146aa90b90682031288fc74506160e261c480daa17302bc043815b00b21e2c3c6881710321dd43fa87a300de16548dd81bf02ee18a468481e101fa099284ec017041e021c02c834520311fb621680af010e01643a180d90ab61fb46ec8dcf04223e842bc8dd1190632f4062878b0f1a205c40c87810fde3884004909d23f6360284ec745064a0c2c63483110a7a0252710c5250a3e360429e832518d137d63a1874910f2184c2c2851f16ba43ec192855490f338346c6851f064a14f463c47ed885a016405787ed0ab6021c1078c83018a21e43c8880f0ffe37d4281820f0ab6185c7104df58e8602bc3a387491bc237d45e18b2509ae2ef436286f3178d37d63c688190fde1e8c107855b019a02bc0438c8b0cfa147c20485390a7614f40e08df518fe078483cc04f015537863c588170eea481a43cc0d9015e1d0c38a87451c0e1a4c54e8bc3177a10243628d8521722f1a3f6c20f0ab6036404387450aea15e46fb8d65068a03143c5878d102e20643c087a30f861fbc2be851f001214743c4cd85064a0c2c6368311012915f61a280cd010e14e429d853d1bc231b4192804f1b0a479c056442d810e0164262855f09da10b46c18c830f123764108857c8f1313142168d83190613b42af808700b2083c2bec0c50f1e20543f3852d898a131c266846b08e2450443c8e12885b13b42af808700b210b46ec8d5f042214b465e8c830cfe4272296c55f015e021c02c85751ba211c42968df10cea3772296c7e50fce206440a87ef0f1e147c062853d067e31a41928d80885b157c262808700b2083c2168c830afa03143c788150fce1e3440c87a30f16205c3fa8775041e0334276855f015e021c0ad80590e86131c266846b0012005429a806f038606fc29c8177081207842c7867d0c5208d433f82651a1110b62ba820f01b213b42af808700b21d1417e80c506820d142168d5508e20c9418584c718ba0c443f6853d0f12478a17ec0590f1a1e3c40c88150f461f9c26381b3841e02bc043801508e2070c204842c815f0bf490080af0a5a06cc8f78359223e002a0d9d0790e8602bc0ad81b30c4e0bf48e5509f8e8e1902296d2130a5a427c29680af02b606cc915452da4261b0c29682fd0e86373c9178fa12289484e83c8743015e056c0d9862705fa32f48e591fd23df0bf483c8dd4a3971d1c8e58640a0f314b40d982fd20f247bc65e8563243e002c6cc833d2425487e0d980af0e86056c31390790e8e0d3490f82fd036614b483c91ef197a158c8529212a3df056c3a387490e8a0d6c8e686db1b9e11048f786fca0f302bc0ad81b305fa41e465e8563245e48ac1b2522f9906484a915c7430c4e1d1c90fd0470c81484e29680af05fa021c02c92119b9e173c6658dd7020e08340c19038a0f306cc05787470e9242f483c8335211541e605782fd036642f4296874323fa373c83c8fa10aba37428fec7470e9247d61ae908aa0f314b405782fd010e01646e785cf1996375c10681830a0641e285ec15b2137360c1a892128a5b06cc17e90bd0a5a426c7c9800b1ba93e4e3a387491f25426e29690bd05fa426c1b28dd4a24b1314892509b8a5a13140d9909aa37b03143c5878f102e20543ba87e7237a131a84dc2fd224a0d746ea452da17a1d0c057815b0366189c31482fd010e01642af84ed0a5a45c48168cbd001636046cc83430dce16543fd87db0f2a03140dc8ab0a05b0d6c7b3452d89da157c85e8743015e056c0d986270c520bf4043805923c232f428c902d0372031484d852ca05b131438a869320594786276855f00b23d9c19a835d06ae36046af827523a6131c2358471228237428e9c7e30fd6205c40187f50f7a165415d86e10cde1b52866c1af040a44141ea8d14a17b06cc057874302b6189c85e87470eca44b27b3c55f0db61b7c370866f1ecd42f626281b305fa021c02c8d83197a15b485e90cd1ae21f9c40a878f018a08148e591d31a29472e8238dd49ae315b426280591ae211ac238914110f2484426651418e8614da866c3471ad935c62b68059098e133c278867f1ae142f617e84c50366360c65e856d0e8602bc0ad86270c52021c02c84ed219a14b485e867f2282357c1a19047018a081468450bd80b206cc057874302b6189c31482fd098a360c65e84ed219a14b42b687150d26021c85e90daa28313143a1874510f219fc29b8d55005a45ca7b3c4cd1ece1652296c56d098a1d0c3c5878f102e20543fa87e70b1e131c266853908d614b443c50cd89da0bf426281b31b0632f42b68743015e056c3138629010e016423884c70fc61f9c40b88150fea1e3c2c7851b1eda42f60dc80c5066a0d1c8f041b385fa02bc2bb857b0366373c1b2815b01b21d1417e80af0aee47d40d9c2fd015e15ec0d98dd506ca056c06c874505fa06cc6ea81bb8882113c6df41b385fa02bc2bd8cbd0ae61d1c3a481b30376))))) (q (q (q (ReplayFast.packedGroup 6 0x1d0c3a28a9d0c2610243178d0a852b08b40dd834d00ca02bc0ad842d052a06c468a42958c1e0a52216c1bb069a08b436f866f0db61b848b8806502b606c427684c5015e021c02c80690e861d14296842d1a16031420481b314ef29dc29985370932143a296d11b237508b60dd91710a5a109482383cb219a0f5411687ad1fd231b604380591afe0d0c062878f102a1e64664918102fe344a3d6c5791b711e263d68244845b14b40dd83d5084a411c8669171010e016427687891fd2485c6368573045a0d0c062878f102a1f9c3cc8d328a4b11c42924d33898e0054238816519a508b60dd83cb045931b68658d8c8f131c5c29681bb07aa13142bd85d88a5b1e24296820f0e1615dc6e7452d8f1206ec8b8852d015e1d0c6368d059b02373c65e8fa11a0931b60dd91710a5a32040438059018a1e4440787ff0f1202bc3a187450c2e3ff46c685771b091e260dd8789041e31b23c4c1bb22e214b464080af010e016406287890f1a20643f78d331bb232f42b98dd108e23882699c1bb22e214b4640808700b203143c688190f461e2c40b87750f1213b40578d330812351e0e1800500e134ce8b88d8d0ae6337e3c788150fce45c46d38d8698db0b5c6d94789810e01640628791101e1ffc3c4452d837645c405787430e8a15ec2bc870b0a5a2a9e6e78ffd1b091c2e10782111bb114b604380590e1603142968aa7068236ca553c1bb22e214b46bf42958e8e08bc317863f05291c2e296857509da0bf46d9452d85ae06ea216cd150682342a14ac743176106ce3c788150fce1e3440c87a31be246e40d98dd08377056c38c8745052a0d3c220844f07b606ec2ad842d0e16360c2e7852c8e173fa48db856d21e910b62ad855f245631f20ddc1bb085a0a540ad922b0e1510b621681bb852a1d141a7815b037510b621682950e8a0d3c0ad8441089e407438581e91b711c2e63390470e8e18fc553870a98cf056c1a787450882113c8238d12954f02bc3a18a7b8c5e2ec2216c29502b60d3c3a28441089e411c21682051a2510b621682951fd21d141a7815b0882113c6ad808700b20d1c8f2442d82b60a541a787450882113c6df8295208e15ec43c85790e8a0d3c0ad8441089e10b46dc487984220814692442d852a1d141a7815b0882113c6ad857b052a1d141a7815b0882113c2168dc28f630cfc809442d852a15d43a2834f02b611042278087085a0cfc43c8dbb08e21ec46f848798e8a19bc33a86d7070e0c2c6c847b18e8a0d3c0ad8441089e02bc04387e510321fbc28f853d1afe0c94633442d89da0164062878b0f1e205c40a87f50fce1ee421691b9002e0b02216d047069e19bc33a86d71a521b848dd4295885a375421680af02b61c6414a855b0f62426c553856d1c3d1ec62ad87430a5a46dc717856d0ad245246bb452d8ab61d0c6c18fa123f2385a14ac295085a1ec4107808700b2056c84d8c83018a1e3c40a87e70f3214b46b8860f205e4872296c059242a46cc29647b1815e1d0c38a85770af6350453d88791ad915f633f8bbc852b083c0438059085a0a542be8c83018a1e4440787ff1c2e083c3c4c0af0c2d15f60ad8d8306a21b6c033911f1ada36241a282751fed0a56107842d015e021c02c87430e8a03642be8c83018a1e2c40b87810eea1ec454e84091b12439c8c6830f061600cc6a3801f005209bc18891c3052a02440bb83ad024a07840a78ca88afb083c216808700b215d42bc8e091ada37ec2388345018a1e3c40a87e7099e19d470d442d885a15f42ad855f0ac6157485e8c8a8afb15f46af842d015e021c02c8789217a320c65e92110e861c5426288798cfe1a4c5de4789815e021c2bb857b0ae6373c65e8dd10cfe11c46f88e210fca20643f7457d885a056c2be855b0abe158c2ae909b191515f6107842d015e021c0ad80590e861d1c2be86272136320c062878d0f1e206440a87a30f861fbc3f387990cfa1e2490a80671f42173c817907d0c8234cc90647ed8696036a3c4c74302b6426c043820f00b203143c788150fce19f43c688190fde1e2c40b87f50eea189c3148e071bfe140c2c785390f1214cc6fb4789815e021c903853d0a4a31b41928d848cfb0164276852c8afb083c216808700b215dc2bd8573190603143c788150fce15f46b28cdf1ad115f6043820f00b203143c688190fde1f0c3c588170f0215cc2bb80d9015e1d1433e84ed1ac637dc2be85230a3e1aac00487888cfb021c1078059018a1e3440c87ef0f861e2c40b87750af615dc2b980af0cfa37dc2be8761a40e147a33ec087041e0164062878f102a1f9c3c688190f4602bc33e8409206a070a33ec087041e016406291cf0cf910b6057808700b21d0c21687ed18fa1d846ec8d5f1b9e08440338fa11ba237846418cbd018a1e2c3c6881710321dd43f78e2108d6005c90384e110f137860ad83510db61b7c88f866f1bba3604282833f217131f63a185610aba42823b0c20f0fda10b4057808702b601643a1874518fa320c0628791101e1ffc6bb80670ec235cc54e8613081218bc6aa8d091a670d2c0d847618e863e84043820f00b2031405787450ec234cc7fe8791101e1ffc3c688190fde083c05780871be934ce2708067010e083c02c846b002e21e669984de8ec31d0c05787451bc23ff43a18fa100ce1e4440787ff0f1a20643f7820f015e) (q (ReplayFast.packedGroup 6 0x35947008339042243e4062906f1b090bf66ce857923f906de0d981b1015e1d0c3a281b722e23e4c2bc8aa6836f06cc0db820f041a1c2c6e7822d8b9e332a0dbc1b3036e0bf40d880af010e01643a1822d1b9e357c7d090b7067237446c080c504ea1e3490c88190dbe1b543d187ef01961b848028311062a0c4c6348d3f009a02b4054853903c2148c17a81c0845b06c43a387490dfa021c02c81b3036e0cec062878d10321fbc3d1878b102e1dd417e80af0e861d1436a822d081219ec0e18a9b002a004c2c392190a3e17da116c1b3036e0bf436d8357045a14146c842fd810e01643a280d90af615e43858d651b9e0d14062878f102a1ee417e866f0dae1b8480283110616404c6c242fd9aca01644fb9036836f06c404387470e9236646ce820f0af242dc8e68d7d1ab2474413a92190dfa1b520d9c1b1015e1d0c38a87470e9213140d986f9036e002c2c18693037615f46ac41b783621d1c3a481b30df202bc23991710a5a06dc10781bb197906de0d9847322e2320405781b10a5a06dc276808700b21d0c062878b0f1a205c40c87f50fde0bf465e8d810dce14942c88c6b1ba10bf60d9847322e232040438059018a1e3440c87a30f16205c3ba80af03621d1c3a486f90a5a13b417e84090cf50bf63a182fc88e706c43a3874903661be40db80af010e01646418473018a083c65e81bb1b3111ce3c788150fce19f20ddc6e70a3106ce0db81b10e8e1d248fa81b1036e3e4c0ad87430366083c38586270c5247820d9c4ed0362021c02c81b323ba46f20d9c1b1037606cc8e883391abd06ce0db84ed010e0164062822d20a20d5c8e381b2845b021c02c80c50f1e20543dc878b102e1dd46aa8071000e0ae20ddc1b11b3235f482881ba836f06c405787430e8e1d240db9171045a002c37c852d08e6083c3858cbd1b0215cc37387799ba21aac5df4473815e06c40db9171045a002c3a387490df214b464084ed010e01643a180c50f161e3440b88190eea1e8c239867b08120adc65e467b815e021c02c8d468a5b1d0c3a29191153911ce3a387490df21d0c6be82fd9b260ade3738bc6845b06dc2bd822d0e160f5484a422d8af606dc26287171bbe15d40d8808700b208b48ee80c50f1e20543f384ed00b20bf48568dd0845b15d40db917109da08b20dbc4ed036202bc3a38749056e1be41b981b7041e32f428c86e708e6366228cc743178d11ce02c8d590a5a19fc3b841b783620adc1b281b1056e0dcc0db84ed05e206c41b980af08e6457c6af4473810e0164062878d10321e8c3c588170eea02bc0d790b900e219fc0028cbd233e070a1b9cc830a32160a0dbc749036203643a281af09da0adc239830b061e09e41998311005a021c02c80c50f161e3c40b88150eea1fd43f383730cf606dc8b18e128cf713b426287430a6a14e42a685910dce4722239c4c50e2a1a4c3a387490df211cc6c943739ab2415c6d882711a850ade06c84ed0362056c02c87450af60adc05f82110e1635cc6d4844108860dcc6568d8c86e703643a2830f061609bc1889060856f06c415b82f106e60e46890833f1ab10dce15b8575010e0164062878f102a1ee46f6808700b242fa15bc74501b2056c15b8441088615d427681b1010e01641c8830f061609e4188867b18da0ce46b48d2f006e01c43ba8779102e20543f187cd1be20dcc337914c98db03640d880591b3e415c238803714f301c453bc775102e1f8c263467b81b21d14276815b0882110c1c8830b06220164062878f102a1ee4803852da15e35621c8c0591afa355419c80c521720e443c542b78aea036427681b1010e01643a2867b0a5a0c3c13c81bb1abe366469f8339056d06ee27681b1010e01648e881ba8cf715d406680d909da06c4043805923ba03143c581b3102e19bc3fa86d70dc2164417e85391ba2366429e853b200a31a48878dcc8a5b15d4116c1b1010e01646be8d81067606ee17e80c48363056c0dd806522e20d340d8855b045a19ec8ea8a77197a15a42964a77a36e02bc0ad8a7703d237ea33dc22d0ab61594296d2251c1108b62ad855f0ac6157464591cd244a37da0d8c1b1037619ec11642958af6385a116c1b1037645c405787430e8a37547fe8d88836306ec1a6806502b608b414a820f0362433214ac2950376056c1a6874507aa11041e59047084a08b48b88c6d197a10b67f986da852b08b40dd834d00ca021c0ad8059052a4294062878b0f1e205c40a87f50f3210b42968a791bb207a46e74a79869a45c403280af02b61d0c3a28a77242a489453c840915321aac0f48df694f301649074a778e861d147008d8d1c5e3e8420491f31c1914b68e692211c0110b60438059045a06ec1a68295214a03143c588170fea45c405787430a5a10b4682452d845a06ec1a6806502b64734702862f0362346a14ac22d037645c4057808702b6016427682950a5a3204062878d10321fbc53b8d81197a14949128dd094ef1e3c40a87e70f1a20643d181bb015e021c0ad8059244a131c66f801514f114b627684c503760d348b88a770a5a376253bc4ed02b601643a186270c5240b2296c0af00d21d0c3a28d8d237e102453b8e0c852b08b40dd9171015e021c02c8743052a3204062878d10321fbc2168d81197a14949118dd0885b08b40dd834d00ca056c0d88791101e1ffc0dd9171015e) (ReplayFast.packedGroup 6 0x1eb23bcc0d9015e047c0ad87430e8a35042b98cf71c12077c3558029061e362233dc4c503d202bc38b87788be7405c1ef41e9836202bc2f981e90a5a19ec8b891c5045a316233dc0af0be607a429681b11906322a0f4c0d901a602bc08f815b1ac607a42b9867b0d5637da645c0eb0ab603640ad80590e861d1462c901703be00a4080810b061e1eb428b8fa121f633446518c67811205ec81c47ad8ab602bc08f805918ce0224062878f102a1e6463e86ab0f5a334a63ec05919c231b66a78cb498cf156c06c805900d217dc04580c520ea421a62cc0eb0ab60364057811f00b21d0c3a28cf31a023e848948cf5231a0c94185808b19ca314c18880c5006e14f486f80948be706c48a885f2954f405c88a498b8426338466987738d56330a2f9c0eb0ab602bc08f80591a020d243b99171211a44a42b9852d018a1e2c3c78817102a1fd43f385f28ee702bc680834909da03ac2ad811f19ce19fc3b991290ae61d823b9c0af00b20c9486a8c528ec302bc6808ce70cfe131438a8693069203ac2ad80590a5a223c062878f102a1f9c8c941b1815e056c3a1874506a22a6c0d88cef1baa40f40ef802302161dcc057915719de1d0c3a2815b03be042c64d817b226e01642ad85750af237446e784710ec106c61a880af02b61d0c3a281b1154e06c41a8815b18b2262c6c18c6700ce07a463e498b86a2262c36d4c6786a206c436d86df0cde2a6c057815b00b21c646c1806703d2447c29683df202e339c1a2920298b30d4436d84c51b06262e0ad838f225906c605787170af615e44c581b10ef31de467b498b815e15ec29685790ab62a6c1a880590cf602241a080c50f16205c3ba898a836302bc2bd85790aea1c5c0d88cf50ef3405c2ec41b18ef206c4116d0170e320b5c1ec41b18ef245c4057857b0a5a156c0668a9b06a233a41a0822d036214e429d853d0cde33c462986d7009e0e0c0564779815e15ec29685750ab62a6c1a8815b0e861d1462c8d690bee33d41a280890ef13166057857b0a5a156c1a8815b0e861d1462c81df00520c3c633834118d70d146aa4c6788e2022c2768a9b00b2413a62cc0af0af614b42ad8a9b19ce0d140d88bb98cea33fa553ccf7153b40f40ef802302161dce3b980da953702bc0ad80e701be03ac6908c7320b633da53bcd4f1951262e057815b00b21d0c3a28cf3202e077c668810b19461fbe01a817b00d91eb66a78ca48ef3405c0ef8cd302020daa3b9c0f701fa08023b0c4ed14ee01ba33ed0530ee915f6057815b0e861d14677857d1b0119ee057815b0e861d14679857d1b0917de057815b0e861d1467a8d870afb42d40ef452d8426085c66d901719f508b604584ed00b206c4062866f0f161b5c40b86e1235906c602c808b0ee637c2057c1b101d203ac6d180af0362039c63341b39abe32f43a187150d26373c33f8bb8815f02bc0d880e901be03ac3a187451b4637547fe90e6836306c40d9822d06c9147602c8f94845b06c411681b30ab647f20d9c1b30a39101e2228a6c8367101c116855b036606c43a187191baa3e4c2968dfb1f4238242b391228a5b06c4116855b1f2606cc2b2856b1c12379c70b4407880e1472292c3ed07ad147611681b30e86387c2b685691bf63e847044473a15236c2203c22d03620a546c0898b21f6145c2b384071b190a562ad90b6845b06c4239836508e608b40d9851d066e0a540438d6d07aa335c083820d06d50a56116851d066e056c239874506ba110422181b3010e016480987bd0f6a200c40b87930f9203141b882110dc20a5436d451d88e60d7411681b302b61d14220844300b236248b89015061e35b4188826f06724182239c1b31baa11cc057915e88e711cc8b8851d1afd148e3728bc68a3b11cc8b881b30a3a08b40d8885322e2021c1e7920a88e7148c0d9851d010e01642398c83018a1e4440787ff0f1e20543cc80af0a5a3304292452d83661474043805908e6320c0d880af0e861d1c3a486f91c3e431487585188a4706cc23980af0a450c3618683112009149630b8d728a471c5426286930e8635b42be8e1e88e706cc28e808700b206c423991dd018a1e3c40a87b9202635b228ec20f1ba911ce0d987451ada36246ea834506ae0c3c107826f23d50ade3468bbc845b06c46d181b383621d1c3a481b30ab6157c2b1855d19161f048fe86fd0abe31f438c92090aba157c2b18c8b0ab61b5438a868e836f1d0c85341b3836206dc1b281b10e8e1d240db86f9015e11cc0dd81b7045a45c4640808700b202bc0d981b10e8e1d2437c84730a4a083c062878d10321fbc3e187a30f16205c3ba81af0e861d1428e422d88e606c43a38749036e1be40d980af0a460adc107820d045a1c2a15bc1b708e606c43a387490df202bc3a182b7036e320c0438059018a1e2c40b87751af214b403885031c5114b600391ea8a4b1d0c65e8dcf1b021b9c7d087788a3b322c6c9919f0a3a19ec54d85870a3d148e0dd8e0688e706c43a38749036e1be40d980af010e01643a18d991b3a36c41078fa10692367c062878f102a1e642928da908e6148a292c5cf18b1148e107808700b20d240628793100620443c8880f0ffe1e3440c87ef0f16205c3ba80af0c261b3c2c685890ec111ce5e186c5178d06de0d981b1036e11cc7c983cb0f5911ce0d882fd23fa021c02c857b0af2))) (q (ReplayFast.packedGroup 6 0x164823867b22561eb4066855b011240fc0628c87006a40a22bec15f036e08fe1e580af19d906de0af8719036e08fc80b8779072345fc22783da847f03a4073815f015e459467141b782be056c3a187190e8a06dc19a8441088608fc80b903d03be22441ed81e100520404227830f07221eb211fc74502be056c19a8441015e339c19c915919d506de0d8815f06ca06dc2ad815f036247f20dbc15f036e44bc0f4c7430e8a056c0ef8101005240f40f0901702be01642208891061e110c89587ad011203143c5878f102e20543d58799047e057465c41b7836202bc6758cf519ce06dc2ae8cf6836f02bc67a808b02be016406290f90f1e41b467441b182be02bc0ad87190e8a0d3c220844f119e0f6a0afc0af02b601643a18745036206dc6778d9922ae405c0ef8779005200ac080810b02be37447d085370a6a373c06c855b0aea15cc29c857d061e320465e8dd9011208543f380c482bf02bc0db915719de1d0c3a2815b03be042c64d817b03621de489b811f0116057c6af91711b0217cc3558cbd03d241ec10a8dd90cef15ec7c941e98ab615948e68dce82bf022c05781b722ae33bc3a1874502b6077c0858c9b02f640f40f081b10ef244dc405877710321e0c0af82071a2a375482d8c690a7a024a0afc1b1036e02bc8ab8cef0e861d140ad81df0216326c0bd877910161dd440b8797020201640af41b7836202bc02c874303d23e840db91710be6131433b80b3018214b42b991410a663f9423584770a72405c6758cf31a02323c2638cf70fc63d943e046778e863e84057815b0e8a1c5c33b877319e519de3a18fa102b61d1438b87870ec219da3f3c0590f161e3c40b88150fea1e643e08a7719ad1f0627687b58dce164233bc0af00b219da3c3c0af00b2405c33bcceb211a3404074856d018a1e2c3c78793102e205440187f50fce20440578d010ada33ac074867719ed13162ba8f92836f1d0c0f48fa1015e01640db80b3018214b42b991411fca11ac23b901719e233cc647803914f106de0d891d10e8607a47d08517015e056c3a284c5036e33cc6b280e9202e077c0858786898b06c40f487431f42056c3a28717098a1dce80b876183be00ac33cc5370ae61762262d1d1061a145c05780591a0233ac67390e50ada03a4262914108ee33c427390b90ee2003c15d44c5815e15cc3b08cf6861b1d0c7d080af02b601642ba9051228200ac23b8feb19e233ac6798ce719d200e427380e900e21dd440b87b5177227da0f4c0af023e07a41869171045a405c4c581e9061a45c411687430e8a056c0ef810b03621de480b91c5098a016433c8cd3194a361c01a817b011240a4062855b0f82382233cc1e9061a45c411687430e8a056c0ef810b03621de480b91c500b2022c33c80c50ad2402a33cc0af023e45c43b980590f16205c3ba86790d561fbc64846798f16205c3ba80590fde32d2186c1e9190606c42628aa7015e34041168ceb19ea33cc673808b0ad20c34109852d0b9e32da186c0e9015e047c02c8745018a1e3c40a87b9218a0ae4362826f061913160f481b1015e047c33c9171045a405c3bc898b238a08b43a1874502b6077c0858101202e131484980af023e016441d808b018a1e3c40a87990ee6214c3558c6c90a701646a78c908ee71dcc670483b80b2361c6698c6719491e6e6cf8d7d0d5636c233cc1b103d22a9c26287150d2602bc3a387491a0233ac673867f0df233dc3738bfe83d306c40f48f9303d206c433c8aa70f351e1e668878719451e6e8e880af19d633d46798ce701d21e6c2e78cb719f2084c902479b815e42dc674808b19d603a402c852d19f644cc8384679898a19e480b8fe48f0f05ec807477982b6039c07490b1107519e60f481b1015e33d47c984710aca06c40578ceb067603a4673912506ae33a413a867919f21d0c0ad86270c5202bc02c84f1098e474c67b4679815e339c045833b0a5a33ec3c38cfe8be747744298d7c83d306c42bd81e9202e1c5c80641e9815e15ec2968a9b0af2156c02c8ceb19ea33dc679833b011642fa0d8c0af023e056c02c87430e8a06c40f48cef22ae32f40ef91370056042c64d817b0be602241a186ab1ba23e8429b8dcf0ab615cc54d8dd51bb213b410a90008be707a42be834b1b0107a60d8815b0e861d240f485f322e20d3433d822d0a6614dc8c4912c8be707a4057815b0e861d142f986791f4214dc679802b03bd19e62f981b1190607a4057811f02b601643a187450ef2405c0ef867b0202042c1a58af5153a1aac6b48cd3194a09d40bd81610f36203c3dd867905812a7680b8d871986084c54e4af580b233846c98d790426409c63e4a9d8e861d140ad81df0216040480b80af023e016404585690d563244661817b02ba1e6c4078791018a039c06f8d0b20b631823bcc0af02b61d14679822d00ce0d2c185838101b517ce0d88c8303d202bc0ad80590e861d142f985170a6e00b4015846b1fd6340467390e50ada133c3f588030f7a45cc057805913ee33a22f9c1b119061c642f984c5212602bc02c8d0119ce33d4116867f08e246342678ce50fd609c440187bd057519ee3a18745153908b6057921a83d307a433d822d0ef11eb6661916d1a151de60578cf68cf702bc0f487790a5a03640d8815b0e861d14641867b19ee405c0ef80290202042c1878af51536) (q (ReplayFast.packedGroup 6 0x18410780870e8a039429e80c5205e26cc3c58315062e205c6638d370fea0654023858f09c2020a3ccd1d1041e021c6be8c611b12362c07187878aba0314868878f1b0a205433dc47109d24132290c521008603e403087490e2e1e5c0d082e101060cb433d80ac820b04140de45218e861d243a2832f0aaa148420487990f0e368c70b83150bea26d23ccc749065e1d0c3a28c6518f217d44da8aef05c21e5e38c83d68f0f1d0c3a2853d13662a0418a85f51b5114863a4832f0e861c646be8c611b1a36242fa853d13a22bbc17083d6817b02bc11f91d10e861d1c23380bd0afa0706079805d041e021c2fb840904ea1de43c688190f461f0c17c8311127a1d840f081c1037a041c29047798ee6368c6908e1701da469a3b9c55d018a03c40778d0e8ec3010c07987490e2e24f405690d90cf7154428485d08bef1d1c31f87431afa342c6c68d890be711142fa862f15ad02f63a380af08ce1d0c3a4855503fa02f42bec57b0a3b190431340bd8e920cbc3a187470e8a18fc28e8409017a17d44a38a81152a29b44da808f046e315228ec7470c7e35f46308d0b1b1a362429e84450c5e2b0211fd1d1041e021c0058c21187e3094614805d01e215742048275018a1e343c88819101e1e8c3e187d705f20c4418a8313181a3074026823f210a03d460880a9020a07840de423f841e002c60c844523b506ce2fa915e815f1c6405783de8363017486240bd8e8a31e46928e1703ca14f44a240af82ea02bc00581b0815f02bc005857c815f021c11f8745015e0d2c1858311064a463410780bd001630ec0058c4b0ad2308402e81b2847f002c11f80bd182d08fe057851d0af2002c11f857d817a30c228ec74506960c3c012911f0db508fe043823f015e0d2c3a2830b06220c948c690c123fe02f40058c3b0367002c6108c3f183a30341a2803d0a7a03948cc8094815f1c543a280af047e486c107820d0e1637446af8d81197a332c2e786ab0d26373c0d9867f03722a9211fc51d19de084c296823f196d1476107820d0e16332c11fc5cf03d102be0579114836f15e406d40af836e02bc11f921a898b0de406d442d86f6036a11fc23f017b1c6405e423f80161d0c38a8745184230c461d8c4b08121aac54c8f5f0b9e1a4c6a58c36815f018c1a880af01fa08fc06d43738af60c362bc85d085e71a3c36b40bd85c60f5a057c35100c602f400582f3182e33dc67180fb01de02bc06d42f386a206dc05e908d047e360c36f85cf0cde0bcc6b98e0d1a4a385c02e82750aba03bc80c42f38b9e0d44031800b05e60bf47af42f38e8e173c31f835100c6002c179840918620bf607d80da85e70d44031800b0e861d1454a80db01f631043158c3e847f15ec2bc9088845b002c60c80ef187d06de0058c2505c635fa05ec0bd06820cfc6af40bd98d63602057c579218215ec2ad908d018a02f405741b1982e0b8c67640bd8ab615e486080c50f1e20543dc8351017a452c67340bd8e3202f41eb415f82be0be205ec55b0af24304062878f102a1ee43c688190f4615ec00580bd0812057c17182b91841057e0098275038635a42fa8d7282b7455436b40bd80160b8c61840af8f22203c3ff855b1b0e33a46c48d8d1a1617d464f400b8e8a056c0af81b7017a0d64220844307aa002c0579047220a08fc2b9867a815f002c05e82fd02bd002e0af81b1223202f40af80af0016056c0d8835900ca40f43a284410e8e0f2c234825501b615ec1ea81b7198e08546d440af8362057c05e815b0e8a0d641ea8441088645c4823867b015e08fc2bd8fe88363057c05e83d522e206dc8829097045a411c33b40bd82be056c3a18745017a06c480b81df005614dc06c857308822244221823e83630bcc05ec0bd0362057c1868364815f06dc057811f22061aac883430d82be056c80b81b10e8a0d742208891088608fc2bd91fc847f1d0c3a2815b03be040481e81e1202e06dc11f916d042a349211fccb90416336a05ec1b1036e02cc05f815f015e056c02c874519ce33ac05e901506aa0c3c188844104de418a05ec0af19ea06dc05980bf02be056c3a2822d19d20d7422084430a3a02f437087bd0db61b5c40185790cde1fac67b8df119e507a62bd8d82836f057c0db8a9b03d208fc17ec4c5001508fe0af81b7153607a40ad874506b20f54220844322e21d0c823823f207a077c2f9867b03c204042ba87ad06863fa211fc15f153608fc0f4c1b702b61d0c3a281b105fa077c015853701b2156c2ba837303d10bf60db82f38362057c0578ce719d60ce41868364836f2a6c0af81b702b61d141ac83d5079611048b887470afa10b481e907703c217dc005846920b61d8488c80b902be02bc08f8c951afa319417e8da3006a05ec17984ed23091d866638337198517de3a18745085a056c0ef8101207a07840af90770882110c057811f00d21d1c823867b225645bc3d6820106860bdc1798fe9119622b42bd80a7070e18fc46488d1224e2332216c74502be056c22080af045a33a419b8ceb085a1c5c889457d82be06dc0ad874506b20f2c220806500b21d0c3a3857d207a077c83b81010be611a412a80db0ab61d840628089011617da3b0c15f079601643c788150f321d848c3815c8ec3057c1e580af1f2d17ce3a1874502b6077c080903d03c2057c83b835907aa1104221917100ca) (ReplayFast.packedGroup 6 0x1be48e8820f010e002c15d8c2121e235b403080f903421b9c131826b21ae18a404184e10b2a1fec3ed879511321d8a15dc0af017a04140d987470e921be4094821f056e08fc38c87150d1a428c1ef85cf21ee2ffa15bd1d1041e021c6d88d791c3e01742ae80f1018a1e2c40b87f51b9603c40058c4b01f201840d0826304d638cc86b86290dd20a5604184e10b2904a63a38128847f1d1c3a486f90e2a35646d1868d1b5a19cc3718bfe8473002c3a28c25187e10243558a84836702f405781b31c26367c6b487150e8e1d2415b41b3847e041405e80af057606cc11c8d730e2a1d1c3a486f50d1a0a5471642398e2a1d1c3a4823885774744107800b0e32312c6bc8e2f01f201748db85f50f2e068417083df1aa6086c138826b057218a43de88031002184215bc6f50d1a384414ac6e5048719cc5ff423f8e8e02bc09442398dea1a3411c40e38632038c80342398e8617d428c8bc303831b145de41b39b5217d46d88d590e861c5485582b683330c4c4da4105817a02bc8e887190e8e119c0d981051ad2367c68e805d088a03b40e087871c1904160d987190f0e1d1c0578467017a002c08282391852356468784731b5201740cc41b38e8e02bc23380bd23a2083c0438743036635a46cf8d1d00ba1114076857d0382383428e855b0575070668e820f010e1d0c3a291b7018a2b7c53a878b036a205c3d582430c5a382a0d9c747015e119c05e91d1041e021c3a181b3038208e411f8d091a560a54179d09f0c4d0a5602e91f10e8a03641858d21062203c4544423fa3a2111414a8d790e8e1d2437c823f1ad90a560768445041e021c3a18747052a15a428e82bb80ba1d1406c830b0622401a14ac445041e021c3a187470a3a01743a280d91a820c2c1888ffe84731d1c0578467017a1d0c11c82bb088a0a546bc876b1ae617d4426819885771d1c3a187491a5634942fa86f50a4634a214ac29501da01742b4874708ce06642b4805d041e021c205429581da01748e8820f010e38bc8db80c50f2e1e3c40a87b905c20ae41388d528473002c3a18c191ebe111456f41c18e8e119c8e8820f010e002c3a18c291ab2343c2398db100ba06646d481c10a39078e02e82ba83830174687874501b215dc1878da31b3a09bc0778f688333474410780870e861c642fa879715be0f7c0cc8905047608e430980c522c21ffa0d9c747015e119c05e91d1041e021c3a4835f03c604140d98061038203cc06d85770df243041798409052a1d8c3c688190f860be413a8ff91af10be63a282ff0d5634ac222916914e10bce6c98d0b1b12111411fc6e715f9070605780bd0e8e119c0f187490e8a0cbc0fe81c10bee02bc05e874708ce078c0fe81c1020a1d0c28e827500ba10248e8820f010e15dc11f88190f1a1dcc14ac46f1bf508fe20480870f863fe417c831518fd07066858c61088a07944ac41b380161d146258c2518321aac2048a6e820b02bc3a38467020a101c11f91d1038206cc6b941e38e8a1e6c8c88aac817b02bc3a48745017a0d5c185830f004a09e4199829501ea0bcc0f182948aff086c10f85d285e7036c2bc87150e8e1d2437e82f2852b02f43a2835706160c4405791d1041e021c2bf8d691b3e347402e844501da0a54803457f815e02f41ab857f01ae3fba2bfc74906ae1d14185830f04f20ccc137802506224744107808700160a542bf857b01b603cc3c98c288aff1d1c23391d1041e021c3a1857f0f2603cc06d85790c7e43043bc8d6d1a1217cc6b94779810e083c8e887790f1e20543dc87470e920aec33787998dfa1b5a3c9c00b184230641b4805d088a401a2bfc7430e8e343c6d485f50c7e29ec6d140bd817a035c06a857f0db51e1e11483de8bef34244d78c5c8aff1d1c0579100820b1d1c05784670bed02f605791d1041e021c00587430e9202f461d8d691b0e017413a84090afa15fc082857b0c4e1eb419682e11b7504162048d6900ba367c8e8820f010e383408288190f1a057c704467b834236ea0afc0f10ac20312082c00b187603e404387a30f86057c188893d210a07840828ca48aff361c6cf800b18761d243a2832f18de0c5407182f90f8620643c680c51c1215542af89b31bee15fc2a089b10a12378a2becd870812367c3a384671a3a11143a28a748a431e4406244078e921d1419781fd080e1024290857d0bea34944d78c788afb1d0c3a28a6d136a111418a8c548a431d0c3a28d0f18ca36a40f285f5128d101e3a18d7d18c2342c6c681e5088a17d44a8423f80161d0c3a28c25185230647af8409080d02f605787430e9208fc05e8d55081215f4290857b0c4e19ec3d6832d05c2356a33dcd591aaa35b43a48745065e155462e853d062a26ca2bec0bd1aaa10240578d590e861d1c3a284671a12111453685f50afa35ca05ec0af047e474410780870e861d2402e80bd0a4215ec313867b0f0e102413a87ad06220cb43cc82f905c21f1c40187931b7e1d8e2ae87628f5b010c07c80610e2a1d1c3a4893d015a094c2a880830a121bf434786d48f331d2419682e11b2d1e1e8e8820f010e35f46c48d8b01e21e1a33dc57b0e86189c314860f00ba47443a48745065e15543cc84090cf6368c6398315136e26d428d89b28cf7017410780870aba1eb46328c7701e20314817878f18a2205433d90f28f5b157420480f900ba)))) (q (q (ReplayFast.packedGroup 6 0x2f601d834f0e321d140af83db044e110405e837f202902f60df803b02be411c06281fd017a047c3a18bc31eda06d44cd40c580761c641ed90470e1a010c06287610b9e0b7c1dd8104818b00ec1139068817b00ec38c815f07b6411c3a187150e9207f405e85cf03d21a4c7f4921b0d5635546858c611b0a079433f897d0a3615544b540bd8076411c3a2834f0e32057c1ed822708821d1c3a480bd19c633ec6748c530aaa33dc31f862f0a7a2a0c17a837f13a502f601d904710f206fc07d871902be0f6c113901d069e022c06d855b02b634246928d0b18aa017419f85f50d56160c2bc80bd1a42346c062853d08e21e5428f87db0fe5056e01d8745069e1c640af83db044e11043a1871504720e340ad868d1fd2070428c4239869e411c43c8745088217d46b98c7900ba038488b41bf8366057e171815f00761d141a7844f088208ac1b0842500161d0c7af844715b5057e11c803b0e8a0d3c22784410456411c1e691050116057c8c68325202a0c44171800b182e30647af8c1d181a041c01e81e501c202440df8781102e1e820afc03b208e0f3488282e300163084612833f0d56057c625423980760f3400582e3182902be80982f520a900ee057913d015e08e401d800b18760b6c553403ba02e1c6401d829585b60f7a01dd01700161c643a38c31185200ec19d8467052a45c41ef403b8116086481e81f303c2416c80b800b185230545fb8c0d18220cec02d821300760adc048878310321e343b18c3e856f002c18883152262309214ac08b202e002c6148369182a306402d8213088a0a54608810302f20adc1128c430ace40e215bc00b202e305402d916b20790a560058c2518521d2489a8c0d065e0c544e2426f81da022c3b18631208a1e2a11cc00b04720b5c16c8c2c848700ac2604239954e02ba116c74522e506ce0058c2c8333042c017415f81160174005874506a230fc116855d018a1e3c40a87b902be0b041378275061e30920afc351001619bc36f8579188e19d461b40af801602bc0af8c1705b633b20afc0af0016057c05791710e8e1d240d982430812066416d82d5065a36ec11c86fd0cee0a546e58ab11b7d0a563a28dad0f3636c46d186e3155508e620487430e8a365c6e185f5136a0c4c69d4199848610240d980af22e2002c11c829503320b4c6164199801630a43a187490e8a30741968198852b002c33b8f5e8473002c6148c3b0e8e1d2462586f90471090e05791710016309416d8d7e836702bc16c81b28377086c06d41b9805a13020d9c00b05ae30b20afcc3105b636ca094c1670235041607987490e2e02b449e855103f6041404084a502aa04242ea41058e2e43642ea40e389b2175205ec0bd1a42039462a40bd81de038463940af8e8e1d2405780bd19ea33ac094815f19ee038c68086f90dce340467387150d1a090c67f40e399d61d0c67b80f10aba087c673805d011633bc8e8857b0c4e18a467c80e3020a1d8c1098cb70b9e33cc23884e91ece131c1ab91d304ea33a2082ccf701e2157410f800b182e1e2c40b87f5020a33b40d0829481c71d0c10f857b0c4e33e43148ceb19ee03c42ae800b182e03e402e808b19de1d1c221846304b20b84672827101c6084c65b85cf057633ca071c00b182e401c0718311127a314a0afc129017a339c02e8cf5011602bc67791d10a5a33ec0d98d0119ea022c675811f0e8e1d2437c8cf7037603c40af86e70a361e2c40b87f50b2618ac67c41b399f644cc677852d19ce01748e88ceb0016305c3a3874919ee03c40af878b102e1fd40d98ced03420b8467286fd19fe09c43749019052a19bc06a86d6836733bc2968ceb00ba33ec0af878b102e1f240788443020a0dc2094c0bd19ea02bc67791d119d6338c0948cef19ce1c640d98565241233ca0d9c08b0366041467b41b381da082402e9002825302bc05e8cef0e8e119c67391d119d6338c0768cf50116082402e8cfb226603143c588170fea111467d8ce301da33d408f87430e8e33dc31f862f15ae146c2c981058dd233fa05ec0af0e8e1d2404380bd1ba2357c6cc8105025232f48a281b31baa1be407881b9056e36ca0dcccbd1abe1c541068ccb0b9e1a4c6e781bb0cfe06e486d42b7801630c41708d3f04e20ce402e91ed203106ce0d981299abe36640058c310252087c6ea8dd7056e34fc1708db2856f1d0c2bd86270c5203c42ae833900ba021c13882b7041a332c2e78dcf057711c427491d3098d0ade13880f10aba0ce402e876320321e2c33788170daa1b7c3e486e106ae47dc1b741299abe021c3858dd90ace36cc6cc800b18620b8469f8271067201743a387491baa03c480c866f02520d5c3cc41299b3203c469f8d81062604a48024105817a02bc6e88d15020a451465e8d9901da08146af833900ba021c6ee8673218906ce6ec85f5197a36643a387490dea37743728518820b357c0d98104847f0d5c36f41b38af61d1c3a481b301aa422a0d9c74305e504a63748ddc820b345410280871b3203b402e83391bb2159c0628791101e1ffc2fa8c9f1ba902f604380af0016083c8e880bd020a06cc10f8129187635a46cf8e131c1201742b180f10dce03143c588170f921fd411f867b052b03e4030826304d6435c3148294847f438c6cf41298e320f5c05780bd020a06cc10f8129056e08fc2b487470e92) (q (ReplayFast.packedGroup 6 0x1d2c3a383a919e71c84143842099e3022419b915a99df15a4238867f099d33b633f84cc99d72a0c29b46158c561852674c223082e075a673c0fd193d339607e8ce1843e036a183c34b064609e41834cdf808e020a59fc6a50d422cfa59bc69b0d3e1a5c59b4cdb8d42198266bc4d1005d330e0318cc293a3167c4e84cd38c8e197a668c71b0d1d332e29e853b1d0533261b3844692a325442634cc79d16060c7384cc380ce175a660c0f51d1119f62af84ed0cfa133265ec6e711971aac4654cb780a2055265ac20d020e06f2656d18301211b3635586cc99530d5406d4ca58206041c7394ca3822e077a64fc21d01b5326e72686ab1c8d325602d903899230c5413a917a8f4308343d087a50379323e02a802e99171d547dc4c878ca21c82641c09f065d056e19b836d02b645ea17dc33704e60c4c17d4c5d8ae23172640c2072132058a63fc42505e2101a63ec441082a202263cc43318ef0e8c2034c73814e0802637c57b1ec531b6322865c98d70dfc2344c69827a0ef2633c2a3077531963ab875082b3042c0eb415382b200740a94c618e36148a200c75708023dc262ec47d09bd31663a9875098ab0fec7b8431f851e0c7a629c7070cbd130e35a86fc897312e401084c298a311dc25d4c4b8b421702623c5a10845310e05385589883029c0e781fe987f05bc2ec4c3b8eb60e3437a4c378bba1cd2618c5e50e6930b607e8639043e3de2614c7590ea130963ac864098431c6c2e1852300aa11e425d4c1d8b3e170260cc4b108e5305e2588518982b05bc1ec4c1187461072606c64d0a452fde244846e977305bc2e94afd8bd61cd257ac1cf0b252bbe14282870e412b5e327802e9583020428a4ab18eb60e342344aab8eb61d42553c5bb154b1c0439a4a9d847618d254dc6ff0cb52a56244865a9513052421147938c9e1e4a542c1cf1507169c2c9438986ee0e22540c2570492036a53dc367063929e609681ee94ef0aac1dd4a75884a1122538c3f3072129be045808913a529b61bf846288cf08bc23349f7846e07b24e9c6470d6527460a585c0936f166c2ff49b580ba1fac8649023219e003c0f149b381ea036a4d8c533135f14dc23b8558931711c4279897d899219f633e807088570cec222842a92d700e407484ff00e1254633e806e928f010c05549458c46169c296493d844204440eb48d1819a032c36d47958e423e043ca48cf8b4e186429648cd821608640f981d691970c4c13987ac9193021c02e8345041e4092456c03700e11a0e3418720913319543904891869e0e4a23fc48108fe1c8243cd19b098d0d0604483412091214e4f281e2909b1e6c25d483b88be1d4240cc59f08dd1ece13887b32385205e1cd83ba902b018c11380da9027199c2ca4811832e098a407c33f04ea022481541bb80c606ea405c0df006601b2404c441100f0e8c2104437886e036a402c22b0fe5200e2cf8fda900311b426347ff80aa12ea3fec79b097d1fee0f1801709911b2e19c86730dca1b2a3f9c35d1eed1fbe80f82be881b0e5c20647e78a82024a120c63104811e663cc91c28fc7198c39047df88ea12ea3edc02d09791f6634990428faf1a4c8d647d586ba1b723e4c02905691f1e09a829b005d1f0e29c85908f833e0415a47bd8af21ee623a84de8f671dd43d8d05f05711ebe1ae81b68f5b0cdc88482fa8f5700a408983bd05691e8e23a84be8f4342440ae479b88f611e439045f780da3f9c2fb47998eea42040ae47978b0e150a3cac2b50f2719340174791891a16e23c7d09102c91e363dd8f8702c91e2e0bf85f68f0742cc15c4781820e0592057c05d015d01ce02c807283cb0cdc0f2477980ba4062070c0e121c11dc602f8770818b0174062477381d648a23b7c56123751dae19d91c08c2f15bc30b4769868a40ba3b3c7451f4d1d8e103922c8ec3081c8eb4085810a478a3a0c5031f1d1cfe3a18f7e80e30164038406d80b201b2037c05900dd06f604381bc8573017415c4095810a025217dc08905f5070e04381c28997017c26544c980be1322048c0850121131e02f84c6899f017c26744cd80be133215ec05d05790afe02e82be82cb016c0b2416180b605820b1c05b02c5057602d815c812702140494097810a025a385c5890a850bfe04482fe8033205400c4693902e46d233dc817101119de3ed88128cdb1f6c403466b8fb62012334c7db0ff9199e3ed87fa8ccb200c4084613901e1ffa306c80f0f5d182e40c87de8c1320643d940198ed20062303c05d0f6117de083805b20cd17ce89787668b8f1c8c3a045c58e463dca2e1c7250ccd0efe39483be87831ca41e0441d8e8a10722e0c7270b85164e3a186088b071d0c305457d8e861832296c7430c0d137e03384de8107018404145238e4a199228fc7250cd9147639286688a331c9433544738e4e171a237c7270b81108e39385c4877b1ca41de43c38e520f0a1ddc7290775107e391873e88371d14211440b8e8a107a203c745083502f628b80bc87231ca47c243698016310217cc00b18750bce0058c288583002c61242bb8016307215bc00b183108e60058c0c83d3002c62341e58ede0bea0e0c6bb0ea101ce318850300e506fe35f832c82bf0cec076844506d9056e83987c2823f1afc2a8410590061f62062c345041e102480984310f7220543ea40bd80761c6405e90170721) (ReplayFast.packedGroup 6 0x24f4199827920b541a60e886050a5214ac0ea830320c221ac01790638ab2015451cc38106650746294852b0a9a029404f81d090d70c040e980da83a30c9c30281d110d628e2674c849152528ee1aa8ce90446008c06d4a39927a174a436ca3913a628ea435c2f10a2e0754181802f10da274c4358d410a310746193851f03a120ce6a0802e83a3023441981d0929f16ec4a5c70907612526424894e906706bc1788517106629e4424894b13a62522419c1af05e2145c18081d301b6418c53c89d31065419e19d80f12009418e53c8834a0c3018c03385d8a09f0d5c36d41d18c0a1d0c82780290046075408881d1022e32a482dc30f06a60f7a82bc6b30e0e191c2088a08a09f415c3a58847209d415e3a8871319d2211c017827f060624f41ef50558bb6177451250518bba177c462504f95de00ba826c5eb0e6d1f1e15487c68683083c1a0407381d601ca3d5c1090f55079604481e499d715d467550498d2e3dca3f4c0eb0fd135fe2d38bb88c2b158430a467d81d619f22fac2110be933b63938d7e99cf15b46764b3f8d2e2cfa3f3c0e50fcd1e861a78ce6820f041c3d050458eb21bf2821c6b70df91dbe077876e8ed703b43b54617842e185a716c2251c591cfe34a8c6c810b037c042400b80161cfa0edc7430e8a077401581db01ae14dc111803aa07f04f46b64f5b86a63d6a81ed027207202b281dc5330a62168423b8422a073007c010830901b214c281bc67f0ee140d638285fea05f073c2c1502d839e40ae2c990298e3e1082813c0cb019a0c240168530a04b19243594d69851e35a27f2c1cf1fc940761d183d6a0331a8439b50178e9a3ee2809c109003a00ac60e84be92fb25f415e500d8e3a1a3a805c17f23bd401e0748770a0071c7c1ed5001873a10727ffc5751ffb0d5c36c477192fa1dc27fcc57b1fef08ac3134ff38926334a7f7cf4d12853e6607e863a9c8f1a8c34e86a717cd38365a186c516912d06325868a943f2d047cc4741968239ac3a08e6c92b7287c587812d12b52d067238e0c966f1a5435186a116812cce59c8b3716651fce03080f30fe53fa680f81629fcf09c41a282b8928f03cc4a34fe58b42164a7d6c22502b13e9e390879b1f2f194c0174f958eb61be27c9c61f15013e3e13f8fac892f010427b8659092d38b62b986030c4d1b5e3ac8e2c8dab1b5406c86d69f0b0cec0788f7f8dd2465a7bbc2651afa098a7b9c72b0e65368e33f8da299a316642dc4785823a30723c1ccd10ba90246138833901221e0c3c24091863202427b6c36708993da610991de9ecf1c6c2114f6580ce01943474f5f8d6a356a79ac45d0ea13b3e13882b89d77170c6a0c06700c63502726c0e906721a4c64a8775000a01b2717ce4d1c5d3a9613a87789ccf0a3c1da4e55867e43b2726ce4700ce3832723c4ed09e613c479e4e2f80ce01847cc8e6700ce01847cc8e6d00ce01847cc84e91cd5182630487ca9c5b1ae43a84e2980ce018c7f24e218302081c1224e1fa34a0b0270dc02300361ca439381549c2f02f417c4e13804e006c25f86bb0975384638183b09c1b383428185051e69383679885071e65382e32585c29c131c6c2ea40e1810e0382703c207201d38163ad8d829c031afc6214dff84e236c26fdc02700361adc35a84bc9bcf034c0138de69bef083481d4df58b3616e26f6c28f0cc1379e35b853092fb005c003897c9bc71ad42914dcb80c601846e54de18d7a1d426efc12b0b7d3776412858d104d376603380610a25375e1f38dc29bab47641b74dd180ce018c6e7c59f0ba9373672b81811c89372e6e58dcd1c76018c03081791c8937360318dcb00c2393a6e5cdcb02fe061474e4dcb9d4a05ec759478d8f1a078a2e2c3ef01a2033c032806307ba0f6c2e283a30881212e00d80250d761afc15a483190b2208411d884a903720c440d4dc380ca018c1cd83da9b7f018c0308ebb1caa05fc7674db98c961a3a3f4c77b0fd213b4263800900dd10ae104842a9b673f9c0b14db186721de23b8c77103c536b6608830e9b5311b427284c69b4f09c46d1c34703c5367e02180f3010536767c184de9b3315e426f45f58bea070a6cbc217069210c23c0c20d0f01364e07a81f5015136462d484850e411bee029851309791bde37b874d0df5363610981649b1714a44a24d89846611226c3ca810c7d20fe41f8d87114604ac4b84d87824a04b447a483f917e24ec0938a389037206c411812d103d20c641f882d025620c241fc127024a20fa6c2c08f03e1360e3a287509b031cac3984d7f8b3e1c826bec75d0ea135e638383b29aef12446b9c6470cb535c638085ba9adb0f947e54d698d42359632e86ff0e65358e10e8ca89abf3fa41ae86d68b6b1c142da865e9ab7192c2914d598c8a196a628c5c30a4601546284549811e15226aac6c50c921ab26a9c6bf014e0cba257c49d095e00ba121c01d0485353e02780b09a971364347485390a601c26a3c08105dd350e08e85ba9a831c6c2ec4d3f84be11a269dc081035534de249865a9a671ad43a84d2f823a3492695c5690d9e19948ad4d298c8e1972692c5dd154d348628d86ac9a3b177c67c4d1b8a361aca68ac59b0bbe344e09585ba9a1f183c2fd498b8aca262a685c64b0e41341617a86ae9a030b7c2344cff8e521d4267dc5a70af933e62cd85ba99ef1d2c3a38aee99eb))) (q (q (ReplayFast.packedGroup 6 0x1c943a880a715561d6454bce01094225ec545c0d30a6d25ee25084b50a6e00bc06680d7039607fc0fe812f04d521b6178851712f621b2522c7590de525ee28b82f112f6166c0538a41936e06bc0ff811d0b7a28262448e00935f15d429b84771c0125ee52289d3148106560e4819512f628224bfc9d3176d25ee178851720ae25fc4e9897b135e2a2c5568970935f415c4bf851705e2274c4bd89910a2e0bc44e989af15452a3e3ac863892f72df44bd9073152d25fe178897f15322a3c4ba8aad836a212254cc97f1336145c4d78aac92ff2a644bf8b8120e704b42075035a06a1aca504c1c9032a282482bca0b061e036429b850d890a1432507c34b20e5282e14382790b852826178851710da282c4e99057141229040da893a9417282c522893f135f06d44db4915861e00b429b4195935e283c0ca82f10a2e24545d38ba91746429e85e86b3215e1bfc58c86a70e653f7634d8732933f16ac01749159fba26bc0e48a0f032a0bc428b8915133e435c35886b30d8a190c3828707214e178487590af19022592875cc811329439e2ee85e11655435e7d08bc3133604b48ae90df1251267e7d08bc7133e04b48ae90df125924561788517180e1acc4d086430e0a1c1c09689149fbb28fc28b82f1135e283c0ca8a6b14ca29a484a86b30dfe42bc51385e11fb942be2538d5aa14f16e4849c4890a453dee1ec8221022207627bbc7090b7536b609686b30c861c1467cc707122b0ecc2de828b09121462286c4770a45065650781c91f420bc428b8cf921261d2c3ae8195215e422c85390d6832b33e45328ba30e8a06542868dad12291436875848909222d2431d850d1ef6175a48acbb322ba437c48a419597da2f044cc859b025a16f42448491168e175c2ac863b0a1a086c04f81951eed439649290df82de175a85ac5750db5424e7ac85d099f342d467c908b2132424c86bc9d31321424e096909319d133e65d18bdd133604b460385dd19f22f0a85ad0af14c9418e70887329ea306bc83d4ea79b2214da507c9af03923e8417890e501a6033406b85270aea3d443ab875504d243b45a090631d4e145c86b90b521be439c5a68bc7133e176c2cd8a0e9d4f29947538ba2a0c7129c8464ea79f420c0c3aa875713362f7409690630ab2129c25a8ea7005e16ac08485d8a0c70c9c83150ed86063e8417890ed0ab2029480d802ea1ef08dc0f850ed8a2e122487b90af2116274c4c890ed176d43de5328ba3091243aa87ac68b21e71c6c2e850f18c8a1a5432d50eb978643b44cd4f51a1ca035c0e48fa11ea1439e87586b30b3619248738994a1db04b42cd85bca1cf04b435890e71c1943ae8128bbca0e30dfc83850e78bb616ea872c1c921c7436429b50e18a6e120c2e84b9f932e04b45cf50b597c242d45eb50dfa17a2e9a753d0a915f2266c11b8ea6a1b704b409588a8a1b31c8c3a283a31b21435e8128a60935f43344d750d587061be2868c5ab0e413d467b885d70ba21c7c7a883cd083943362ba8a1f87061bda3a0ca1f0e81406e2d581730bb126be1c189ae9b5b04b44c649af839236b419389ae9b5b072429b802720360ccc180809f01b610fc18183011b59432e07887d6a037072429b802b03b20884241901a98b31c8c62c41d18eb218fa0e4c1c903a1361e1aa8d86a18317742df41c98a5614a40538a85039207fc0fe85930b5e4304199827900a24272860d0c5069603f418787ed003e091c0aa41c9950a14a429581cd0392029c8608333218a0e043f650c5804a034418750c184f243021c2c38506654306152909c98cb1c8c63250bf81aa09aa0e8c1d1150542f635890b78d8a2e72206c425081942d636286b0a16309e428c50af93a6296a856c37f066542a6602858d1691427618780d1005d3e66253851899d3274c5fa4a0f825a16ea4a4c2b10a3107461788517035e07447cc8a0f213a33a48538948a13b0bc484e50638a9a147a507c51705e2283c5324f999f320c0c0ea85290a56145c83182f1215142ae253850ca153224c41c8873214f04b4852c6b321471c1c1d8506390d600bc04f90629f330c0c0ea85290a56211c435802f013e156402a8f99066542864ce812d174942764248aac941f1acc3838411141d3e561c38f94a13712d42ac509993a62f4282dc9d30d662e144c18707190304b41d847e380b632020e8c1d10fc6416a84bc12d076942566aa8a60a127177484485baa11b0a9c28f508b93a62e5a827c5db0bba2ce2419c5db0bba2d1a3f1c83320de14a42ac86050a561d0c3f1904ea1131c143595071854e0cca3f1c74b19ee0c3c068834b005e0ccc08b87e2a09f18143a1904ea0d308d446a48d9846a2362827d04f20de12fc47c874b19ee41c4187834b21121d7c26c9068a1130ccc13c9087861e0d5c37b504f8eb6413c83784bf11f21d2c83884d90d2141d6717885690671d0c3a584190c0a1c8418181d50ab214a42959075210e12d44195087897e006c02a8a3910d541f63518d76a0f708dc0f550758e861d2c20c86050e420c0c0ea85590a5612a441950698ea6413c348505ba0d241b482d489f8476227a839c3570de941c6577830f0caa03443908117005d41be00f801d061e03540eb506d81960324187802903ad416e29481d120d21d0c3a8906d0696416a836c713147624f4187827f07bd416e51d87510e26) (ReplayFast.packedGroup 6 0x40ac0d783a305e2101c2128759135a46f452951c1891228748dfc6a51ae546f611b89f7062a112a8ddc08f051e408419086c323730d8437b51b7932a262461bc72b186d46d62db8cd2a367124c4e98547062e3fca8d6d16122ae1d645ee51a7835e201a8d2ce0b0d22467e16886f6a3330a2c7054f518eb21d6c3a9902b13de3d444e15197a2ae2f428c9c7530de546463888750a31b073c6c187110b2546261d18433083924fe542893e941f283c18451878ea645828b8c08f0a8d45a611b9171089a0e541b09169075d46161d19170a3030e0c1964d818d2e36028bfc2cb0d1d45ce1c19116a2e308dc2108407035e10944fb844b011a0d84197516f825a252a8b5c7350e021cdc7a685b90cb226428b4c28b065945962428654a2c700ac2429155a2aa31428b0c5750de5457e2f38fd0a2b310942235157825a34928aac4af0a46147c24282b1005d454614583aea297452c83d514d85de251c199514b835e2a0a8a4c7591b0545162ba86f8a27b16bc0ea8592a26f0234199513581020ba2899d1212263169c2e8494b929616f2895c4930b7d41862d39061225344842e8496992d244a45f69127131944a635987050b7216ec244848d0a16256a4b4cb6912d2449e0968aa6a24b08dc2c28634a2471d141d18c86a24311f42b88530a23f29644e98a62a237142c0248512a23315d436f5117854e0cb288ac1d9100d17f60d785fca2270e8c887c43f080d442e830910b01ae14dc241818f1f42443c11385d8a21f035c29b84831f42102c11085d8a217063c40390611f42406c0ec51098842101c881c22303b121667178858a2030e24880829f065941860c7902b0c0a4184881510787060cba881c18f0a5240ac0e981d50a5643ea880c389005e029419750fb87120cb419780a5053200ba641c3891906036a08cc48302323e0c29b50f98aea435248ac0cb019a2452876c0cd0a6d43ae11b8233120d216e42d90d79f42429e2cf85d0a14b3d3c23785c108ee04dc0175099839607fa809c30310b64264809509d8d66190c29150999516344c7a7886a94471a843528a22a0270c0c42d8a8b1a263d3c7d09012a11708d431a5013900611bc2eb84b308ee404c017506f826604a2834d06912a541368268b270bda241a826c5e70bd6238a689c4b3014a156267cc1090ba5310e352904c833311bc2e0847703312d1e00e80211483442c0ec493d8d421a8c5a3485b8e4e1d0c2d0852b0b26216c49e81cd14822ece2598a8894770fa41ee493d8a5216842c9885b20da28ec295874320de24f447c8bb3213a045c1ef4bb38e4e2bba520caef2139216e294852b05e2145c0e485a11fb6216c435c4b108dd218e717886290b7217c4e98e2f10b5217e717885e8b6b047483d41c983aa0c0c435802f013e06562598558831f07247d08195014e16d45208b1f03be07fc0fe818f176530fe359864319f12ece65b81550666007c8b94b1f805200ac1878a9781b214da520c0d501ae24524d7c35512ff088c220497b805600840aa486d8dfe1aca2dac19503920bc428b89af0b6a25ec436908b214e2e9a436ca4112f616d4436830105e2145c4bf8a9718862c7c5d98d550d661bfc6b88923215e1cd42f088ec976735c44964b1f8d66241437f8c3092ff42d47d0851712fe274c6b88c3f1236310c84c4adb8bba1cda520c97b0b6a21b405382f10a2e290483882f12115290684a8adb0a2e25fc4e98bd10bba35c458f8251123525ee2da82f10a2e29045d9908b12f62ea25d9c74518ca2ea2520c5b510da0bc428b8a4117662a5c4bd8c43125e04ac8524bb38b6a21b405382f10a2e25fc3598707206a06bc8764a418b6a029c178907114812c7e2cd8d4318e529063a28c6521f516d62da8ba2924b1c242ff45b590da16d45208925152e310c58f8bc29703129c7004b1f9ae224a2492c86d0b6a029c7d0851717862c7c5ee892517de1a8439b85e50c76094c49449259ae2310c4924a419746029c8388a4095b7029c8384a41a12a2f0c5208d71176516d63a285b515b62e84632897a95b716d44368adb12f62f042cd8a971702310c68989269887094c31d4b818c76094c4938e010bc6129c5a34a978606029c54b497b8e8a0c0c0538a8b170225ea545c02715152ece05385171216094487581fc94831774602901917dd16d618187450b6a29045d14b818e461d543a84a418b36029c28b8a40963f26dc0d781ff03fa047468e8929031f063c2eb4adb8e8a3194603487b8b5200ba2dacb8117662f043918c650ea22b6c3aa8bad10f616d42448c428b6b029c2df85b9023a16d4639828b045e0ccc480c361089921ee43d8fa10bb6177c58f89010bae17440b485a9005e12a470049af83920654436830305e22a644d790d721f2440c880510585e2274a881c51721163e8428b89d3187e2f440e88253123635c6095915c987f177439a872b1ae22fa4095868b12361c6c61f51018e8a316487dc51719d143e61818a9905e2145c4bf50d78392065486b8ba2a1db07fc08e83b0a1af26bc7d08a4521ad43ae0d789b6a1af435c5ee85dd0e6a1cac5be8bfaa1af1d1462c8c06a17b0e0c199497b92f6380284ac25920af1d7431f4247848e036a5bec2cb0d212aae127815490db0c0c1808fa10a2e21b454c90b515562992556c9b7023a06bc0ff4aab968242545344a998e8a)) (q (ReplayFast.packedGroup 6 0x10846c3841ca1ab048c0c7c7590806063c86a85751362029c885480780aa12fa0c7c75921f214ca091c4030246063c28685370aea30ec28685371f4215d429a91a501ae036428b88071792300432486b305e24582403cfa1100e17842ee8b31094e142a403c517100e2ef454cc72b0e69063e09184031516063c29a802d22c51ea624683238bb637d20c7d10b08062a640c780a7053e0cc20dec2cb2039048e86683230806145c89991ad0246448c67441238b361b8420291b72042274c8ea8343024617e44db856f042206f43d4866520921b3a8dbcbd10bba201e39a86ff136e1acc0d782f1100d46b65d88bc9176e27a48cbc5dd23270a3c7a65133a266296a891c2f12245442629980d90a6a00b418480d70a2e44248b0c9b7035e20247db510996ba2edc8d989e8a19b100c88490cd0a654426885818f21c12a9e0958aa6a1c30e0c6a9432388060c8c870850d0a6e15d48c98a65235a301a870c32321c229940969108a2ab07848a2c5330a6a036406b802d00560c2488a510997de399c50050e183c2100c545910b0a6a00b4015848522aa100c19181e122162f0c5f78a6516ea36b62cd812d092616f261fc50d22c214da4b4c1af081524fe1788c78864724fc2018fa10a2e0c8c4b4850d0a6e035c8c3812d03c22f242cd8c3f05e2406c88a49698646100c7d0851712d2472c6d650c1851e34a26d6cfa117ea461c870496983c21d4c67482f10d63406c82d43238806145c19186c30aea14dc01581e122121ac2191c403127e04b419181e12216475428b89690a1a14dc06680d722c21d6409681e11b5a0bc488a801d075602a42108559035e12244db90c1176125a64b486f2a2130bc482dc3a3221125a63ac91968647100c299853501b200b401583230612035c0f091148647100c29a8477090a00ac29980d7127e078428b911505e225a482d91450646146486c8ce8a34f274c8128be8a0b7145c3a98dad19d125a60f085330aea14d401580d7222a3e8452282f10a2e36b439682f113a607844b485dd20b5468609388c6a32b1c3c34551799fa6446249fc403127e145c8bc8a5b20421b0c379875314d545e62868537230e29aa49fc4030a2e24fc899c9d305e2292c891d1a7136d33464e982f1222924fe0f084032246442c52d850d0a6e45843ac872d03c23e843a28cd1203624fa891c5350906444e7d085d0a0c31b0c37b440388061adc89950399f1e0f5a7f7c38d0ded18163a2918918f2181481c8aef224600ba49cc38f0df9100e2018939150a25e249ccfef20c244cc89e911312712b5e28f85c3096a2b5a356c3af0e0e0e5435986ad05e21b0c7e6c4070dee10947e64fef951e145c2018feea2d70e3423151058eb644127f7cba3172e2e3c81086c318761bdc56a8361046e1132201ca8f08053f4e8ca86fc880725942014c59a3421bf24b2c74518b1100e83091330806452c89e91131fa626244b289a10bb646dc705828b1fdd452e89e8529039e40b42c9871b0e3e1d9c20e851906aa153425a830903fa22240128d6299a3334453551138e8a129c49f85230a3e073c886c71d0ecd42ae1d183daa0570a2c2e14fd38e8a4184899913d0806078449f89398e8a0e8c392893899a31c943a28a53144e17741d18fd114c2192c29187210912334249fc4a70ab2148c886871d2156019c44f49398b4e17446858c5c913f1c9425388438ab2148c28f871b106f01343ca4403951e100a233c0d504c5100e42184672266100c41b91d3231a24e241bc93f0a2e3f4c49f85290a2e227c28b883712ae1d6c70287112042164c36191ce927f1d1449f918d18b21d6c575493f92a647344c744039086119c2018a8512731ce44cc48a1811a0c82201c84308ce44cc830851711423f4c28b840312720a3c8e285290a2e1d4c41b89d320420bc4361902b19a6074c24483a3080e10f48bc86f6927324d444fc7532389100e4a089390ea6408436186f51ee20d84201889f089922865428739131d210e233884311422a3c49f5105871a410a49fca85130a17748b548a19086119c5478517127e22847e9d105205922868b585e50bba35fc450493f950a2642421c467127e119c899852920c2145c421864707461acc81082f10d8640b48898407105a10f406d8aab871e1bda421c3a3227a24ec42181cf205a10741aa843f0612036c00f8889813a07f455581fe88cf41848de8467111204b47e98e672295474e3ad875315ed452e3a28c5913fd3f4e3a28c5917d93dde7c7901c9ea33e3c8eb4a799eee0eca444c12d22ae2a9c2f28a8f1afe242a233d061226646f48e9851708ce274c17891c5025a40ac7a881af051e29e4669808d1fa5119e09685290e8a452c8ec91db231210cc62c81af03a622240f5837d08cd476e7dc8aeaa3b304b48a583a30a2e476409683b507621c1c35982f1062e0c4c53c8447035e109420d51d99f7227ca8a5c7590eb61d4c575914b179d474e83091bd025a474c8eac3b507621c2438185bd0cb21cca8e9d061237a47548e951d787d240728e9c63923a547563ac91d3025a399c8ab89f0a3a704b48ab8aa70bca35fc48351bda37a29928e8c22f0899473e0e9837d0de947363918e04885b0e3c21651c989b217428ded1bd2391472e28b91c49aef1a946bb51c98a2e296c8e2d0210d861bca8dec75b142a145c52d89d305e2) (ReplayFast.packedGroup 6 0x12cc23b84a5214a14dc2ba9049134624c24dfcfa1138924c64df89311571271632389c5051e40ac2858abe943f191c35b8a8b0e4e145c81089d30d860bc48248de7176611bc244854d094a429432d8cd30d4a0a2c1478a1f0662272a81dd0a506064382815c6a50cb93f36809893f08de290638f85a51482440c2104b4792b2145c4e982f120421b0c0918a8b21aa1094520840b080e2d1c1d48198952f048c54b8e118d6e1c9c8a4496592ca102a641d01321c12a5e0f686b1152e320c0914de78e3e3f32641ca8b0e4e1d1461b859f1f82200c2378bb3209a2cec8528fd100520ea47d38be8986f12c440c4a9782461adc54b9013127e206254bc1230c0a2642286c50d152e42c250fc745005221661d48fa68d6307b428b81e10d62191c42c85330a6a035c0158969a22a259617886b290b3048c39386b72292048c35881ed0a2e40843618a1f10b225944e290c110061a9455f49658a2e191c35982f103c23efc2128a4112d22592520c71f0b461694520841a945f04744d348598a2e2b9c4f886ad851e1ab2358c1ed1f421ac4299853510b2078406b802b222a0bc423b84850aea145c517868b234d28be17886b90a2e427242cd1550d633e8409186b710b2404c358493f8d6e153488346b183c21ac242cc12303c224fc28b860510b128463a283a319d9216657689f510b22f4249fc6b7186d21663a28237089a200c59d83a319da179c3218f4d06261aca302c6b7096214342ac853701b2033406b90b10152007488a41ed8c0a048c0f687271c0a1ad47f2851710b224fc4c748598c0a048c0f687271c0a1adc35c885893d70ecc428865e90b3168428b8a0713d62dea302c1231fca18144a1860503da145c09185a10b2606bc3938e050d721ad435b8a1110722164517460583da048c30287271c0a1ad47f289910a2e284681086c31fdd18160f68605024524fe49f89d28c0b16842c987271c0a1adc35a8de70d7206bc89e8517142218143938e050d6e1ae464191bb209227ea641cb6f21b22762508cb6b10b627d24fbc053097920b6327829d0b8507b60f68123135220b24ddc5a108dd072635a81d3039244024d4c5a110d5269e7088734905b07b441681230b4244f435a89a7135120b6091913d03da20b435a85a1134f1434298846f189612dc08e8f83076a193c815482f8e562dba416c1230b4244f42c98a8f03da06bc50a8517105a269c4fb8a35011e26b2416ca530d6a41ec08e8423207612dc23b8f830807193c14f85c283db048c7f2882d0b42164c20181ed1376320c2d0882f1422270a417c5a10b262a3c0d7896513de0a3c2d0882e990724d4508c28f17ee334a4f5c08f17ee151a4ddc12308062a3c5758fe5131e16842c981af12ca2f3a0f6c1af0a2e26ac547894114b2284c528911f046e07ac0f6811d062e108c2448cd293470b14348482f99a621441da4403905a048c4d18a11080620ba498c6a5218120be0918fe50b42164c28b882f1322274c82482f108de12242598cd303320a2c49883a9058a194c14444038b423f6c2018aed0b4211bc2448d7319a61a9414789ba880716842c981af0a2e100c2378c4b091204746b98cd320f607ac352828f045e18ec4e44403951e16842c981af080607bc83d83b5076227ac38383170d652846091913d1fca44842d0846f189611dc02984bd1f7a053a4d1c9a31353048c7f28942934720b409185a10b26268c50a89a914222a3c2d0846f1fb64702508ca8f149926a62d08593035e25924d1c1af0a2e2a3c4d389651422216c4d149a7934e28b442dc08f10b3151c0f78851891204742114839945e023c4d4482f9c5e3f6c417482da24614a435c81230b42164c0e9913d1fca216c41688390d722144641883d874610f420348398d721c9c294852b229216842c981d3227a3f9442c883d0d7220e487d48598d7211bc7ed854d10b20e24197483d8d7245a2416c5290a561ae4416883d21f520b6294852b0d7244cc41690faa2671ae439385292292145c8998841149a0e248309020a2671ae48c245b58b6a312a891d12121c6048a885c5a121eb01540288422a1c716842e84965a0f6100e08e85c0831f1ad42864123831e048c5d1418f92ca063c20186b7230e438a4b2c40312ca063a858d0b10611436634b90c09f2b1ae47ca50d5a372111a0c7c40321aa43643ac818ea1b3100c09190d521b243d45d451098d6a3e8432591a50a4615d42508536a1eb1ad409184031f422e3c28685370aea46945ce872b22121ccc253869f1631436635a850d0a694356091840321aa2ea428b8fa121b2408436190f4a2131cd42f3850b163143668248b9ca1ab048c5cb4c3f86c247420c7c6b5187d048e091874d0c72063a866c4931be9063e2018123031e1adc4b24d8784a208024b2d0d90a69063e20181230d6e1ad486a840302461ae435a86b70a66036429a802d061231e4884412392ca048c201818f186f1d646c3418f831e048e0918403219a3e84885850d0a6e15d48d28c36a163193c8584c37980e2f7461b8bfaa21743e45f74c5398a60eba87cca651402301c8cb8bdca1ab2fbc5e18c0717ba2dd42cd85dd092616e2091c12308061d4c7d086f30dfa3f4c2ba86df0a6e12147b882d70d1d048e86a81230eb2100c6c3c1d11b0e15d45224d87951614dc4d8802101ea360c6c980a90e26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c2be8573132d2b8e40c84b709460e8c2cf8a11131a268c4ff81c701a62ae2568c6490d8a1aba55dc68f0d160b2436d4ab98c4e3502556c06100ce143a54bc0d1061127164e2841d043a07ea520c9ed083927fe4f6802f13fb072c4d147978f2e2eba4f6c3a9075600ba4f5c64f051127160fd81ff01ea09aa4e0cc0306ce27fa4d4cbd913da3324571499b880e3ebc3904997896211dc298498d8e4a1d141d4864f0e411e5e5ef8b61165e146c3cb4985905e1cd24bac5e91539257e09f8d8692670b2c325868c91cf454428e48818a46443428f485b81aa08ac7db4119950a046444081c90a2e3e845d38d5510b62e7246cc6bb215d229639286bb1b0522067f290d690b7192c5a0868f0aea0d6c36d48598e0e0eba360c425045e112a08cc1191401152e2198f5118f104662a581190d822e8c5f7828f212e266a421c11d045e07ea41ac5b70e6d20ce5f7849316e91b0654281c90a9604645d18c051f4228045f7828f0e7e2fec87c85d10bae107c38d83cf0d1d10061f7841e823320d408c84890a96072428b8401224220cc4e286c0906727b44c2917116bd100641a81190912152c25388431746122442c885b0bbe176c419895f11ce2a0c200812d035e41ec55d485b8912216c2df485996920c8c5e14843971245bc4c248378d4e1bb241ac11908ee152c0e488370d76452c41a87250d76360c2538489180a2e8c4218757106637d45e1484388ee14dc2ba8fa1094e2d0457c8a0106ce2d248548bfb0d3a1bb241ac54b023211dc41a8837950a14d241acb890912145c35d854d22962eb42cd8aad0b7916d6040850e8a8b1a6c7b941198232152c0e48517108616d489086c11402266c2a28b748d8327f45cf899716e2023c0f8823521c915162c4808f0a8916d62a581190d82210c35d885911021d142da8c65133204b454181af03d608d46bf89268b6b210c2a581190d8244f442d8835150606bc6bf85b4906b1aec3928745106a169c2ac851f074620da440c6bb0e8a2e844408c6515a1220654181af12ea41ec42dcd7f114921665d185dd224e266a421c6c10392046428b8bd913da2614421912116be023c2a285870a162caa421d13d0d76220439287450746210a360c119228a1aec7d08c610ba11ac61d189a28d5b192c28e4119950a444c38d84830d5a14d435d85590a32028c14e81188d5b1c6c38f84830ece14d435d85188cc31d1442c802e8b6b41ec46c81ea8a97435c7f285a10b2606bc39381c90a2e1ab44d486b1138212242a586c10cc2216c38585b516e519864b6870b132d152e24487270a96129449986610b6b27ac2da49339266265c4c6895f0d4637b24f5c7571b05275663c84331eed1ac64d490d71fca16842c981af0392145c5ec89ed179a1ac47ed8b2b0d4626ec2448dec9353435c2d089c1096244a2498c31907691ab60e490d71fca16842c981af0a2e1ab45ee846f091226a442d870b16ca24c44ea485b96e227f442d899693531224252893f17de37b450046ad8392435c7f285a10b2606bc28b89a90d62270424484ab0d5a27163858b748d5b2dc44fe89970d5a2d124e0c9bb21ad198660189ff17da0a3c49e866092d311dc29a493f927e1a843538b34927f2fac3528b4492630a3c66d485f8d76148a0e4c12321ae2a3c39c81c88b6b16d42d08ae910be270414783b30e0e2fdc32f49258d72360a0e4c12303924484871485f823a312a358cb5f130a216c4f646ad8b0a15220e4c195024616847f285931fb614a4295913d03922f746038bef16921a94286c5e70e6d07262d08fdb10be1adc25881c91ebe108c2ac804b0152032c07b81ed8dbe1bda0ccc64f0a45065639c819514d607b40ca81990a6a11dc24284830a6615d47d081230a2e14343568f9508461ac449282f10d16274c359864917cd249635c838301ae0364197892503ee2022492c32f03ee102a356c1ed033214cc29a802b01ae065428b911505e233a40f681990a66143406b853500561ae423b84850906048c28b85190516108c08e8d7912d114360f68199032a14d4016818f0a660364184851717ea31e457f86ad140d06660ca8a6b0332143435b812303da344c545903a8a1b0664091819503da167c28b83a30a1a2fd432389d305e2281c210828f035e27ac4928bc88c0b194c390450d8d6e12c428684230ab207dc210419982461adc0ca81ed0c0a3f3428b89d305e2290428b89d305e206642448cd3113f0a3c503460583da048c35b8fcd024606540f6860517e91ac635c8522832b07b449881ed032a00a4016853701ae1ac418190e122291ac60f6819502461ac4708893f138a227a50fcf8f080d27165298fc11006231c6218a26913f0ea401487450d6e2a2c52d8a532212227c530915f144d24fe0f68195005a14dc06b802902461ac428b860519a2296a0cac12303da1adc54581951a26429409181ed15161adc0ca8d131e9e404c49f819988460e8c82d810b0841065609181ed03321adc54583a31346072c4e28f4f014606524e2cbb3005e11dc2ac81f70845268e2108fa50839066628b81230d6207b43028a5b13a60bc4545859f074611bc259819908411ac60f681230d62268c39389bf8d6e3812358c1ed0d6224c24d1c53508ee120c23749318a6a11dc241846f02451ac654b812303da1adc3588b471906287c5458fa1137e) (q (ReplayFast.packedGroup 6 0x2d3c44d85db0a8d104e4cb8413171e104c1918b7317c5104e4cb832300fa104c5ab8b1915aa16144ba903f11fd104e191807d08262d7456f8b250b0a25d4229d03f1209104e4cb832300fa0e741598cc30396114c35a81af0826176c3d488670a8f2d7c8498df488a70e7466181af08a62f0c5ba87a90825114e1ce8cc3035e1d142c6864b0e4a3d9439085a91aa9104e6858b0a8647290c2098b6508a612842a38a5308262d9422984a10a8e290c4cb8a3f08262d9422984a10a8e12245218a4b0646290c51345478d76282c1ce84210396151c1f383908a8f375c15044138a8e290c5148413145928a64cb8547148628ac2098a289457151c5218beb082628aa5f5c547148635042ed841307462faa6a0ca430826285a2a3ca43132e14e42a38413873a0acc4cb8cc30396104c6a08dd71aab12ec150851c9a8316a46a04d0b981a342a6a0c7250e8a104c39042b3828e0acc1e0454794a6292c51f859b0a8e289a689c1551905342e3d48b4894870eb45214ce999062b2602781fe94871004521458d95922c945e38bbd13d2163456f4ac999d2342c5648c0d16de27642c68b0a99d32e745d38b190d3a33a2421c5bb108618ca2c6c69d0b192b265648c0d15bd342e5bc8c0d178d33a667489e28b1b0d9c7a486eb0b1a3832674cb9d15aa2e9c3628cdb86ce1baa4e2c01f00522712668ca430746405c5ec4c6582560ec25b1cb63181a2ec2630c2cd0d192b2e3a68468948701f40e783a3131b268c2d3898c9103169c39041238ae614c203ec07d149601f4535807d132e294c51f85dd0746265c091807d17d628fa3e2c6b50a1b2f6444083a9075612ba03ec1230a1a01f43e28bc891cf1364289486d858a1a3a3e2c7c511ce290c62181af074610841788b7b0b36146c7ae90250c1e21b2521cbdb0bbe249c62181af074626162108f8f12170fb47ea48e78f8a166c2dd811d188606bc1d18a4290db242c60047c5932e2ea203ec07d10d9006613980190f8a45ea436cbb110da177455285dd0b72122439a87030e562ef432588e690db265c5c141078bca2a9a03ec1230a1a041c43685dd130a0e8c2cd8df50b7604740958a43035e26dc7a989290a7e14ec31a816f045e069403e8077015a3a5a4c2c3a30bba166c2dd811d0256290c0d785dd1f862614478860f09b2437a50dc4d90d15242e56584d90d1e17447c7902890db0e8c436859b16c6146c7a981af08420bc43598707121526a635a8e0a9217268c00f83b1023a320a436cd7112160e8c436843318f20fac81c486d874635c4485816f10da0fb404081a903e606aa436c41d17b2109435a89a88f231ad428f45fd8c96352a08cc3fd0359041e50d8791132e0e8c5d1851b10e621b42f588ff02de041c2cc898d1772268c30785fc820f146c0f084051eba3d4c307862d035e041c08c85d70842107475a84d5049e358a436c51b10da06bc5528f5290db0e8c21082f110da1cd250dc99716ad1e5e11d844c8f23265c5c745478bb61e422a1c51b0a86151c3158317211217e2286c9970a1a2864091879707461d145f58a1b14912fae2cd8b5b0b7606bc08e8a439346007c6414a1b9456286c2468fd10b722fac5214b5b936e28d428d8a648f2f265c51f450d824614343cb4a1d96c228745d78f5317b51e5e4cb8ba90f2e46244ea81af07d62b8c6218b5b1646240c2468dde8f2f265c5d483a30f2e31847c78c6519872b2c3b389a3003e00b425d851c990707ec0ff80f5015931961d181af082e310c5ad8add164616144ba8525120531861d18421035e2f24621c9b716f6146c6034797932e2d845978a1d175e2f6c2468f530f2e06bc35a8bd8981b166c7a94bf7803e00b425d4bb380920ba25d6c51b206914360918997175a1ad45d9850c97d716645e64bb396e6177439a87010e061cac2dc83af09120a2c28e864b105e12345a1450d8a1a2c643538ba6975b048c5d6848917662dcc2ee87350e0216e25eccacb0ece170a5e6c7251a152ece4cb8bad0912048c5ab8b8316322e3c5d185850a36150a286cb190a1a2e3a5d6cb9f168d2dce5988bb116e617846fa4b9f855a147a5a3cb470a452dce5b1848d16612d7e327864d13fd2d1e2098aca95c72d7c5a24a978bba17842f288e088a72d9435d8ae3033230344ff412382462dcc5b28acb114a1aec29185c309421d9c54b89ed08a6115c5a34b738d76073c0e381cb16ca104c2e1852309420a747c189ff0c4e330a5b2c6bb0146426a5afc5df0bc62cba55ccb8f0bce2c6251bcb8f0bd623fa209c1cb038e073c327864d1f062ae44ff4123914a1aec3af8123094212d451b8a971596170c3b3871f096a12842094acb8e3a193c4d14ab5956a2b2a54bc41d08160ea454b44138e4a1d14390841313da033c0688808938b05544e24a37914a1d7c09184b50942073c0e381cb146e2d7c14e8cc313fd2d7e35d8ebb15ad2cae3958a60946f1aec31380d316563e0a50ecbaf0b362e3250cca19144a29442ed8a3c9433287482a85e71431287650e85e1146d2ad62f38ab4968f018403282ec968b243c47585db11f9048e35d88810d76265c0918e2d0aa1048e0e586bb0e4a1d1409185570146148c28f871b0e3a35043ca4b419c5e2082505ca0b152d2cd64f68406952f2a5c4ff4b2b853a2b5a574c1230aa12b8e5458550932f206457185a11fca) (ReplayFast.packedGroup 6 0x27f43a2858d0e4e2744420859f183a11bc0a48fa72092293a2c6c81d0a8608c45c78a530bca1634488481d903a08c44e88a52903b20741188b8f10e2294a40ec23114a635545d84543846210045288231080204f40a583c1110627f43a28842846322f44ba88ab0bd6150c4fe874504621c9c44d8c1d0b3e3f040a4846f103a3e9c82488b491370a3c1da8cd3023a226a45ec5430462167c3838a00915708c42a18975108f28bc60e45438a9625d44238baf0bd61774455854314c922ae4d28fc11155150e3238975175e17ac2f38a29108e08c47e0859f117611bc4018489117a150c32f4baf8462167c7e0872712ea211c50a88c704764064224844d14d2143621283610a1a1bda574c3e914e31d6c8b54a298462167c3938a0b039e211c514870713d128a62cf87271416073c525488993fa073c2d38a85083a268c2be86250c4610f400f8025005a14c444480da8e0f0a3c3834975827a167c200884714d6227c383c3b5075e04743838a290845226e2448472908f08c40a5884690870aa414d872909a63d3c3cd842289a70a6c154802e85670b2c32884d30d1d08f63b381f3077908c62a5813d080208c415985dd047a43e4421859b1a1e37d48668489146a21d480c8a6890eb1adc57485510c1e145c2fc484393d229ec525423d856640fc2ee8843047a21c62cd8974847b08f4482484395be237444d8d1c85672b544f182b3147e0a3c7a690490bd62e7447f83638596242a159d03f11fe08f611d8449084a330a118c13d039e1d9c11885dd047a2804159919314c908f609e82310bba073c21082f113a6145c2be902f0b32183c4214231839e1084178841d084a1d9c56a887513c621c45d182b3147e0a3c7a390c113a611242238697047a08c41b18d2b133504f609e8a1d880201f45fa413d88022f8c09e8401140d265e21983eb143d26161fe8ab0827b2614689813d0802265c5358bc9051e3454497825118f210cc1f582f108c20d8418d4997839e46224c2c401140e0e8c2008c070802344c09e8985132d26fe26c850a932f29ac57f8bc9051e34545b18cd3125e2dec2448491169e265c0d78fc3136e183c5168c090d6e2ba24cbc28f08421d9c1788f8f06360d8489a4985874604f40e78985132d04f61ce87291a26100409e8beb1a8229c43b381af175e2f7c4df8a1c975f0e743b381af080235045d78bdb110641f44db8b2f0a2e146c1f9829b05522d841de89ff03ee12642a94beb880204f45ed89ef073a344c5728d77175e2fac159828b0ece334c0d78489136e145c5168bdf1b0f1adc2a84d798d6e15626a0c39d1a8104f6689839d080235dc5e4813d108d35de1ce8d558e52073c2d38a0a827b047409e8d1d125d35060e787671f3d344e2008ba894f70a3c73391b51e990a464e986470d5e15a46bb86a106ce3d1c53d8d730dda0a4407287e70926459c2c74d0f8bba3d346fa86590e6d342e3508cf296bf1bfc32e45bf89263fcc5af85be99e734a437583131335334607886e7067a4012661c3e3143d31a68e585509887334c2db83b497d72f6c5d789ef16c62d825f0c6b71b052f662498491160d2df67ab8bb8943f0e8c50f901c93fb00a44fe4b75814608025b9c3ab13451f2602887c896c7146c8d94b5f823a0a2c1e04b5b89b22df25a3c5890c692be64fa87971235121e23f8d910b521e6c3288486953b177c095894e95173d1c17883a3080e10946644a4382560ed2516c51706ce0c840468cd30912154a515c3fb083d1e5e1b387969453122432f4a0b8e8a33cc4d149c58a2e274a4cdc6470d5d265e4e289a2836f019c0db498d851e0eba449c23b14e9221637e82df0a1d21ce2498d7290cf174c2ea85770c4d1f1600f80291a25151e02581548a1b1d144cd407d80fa073c668807d073a073c4c644538bd22c5a159c3e307210a860d78d0e80fb0a84286872d00fa0acc25386bb0f8a114c159c2b30a1a1cb403e82a110ce22142a34867932e0acc286872d00fa0e745c78be110ce3fb4573486793e22f741b38b63035e456480042b38a1a1cb403e82a10566129c35d87c50566114e452850d0e5a01f41ce8fed0ebd0ace286872d00fa0a844cb82b308a6224c2a34453873a2e8c5ba8c050bba16242298fed15f1114e54e8323a07e24a2159c9970a1a1cb403e839d05420acc35a854717b206bc43f8867181a21ca159c9970a1a1cb403e839d05662f1c5c18b5d0bba16241918fed15bd0c8e54e84528567265c286872d00fa0e741598a0b16ae21cc5d3851b16be0c8c3854a0b8bba166c1ce89758b76226e08e884787c60ef22c6c3f918d114362868bc914861634525450d8a1a211c03e839d1fd9211e7dd850d854214342538b650d762d1a3e2c5511516151a286c2a1132e143403e8aff1136281c5d48c43035e40043e2842519923022286ca43132e14342c68a3e8a1b0a84521858d108e2d6c7dc81af0e9a14322c6c39d0b19151e1ce82b316be1ad43e28de30a8e170a2c6c3fb14ed151e0e5918e86471224155851c85430c8c03e839d1fda0a82209c5a90e410a861508323082601f44ba8b308543151c191841300fa265c83a82a08a8f0c8c20988a50ebe01f42a389751649151e1ce82b30a8e17742c689759c5e0a861ce86bb17b2072c1598b5f0a46170c25082a08b1b37d439a84890e563d7c5a145478d76))) (q (ReplayFast.packedGroup 6 0x207640e8ab88f0f3fe43c3862690b7029c2aa484f82de0f72419c833157a2b4c2ed8ae490672ad42f085dd156d20be5a78ba90bb62f8a40ec5e10bba2cc23aac10d021e1c82330c0cd01ae09aa123c24f048d17e610e84408b7b1cac579444b80c6033c22083dc886f026c0fe43238b5e164a190c1750bb10a865958732852310d421b423d847a0eea0c3cbdb030d06561ff85c6830f01f41d185bd030e1d6435b86410c72149c0fa842113460c140128f92830f061c39385bd074601f43a28c1d0b3e19845054187852228040ca8291030e0a846028d6914c90a865d185e50645061e148807d030e322c601418780fa06542de8291030e0a841d1874506ce2fac531828f1e8e0c84178808d080e1094225822f18d10a866458af685230654150829113c6281403e85e50b7a0e8c3a286a11172094c320863b1ae61d343a5885a8b7f094c1b1c16f07da34ea148c5bd074601f43a283630bca1d54148881d1186291c129863b0b7e31a2148c9e7103a18a40f0883304a6292c2cd863b1a160a4430786ab0bf11d562f283a300fa18a40f0903f125a179445e88dc86c70d8c5d386a1218228fa1b1c5bd074601f43a283e3109d0a8603e82a11916281a150c889032a061c2de83a300fa322c3aa83631812166c1d1807d06ce0a821b1cafb20fa0d8c55e475591422b722dec3a30b790a86223844d084a08bc20e82a10c7516f60e78421134620bc18289a4830f01f43aa8a07113e01f43aa903f0e520e8c3a285bd1742300c57b8927030e2f02427c3bb077a19843b345bf813a183c0e3861f1f8606bc2df4363909e27fc1b1489f8746073c800882f087a26922dec07d0eaa40fc39483a30e8a2bfc6048ba9125e28bc5e481878b363db411781870c8218ec2de874d10b7187c2448ea70aa11d563aa8c548a4f15544d885271ef9211e7e088c69067179440e88c6905f01f442d82490c7516fe20e89a3106610820cac3a3032a16fc393882f00f919860f981f718d116fe3308195108e19842df819514ca307432389fd0e4e1d140a4859f08de37442448fa70cb621f634b86a114b919861d1866090eb073c2be4661832a1c9c03e8661105f30742cf8a0b03e63092330c5bf032a1c9c03e874517d60e8c4fe8c1d0b3e21f4676814908de282c6e8879b0cc219540f981f70f2a1b545778c690a6a301c417889f14d520ce0128ca8905f3b8c77386ab1dd11f161768cdf05cd17fe34c8bfc8b7f27440ca450d87e62ac20cac3a30a1a06542df8ba312ea01f43ac872917c235545e188331be916fe28681950bfe16fc3e2882f13d243344ec85bf0f8a27a42cd8df5091221d2417c1950a1a17fc2df882f0b3643346fa8489092229ec6c08875142e26fc518482f832a14342ff85bf0f8a16fc8c98a4a8b7f01f43ac872917c235542df89c11bea12242488735105e26fc58549c18b7e2d722ffc50d032a17fc4f18195232628fa3e2c07d0eb2293c3e245ff80fa35545c187590e522f843238b570a361acc1788421035e2a942ff450d832a14344e08a05232629a24f3c6a1218228524e0d019032925d65329193140114360ca89750a1a270480c89e716e243345df49e793ce43345bc49e78b7e2d62286c50d138121c626983ba8a1b406403e8bc71bea1224438850c917b0a441b388bc938340645d3497590fa01f20cac3a30329240e2498974832b06545f5888900fa21f45ee488997d62ea243ec619150906565f5854b03291b06501828f14cd065603e88891752065457b8bc10b3637d424485bb023a21c43b386c1078221d44e048718b3606bc2fd89b70c1e145c31d81f50aa506564448ba910e201f435b875917c21d1467f819510fa166c57c487d93ce2924147807d184a35240fa876690e3281c4448ba910e221f4450859b145922865d48889178a0d9c524828f1142292403e874518d2094c521890298d318ec320861f0e9a1d2c753855490fb2b7457d887d0b360d8c2dc84d918871224285487d95f641f455e487190e21ca44fe874510fa0f8c1de83bb0ece134c0fb8d910f36154a4ffc4d90566446c42189fe97d7322c03e4bdd979243345bd4bdb80fa2ebe3ae82590c811f1603e81cf13461f141298640838f071c42d4af98d6e16e42448c68949f1adc03e8759039e293c01289a2832b1adc2aa81950ae626c2527c1cf231a10742108fb10c3618746544a2d940e2bfc6048367145e2f242dd811d0d8206bc2ff8a2d05160a3c1e08a6a945f01f40e7841d08420bc41aa89a50c3a271481749a580fa073c4d18fb1004a036c294861b205d25d62488b088d83107436081fa86c72bdc578813d8d2a1b14679407d80fa04f41b18bd08b33192435743638a960d8a286c7290ece282c1e085991a850d8e1d1813d00fa0d8c7e0859f0e4e2bb448d8af904762fcc224850d08990d8e4ba813d00fa22244d28363145317745cb436394b62e5c5db87351a2a1cac48d836317d1269681f89a50bba28762f588f4934b2e5c4388bb691131d140e785a71112268c210872915dd25d609e8a1c917b31fc223413d874604f245ac75b06fa11a22a1c251130908c626d868a827b08c44f8813d0b3e1c1c2a148ab8e4221b63288f9688cb10cc1f58464827b08c409e8bdc903b0a3c621413d8462150c40e813c9087194c436481d971e29ec4f8458d81020baa2a1c5430462) (q (ReplayFast.packedGroup 6 0x2ba552ca0507b6104c55249518cfe33bc86182be8fd3001c0f1401582fe1fa42768f870ec6005400289509a87021c6fb49319262113262cc2a71c152e26022808296270b243464b0d8a4620b42574ab78602102a4f3c35119c919e662c86f2889702040b781a8870b439c58985e7171107467568e5702f63af2068c09b0709009e35a802705560f8c4f340278d6a009c06880a7054e42f2068c02701a219e422581d08cf31ad43ac8fd30de63d7c88c855083a31ad401380d10eb21bf41c78fd30de6291c41684a1005e074430f85792035074654081d101b503460138a470d6a20b403e88650cf212c4069851f0a461c6c38e8423026e00bc03180cf01a211046954679956e009c4328a470cf2008c0308063018e033c0aa826b20ea218c7178a97161919e60138a470d6a20b433c8f5f0a4619346a18d779c1205cc0174d4398ba154233cc027148e1ad441684a10cf2192c6a14d5582e638226a1c71b005e35060b985d514ba174a69dc38f05cd19e633c8027148e12843928ab8949f05cc1ed467980fa1ad44168027148e2194250802f0e4a05cc2d586790ba6293c01d8a169a5744fc1ec4d159186434255bc44b004e291c35a882d156e148c38d871d0c9a345435a8ab70a46193438e871b105a009c523802f025e04a435a85230222193438d86b50cf2154268ac02f025e07340944d1382ce0f6a55bc6b5004e2adc33184a115ae04bc38e871b02521ad40138ab70cc6128456b871d00fa219408883ed07b60f64163897e8cf33e8433c4cf38e3e0f6263fc37b0da61bda55bc027148e1ad441684a1005e04bc03e88650e4a16ac0b483ed11860f64868811b225e25fa523c6b5096a2e7a432c6b50f2b1d6c7ef40278d6a20b43928027054e0e0c705851f0b860ccc38a871d0c9a013c4268a4700462222378c0f30159034e32684a30a45009e35a882d0e4a1ad401380d308961bf43a3830b1e9e1bc428f852308461c7409b87948de3009c225830b09462222225ce2f10c90c2e35a8199896e2e7a069c6b501a6382c16f82dd03660b4432587250ea21bc434640d399e60c2c069818f8c9e0a7416183a50511034e1c786b519e60e341bd819921ba009c06984b709461c9422581371f06063c6148ab718a3411c01d444b983a009a0ccc51f0a460b4416e8c7e81a733cc185838f004e128c25b80d309be066409b813f01061d0443288c3089600ba069c4b709460dec1c680d301ae230c220844b01a6128c25b88c31f0605cc602d14f07b122861ee82d10b861c741ec4199896e0e3c1c68fc10331112e327829d038b0b0c1444199815a320c100821904d5009e35a88a1208a1ad40138b9f1ebe22840e2851f1a26066469d8c55019630120e2cbbf0159066635a8027114233cc3928c2103322e7c28f85230c9a1c54689871d07da112c0e2812f005d07161f6844b19061e540b381c507b60f64163844091431ad401385230e3a147c679838d06f60b4416e88a0804f1ad401387590dfa009c35a87251a2a198c16f82d118a2385c6144d15804e1ad439285c30e2a30a2013c7df1a2a2efc01348df82de1752013c6b50fbe34546898c2121ba34ac1568d3b07da12ec01388df0dee20142bd884f058e1b7a69dcc55217e3012695c6b50fbe1bf43a387251a26170c38e884d0092014c17782e904020fb41638c049a2b33cc1c790dd1a291f7e35a8e0b0c960b2c34782ad0fbd34561c7838d0d6a308468a82ad097611d42ea817502de09ac62a4d1d8456110268ac37b071e0e3435a87250b861c5438e884d003601240298d1507da05bc1ec85f90345345668a86610401345606d917503fd344e3ad86fc9a1f14b42be8945044a036a685c6b50de533ce35a87251987452403e4c7f8e3a2282634c21903bd315610081fd021632da602c66103d92ff6029815497d70c1c8434be1805e072c5204a8387463f521bbc33106660ddc18742f385ea2122160c619150508e617982c104712f7625185a308452f0609d8056977f25d437b4b79845610725b8c1cb026a07fa55cc7431186220215dc2f300762ae415d4323839a0c8a185c34b06151fc63a8917703f9063e0c78530858340543f8831505811f9e01f87e696b30e741de4b4585ea0c6a595c22303bd2c3655e8820956f38a40fe8201156e042c83b805300762be623b802e95c714d432684770a31038629e80e0957b2af47548e3d02fe3a7a56ec15d001a1a4a55ecabd1c92061475b4abd82f205ec72849ff93fe26aa55cd0111c3d2ade01680290e86077c81880d7156b450401d4aa580c600ba542c42507b129ee62e81230ba1298e1ae86de94bb15dc26f49fd93fa281a527c22b0c4e03642204a4987360f5a523cf83005e03440f64a319b321bda517c5ab023528b62d781cd145a048c2be4a2d8a5a164c29881cd1f0519f601b867c942f230c3904a0587b604543904a018196032422049ff941a0bd453149fd980e0bd455949e78b861c741dd49cd826a00ba4e3c9c90bba271a1d0c39f074200ba461c3a51185112e03280d10895270680d8fc919d926964e689ef0bb627824bac0cb019a1b7a0e8c62103a1237e25d84750ba1230e1d3802e917b22f446f85eb161922f62f285dd11c122e602e8e4c88a72b8c5a28453171922861eb83db044e110244fc5ab074e1c82444cf4f005e04dc2e0482f905e) (ReplayFast.packedGroup 6 0x174c68f81971b79027639287230e4e032c06480cd00f6093c8438119040220cc04d809d134a12e41b38d9a92c3429439287270e2225842e885d31bd6136c26e816d097e036c03a804f00aa0b24100819705d52586852870f12c2263c26e857b0d15263e12380db044a07ea4b0c70f0e260b24347868d0b9e0d741ef495b8e461d2c129863d03f6183c30c81af1f862c8a2d9c8e9124216cc471811d0e4a1d2c39187290bb6256c52c8bcf025a263c129863d03f6183c30c81af1f862ed24adc921023a1d2c39187290d46299c5ef812d133a094c31e81fb0c1e18640d785fb1789248639287230e4e4142474c7250e4e23a478e86a50d4e2e4a474c8e302ee047439287270e5216cc2f085dd11d22c9c4ad907f04a6183c30c81fb163606bc2fd48e9823a1d2c3948a230d4204b44b08b2d04a618f40fd860f0c3206bc2fd8b2091c71c94490909d0bc2179447486a111c5427639287271e3a42362f686a511e93c763928727161e1a8458a49218e4a1c8c39389211e3a41465ca8ba50d462c5a78ec12b0bc524863928723123224ac35188ea8bc71c8c39488c50bc6289204cd0a50e4a1c8c39490b1217a287404c8a5120a22482528c7250e461c9c5cd409981321d2c3a78fd2885f0fa41eb4099a14a42f450e8099213a2944857908d214a1c4406b8f1d0e2643542e7842ea1ab42bc8468711218705d42e9457f8e2215fa846d0a5211a036a84ed0a50e9630b484e86a9150242fe30f86388d531d2c3204099a14a42f450e811d0e261d2c38886a909aa0b0c04c81730ba6046c11280db215e42745288a810c8128763928a1d0bca430c61690bf1226434634d8916a18717942ee89090d2e241a50ec7250e4e2e4461688f70d2e28745c248f7970e17ac47b5051a186296434a8a6681331aa426a84d1217a429408e87130e961d3c388802f0132036c0ba85d3044a087c11581fb07b2427416b86df0de924262ee85e51211026608e8725215e427404c8201150229445c890bf0bca17744834a518e4a1c8c3938b9b0e461ca4861905114a1427639287230e4e1ca441f90bf213a229c866c9770256250285fcb910d421a5c85f46a98e2217442ea8229217a4294289807f01b6187c84690cd17221aa4486c5dd0bca2432866c7250e461c9c3948a6b21862e6e5ca8ba50d2a2e6a861c7250e462484095892b0d2a246285fc5e5123d42f63878ee6a1630474225411984a20462225c3ed08951aa639287230e4e1a6c35086a897231c9439390b10d361a845c850b18e4a1c9c5c9869717310696388816d0ba6087c0d250af8e961d3c49c50a989aa144a852c71100c6019c2ea509d8e461c9c394909d0d2a2e940968a66a13b1c8c3938729173604b452f509b86f60b1c1764c2d8e961d3c616509393ce1bca616d045185a3092846c74b0e9e1c4406684d51ef21742844c12b125524863918729124204ac52f5087848e036c07b8200a0ff1c943a587270e52238c593895b04a618f283ec3f314e136661b08d98a0df1c9c3a8505b85ea3d1a300c4830c0214da82ac755005d3eb67d6852ca09b0a3c6b25047860610823edc01f0fb502c602580b0a0770a9c81cc6bd0b85345607c826496f3345401749e78af6279a59ac22516f100960168025003e2cd281bc5a10746075483750358b3e237a818c7430ea11bc602186f0a05f2ad423b803aa057167c5dc5029983a014c2374c598d7a3162812c57b1d79406635d851ea02f0f8c40b5015868a0afa4c4c6751311404e4218ea9005d40462b6903681bf037c0385007877211a275ec35d0db537366e6818b02fe3af2800c22f0c813fb623d84bc9fcb11c42b284c89f3700747cd4fdf844a075a7e8c7d10ed5056e139831302b53e6e01584bc8f13081c3c4815c82f305e473f4da78d7a148a120c0ef04812f9e0228f9a979701140aa46a997962e442ee8be68cdb19cc6d387bf0cda1aa24c4c9b5099225660088779802e1de246ec98915ce237411a895893133f444c4823312213f4611d823711513f36242857d0b2614747e4c477024530ee35a8c3a9f6f1d341964fa79b3e0b927d2c6b906593e5e1fe8a709f2b05bc0d54f9387d20f5c1ed82ed08720e2c40a4f7781d2375403841b980aa06e415a4f719d52230c7ea4f518c963b9a7a6c55d0b213c762e885d50452036c774c07f0a253b9e26c917e9dc7015415a4ebb8da21a321fdc3fb05560eec38e8f710e9a170a75bc13107793ad604088e69d53194426d868e9163052c7e544858e36164c2be8485024522be75488b10bba22ba756c9e113de177c45b4ea98bd617944ed4ea7871a3a7e1f48e9785960b9a74acf1d1dfa3a542ce83151df1395e7a7846e9ca3092c21d84609c9b0aac7164e498b56175271ec3e11f9538b61f088169b33191c6cc865c9c3f3df48894e1180aa2be2702c339200d1ed607887b49bef016483f4ded81e20dbc2c886670fa536a62af8da89bcf0d4c06d4d718aca11c42634aa5842a0592441c0e900e121de2558de290d31154176484187fa06aa412c5c5110638a4033806500c6006c0128e090baa3744388871f0b4e21a4552887707da0f8c4128d711081377e0bd81791ca5375e38e83da9b33266c14582f10659360635e8f670a3133be35e908c982f1aec60b47f384561fca201c6bd08050bde7d0803a8123037c04840af85ee)))) (q (q (ReplayFast.packedGroup 6 0x9d402080db037608647388e73238e4582020c66d1cf23a3c1a88e7d01e21ba48838275067e3a0c73b8b8d00820c4c88a8609052d19b633686698cd23a2c0248e8f01f2020c2848e8900be3a12336ce8f1cf23a447418d631d1613ec883866c9ac73a3c37291328cdb39dc5c6866c8fdf1fbc0b14cf189c213fc26f84751d0520362bc80f900c2358c1ab8e8101b606ec1a282191ce239cc3c0879d20463b3c8a747af8cea19cc74287af1d21199674886e70ac603c4337833501b213644068e7100b6084c0098e7906a639ec3328cf08027084c02d878d219e0dac85980128f1b0034007878c901b136c406516183c6407c3c050cb8dce432a8afce7107aa3a028acce890abe15848808e849b6700dc6d9806c9f1715847c5506d831640ca137c41700ce08ac2bb8ca901ba09bc73e80fb060e38d473b817f20da1ecc73c506d87023d6a48ace7f05a639da137c4170aee08ac654826f1d0e180c48a426f8aee08ac6548e8b00b6105c0c0826f03c241b28aac6731d1d453e8838e768027004c0f14add8fee1fd48488adca29713b489f897c85fb018417e49e589e23a2a15fc9e5057d323e3cd8c8ea29339fc8a2c3cf1ce11326264913f8cea3a3a89ac0371f09448e2b18e909f0b03ac0384669834239fa02fc0f9223201842af805f226a00442388e87227e448c2ba91450cea39e41ad80db0406087c10e8e8d1d0218ac7c291328bdf19a42f75145a232157c2665135a26a44fe74890d7226544d688c855f098e448e07c911900c2157c3f590c920461fdc89a91291cfa448c8935135a1921fdc88c855f0af63a343159127226739f4894c2e31cfd449e07886e90b29448e3158e8d043e036c19a835706b639ec73c82750cea078a88fd0d71d1d44662748e8aa22b0c4c1b75113879e39fa300c5730c01443610c8e74a2130f2c73f4ea581123a9287dc67f0ada432485984c9002e368a365c6731caa1efc33b86cb0d5643ec74346cb8d9641462b18e8890a719cc4299050a20f0b8473f50fb9d12435c7428fa1220e43ec7405107842e083c74686031ce543ee74490d71d0a43ec739820d0422440e73891018b9e3a3287dc6031d1a085473890f9879a39fa873ce7501fe08244028e8090a7000c0078852a1cb022c2ae90b8a1c7173c73850e19ce2436e663900ea1b3111474050d78dce0cf433884eb0abe13343f586658cca1b3a86ace7d067a03c427690111cf219f633e8cb585a639fa33ece8f0ce219f473b4a979d1613bc74747ad8dce1eb2406c3490ac6137c2e7866f1d1a3a2c10b86cf0c2a184c40648f38f02468c65a44e789ce397c2768f2689cf138c2738e6888a7114c45ec8bd152e17b42f388f2a18b02a42ac509d8952423603c85149d670eec7e5805102a1393e2f285eb17091eb607887ac95cf3b4472781831d652b5656a8ae70bba2bfa844ca0713e217744f14e9b830606240c58e9a8edb039c3b64ead95a6255c0968a12915f22bc75650879fbe23fa758c8c307b114fe8438eb10a7e3a22843c5410a763a1a83fc055098123a602787250e4e23a2838c05302ad23a623b88e89e9b14ec7a65051868e42e2366c3430d99413e126863a9fbf436c8d089429a43045c0eb46498c9234827e7c2371f9d3de61298c249ecf0b2c1764f1d8516405a721cd25023a37aa0f5c23303d537ae1f18fca934f04944d34c9b8d7a41c2616c4ab10312f1635b86f2976b0f8c1cd8a76971b39dc32c8e82965b326c7214b2385961a3c38e83d695af1aec56b4b2185960e0c35c82e705d20fb46cf8332963704cc0b481a8961f12c47b38c1694af0cc419990c50fd9295601585ad0afa3f7c2964a23805e075452049498d7a12dc4a4498f866203dc05543998c9e0a7c60b4121873204841d848eb988a23ac70c4085a30602124c2c7230e4e1ca453390891749256e07c8cde924313b427c8920924f1d2c3a786fc9243248470148eb89da380a460c45507ad21f643e8a550d36295a45fc4d50ba922ee07580e91b41178e896868c8133256c04c88eb0b6e178c09588bb0bc21c9448d88ed217a412449148bb8e461c9448c8d73124d178e39287230e5222ec2f18a59217a356452f48bb8e521c942f085e51176230445f49638706410a4adc8eb0e4e256c47f87230e4e2ea439385ed1631256e04c87230e4e42f45ce8f73175115fe354857f04ae256a4b0c7110c4a430a4adc74b217e036a460c7290e46231485e9049118124866f78055032d23ae1f680991b891f7682987dc91d3153426048e384be2612419c7110ba518b64c3812d17190dee39487230e4e286439289a5051e06965ca904f179d04662f0837a813b2c9c8278b0e8133026404e8119023a1d2c3a786fd071e0694186c74b0e9e1bcc7e990a50e223de418680da834b05b40d2857f05c6069a1bdc5e71709046604c8119013a1c9c1bd88bd0b674294616437b8e4a1c9c2f0908c8233027408c84ef0a02141c27d87250e4e379461e8df9049f01243d141978e4a1c9c3d14119823a1c8c3938729162e2894096812b12c623ac85790a50e961d3c3888119032e17442bc86f2832f035c3a5874f1ef1046685287130e961d3c08c898f06f61bd41ae835b0a4904663888bb8813b429408e87250e461ca438888e311d224842db85b31696289459c8b37025a258c4ad8b2f013a2584307862d0c56) (q (ReplayFast.packedGroup 6 0x1114367815b05aa39da2b7c6cf041e044473980870b023a342b786111c6a45543678dff229d1846107878910a63a3a2c0c53f00ba1b3c1078115022239cc043833f22b61f4481185811d02184471a81bb1cea1dac3728e8e8c23083c02e81111ce6021c19f90cf0b9e3a144f290fa8b030d5473d82751b461842107c11501960444739833f004602cc1088205041e3a3473a8e81100a06ec1ac8e911c6a39e42e78e8513ca4042290d119202238d208ac115099343e47404115822239cc0898101005210942c085210f4e04542bd85751d1a3a1c2fa84090991045629087a70b0216540888e73084a444c73c8115022600a46278c4d0c2a19bc3418e850992083c19f810100561024752866983861594317c5f10a6e3a1a30ac6df0b0114862ca81111ce6083c8898e7900ba021c19f91590a4118462e78e848bef158474445818b0216560758e888993132473d45819d220444739820f222639e402e8087067e14fc29090cf0c2643242c08e850cfe1de42674581822239cc10785cf0aa73a3474586151d1114fe08981110ade15b47468fa31d09132620e830e892f1a1c390447189d6133219fc33f0f5e39f419d8db088d7105c739434982ca3e246b84345871e1b6219fc335004600a40098e79068e0ce419f8e911cfa39ec1a280db06120e2446843459cf20cfc73d833500520c3c1a38e910aea3a1c2bc8e8508e215ec7468e89067e39ec1a28e810186040420284171ce617d43d290c922321322137c217079a3a02122c673068e078c3df86770cd108a62b18349219d02e6335919b1d0602e46d48e848173138431880eb01ce3a342b0820b0b1e14e405c8f6081cf13843188e8f224e158c0738e90840703ac743853f0aba163a073c22f00ce0d8410190e701cd080e747806704063a0403f880484071ba431880eb088a1dac3e7860d1c42438a073c22f06c238d407f818b100a436403940c98af2004c1a882fc817317c430840419d1e010423e8e8708ea3a0c2358e890aa614fc2ae8e8909ee03ac0dd8e751d1618c4580858f0fee1f8424b8e7705be39f43748c25160d01062bb81bb1cea29742e78e8b1ce2010473c86891d223a3c0648e890ac602e2064c013066a0cf406440b9840e016c07586310dc6140456e8594808301047448577037639d400980b9066a0ce4064c2fd1cf902e652e866f0b9e39c410380151d0203ac7528d431cf609bc7394041837639d42e78e71040e297433780c30fdd00567f490148027080c0738e791d1203ac02088c91c6a06ec73a80131d1a08a411582251ce23a047398ca5068a021c00a8c950b0217da00ac0131d1a08a473888c91c6a06ec36e8e748027232471a804109c23a24064801302ee020c0248e8309ee3a3a009ce89119238d40dd8e750c5e158407580e71cf2017410180131ce2089c1108e811ce60d1404385210c1a02e412240139d1215844648e35037639d402084e101d6005474280e71cf223841118e81068a004c3378c5d1d0e022c3f148e1919238d40738e7911c20ce489948e19ce63a242b080eb1a85232602087899d121da62828e8e80833a2407580410ac23a343b48b8d1c691da67458e8900821584746822b1d0208a4738821f1cea089465280eb0c6206042fbc0b90f1101067448203008239d42fb8e81044e088c1158e71194a3a3436e8e8b02ba1e7c33586148dbb060474545f78dba004a05cc4452265004e0738e791d1203ac0098203068a06c2009ce8901d6039c73c8087017239cc11082231ce2004c74040419d1203ac36e80e71cf2080c0208219043a38d47398e81010e0d1485c40eb81d603bc2fb46dd8cde039c73c80d701aa3a3c33986df1d21005636e80148437138c40040159d120054738821b1cea08a4746862f1d1618ec3b484e902da238236ece890abe005473882211ce6021c10180e71cf2017410d8e7501de089c7408345219e43241148e8d01ae03542708f8b0dc21334673866f0dba3a423b4c0151ce2089c7408e890abe232200ace890ed239d4077855f01ce39e402e820320163a041118e73010e420c00a90cf21924464266401581ce39e419c8e7d1d121da473a855f01de00546b1508381ce44fc73c500b9d121da473a855f01de039c73c8345227e004a3b4ce890abe039c73c80410432087471a8e731d0203ac3b44d63a25238d2429c34710a52e360738e79040608a4115821f1ce23a048058e748f1714146b140e7901a2e3407346cf81da03a42fbce75037638d21b8c33d0d9d039e65a8e770f16017c71a803701d201b43ba908106e239fc1e78e8f1ce217dc073910d1ce50dc610e8227044639d41b88e709b6344247404d638ac237da464ce8b171a38d40dd8e75030239c473f822105b60b8c1708e731cf239f473b827101da23225c6ce8b198e062c10d8e7492fb062c745480d80be38d23c5c7af1cf9039e3d780e686e31e2c73940e7901a3a4471a80e71d02080c06b80d51cfa0cec22290830fa20dc437086da901b38d40738e810f5e39f4372876b0f9a32d44c991c31ced1ebe16b8e7e8d9f1b941b846cb80ce036c6548359069e39ec73c8e7d011209d43d780e90d9636c2336c5051d1119a61a3855b0d9d1826279867512f90a5e16c911f1cf906ee020805f85b639fa020ce8b1d1219a43368e791d1e03e4030805f1d0a15e44068e7b067e) (ReplayFast.packedGroup 6 0x39ec00a834f1caa3a043dd905f235e184c3ba81791d0a15b40734179808238d467880411c6a02ce81980b3198d03ae1a380411c6a156c2ca80e71d0a15dc2b88e891d1a3a1c371850521ca0914108821704ea39cc7408e7b082e0c1c1388e7681cf13cc3b840bb808238d400983511d12036c075855b0af215d47428e871be21fac811898b006e39dc1688e790082182471a405f805e11d423e8e831d0e13dc7a64041a2660104744405d82f2075a020c05f1d1e1ba40dd8e75008239c4101805d1d0a02ec3e986671d1614043b79100817706ec73a876b0991017619c855f09d619d489387f7219242cc3fd404186721b3c74781bb1cea081c0208e850abe13ac4c4404184063a2c05d81bb1cea081c19c805d1d1e1ba436780610a023e2c746804100fe08a42b18e91100a039c7408fd10ff108a619c805d1efd02ee0dd8e75040e0ce402e86cf1d1e02ec745850103022b748934203837639d43188e8a82cb39f437486cf0af215c47488e8702ca09dc13f8e77119639ea0b2c5711d0e15dc74685791d221b3c00381c3101a14140b241c3842a085c8af416580b2022c19e855b219637dc665803108ea3e0a064c7af1d16140c2bb806500b2004c73e85cf1ce2331c06489930386059406d41c381d60d641a9835b1d0239ec7488213011208a20bcc405085505960b28e7f02f20f3c6634179a28a1dd41e58e812102084c0b14165922a045e01b80dd00e1045619c89932166083a089d1271d1d02e6738821321c1005671a86cf1cfa0d441a6834b1d2239e473d86731caa1efc8cd80151d0a13cc67340159c6a1b3c73e834d1cf20d447488673069639ec72a87bb0c2646bc1a78e81002a02ce00380130b9e3a346cb8617018a10142f880b8802b39c466386cf1cfa0d3473c834f1d020d4474886730166005205cc1df1ce502d600980651bce39ec3ba867b01b644b41ad8e7d1d221b942b486cc8023442473c40078056001c74280b51ce600442ad856b0aca3a3474386030a6d00467448595022a39e40038e85022639c419f80111cea081c0b04011800e3a1408a8e792232008c05c8e9100223a344f38e7d037638d489f8e0481733a240038e85022a39e433f8595022639c419f80b9040e39d40dd8520822b04541a98e7b01120cfc1a68e7d0d9e044c738805b06b23a0410990cf2122040408b8e75192a1d8c0bc82db1c69045e0dd8e35022a0d3473e86cf022639c41ac8e8104260d4c73d8089067e04046638c94822b044c738833f0202165408b8e91022a0dac1098db0822f3a2408b8e35000e19f47424117800e0a5c742401182ca39e400881131ce2085405a8e73067e04042ca836b011239ec20b88f88023004408980b51ce6045c1ec4011800e3a1408081131ce22a943cf919b02ca39e410a833f05ae070c73e84c70d9e00441b541c385b63a3c2798e3482cb16540b24115816a39cc01580290112022c73d81151d0d05960898e71042a001c742833f02c344fc05c41158aea0c3c0ea8536817326d44ac84ce816b06bc08983a7145d017e02f8e7880df105c73d4007822639c419f8101000e156c2bb85711d1a3a1c7448215011603ac1b540079d1200ac00384df0cde044c738833f01d602e47468e8b008238d408a8161198e140c73e879d1f0e02d4811877b1cf21fa40374041837601040c08e74822b3a2c08981611f0e331c281877b019102e6075802b000e137c33785ab022639c419f8101189e313410a856106d6021c3c68e731cf2045c24b4007822613840b28f870ef602e471a80071cf202d473e8cc701931b3c81940b58026070c1a6912d20a20452003c0b91c6a05947c3877b0f3a408c270833f041e001c73e80b5038502e60b2879f0cce13840dd85091cea3a247418e8b0c62080c05c8e7d03860324891400789c20cfc0038070841f220c003c007057105960898e7102ca081c73a81bb1c6a05860898e710202331c0b04165822639c408081648387044c738805b067e04040e1834f06963a0473d821301121e3c2ca90ce8387044c738833f0202008c00980db05fa037407e8e891c6a39d40bf820702ba32547c380030ef61da4037415b8f5e39e208ace910d120d12089c33f020200ac0888e73010e045410781131d220d441ae835706b639f47408e7b1cf21b3c204805d02b63a142e78e8d19d63a1c2fa85672095056e08a81131d220d6c73c83571cf609d419f815b227e078a0adc11502263a441ad8e7900ba0444739835d1d020d5c73d840906a239f4367820f01b2021c19f810100561edc859905d0cd2433a089c11502b639f41a5834d1cf639e40e187b7022619bc72a4113822a056c73e834d1cf20444739834f1d020d2c73d84090226106c74786731551070e0888e73022a056c73e834f1d020d2c73d8409069a39e413a820f01b20cfc080802b21d2417417f81c30d5618ba0adc5811d0a15bc73c815b1c6a01640888e73022a0d6474083531cf61b3c10780d90196021c19f81010056004c164853f09be456c867834102d213843e8899303c23a2c81983710316110c1318e748b0315bc73c815b1c6a01640888e73022a0d6474083531cf61b3c10780cb010e0cfc08080130ada456c1a087d103c20dc422184451cea204473f43718d9e0dc4747415b822239cc08a856f1cf20d6474083531cf6102474081bb1cea))) (q (q (ReplayFast.packedGroup 6 0x338205cc74d08c502de11281de816b0e8c65140b383a202cc74e81891c8902ce0c1817d1c75021e27384f91cc9005e032801680df3734573406d872e0a3c17982f5063e079c1d9405f8e8a44bc220405d894a11ca020c4ab08461c6c6f140158d7a1462009c74d0aa1004635f885a801f158410b869280130d7464f400796662cfc59b8b4a800b153486e4003800e056c73f8003001239c40208e35001e39d40bf800501ba004473b91c30eea420405f81628023000c19c82dd1cf9003e00280fd000f39f4001833b1d020ce400840038006001c73c80c1001239c400280dd0082436c71a400781820024738800501ba010471a8cb51cee001c6608e7502fe36ca003c0071d0a010471a85610191001e2af8e888007000c73c9109000d00361ce83c08007003c00380091ce2001406e80411c6a0164009844300061dd43bd80150c1a39d4103876d0d26021c0f74003800a03740208e3500da0174001800c802b114473f4013800e002473880050196004c00a800d041a39cc02e877520be1104303806e80bb00140048e71040e39d466080dd008238d43b49032801b003473e80091ce2010445c8e34802b0024738800501ba010471a80b7201d00360048e71000a03740208e3501fa381c73a4007801239c47408213000a037406380411c6a001c00a8e7900be0224045800d1cf63a1c13f805d1d06384473b80b3198239d40bf87988167003400180091ce202cc3ba90811b1902ce0208e35000a03743b4807080bb017c0068003001239c4109800501ba010471a805d1cfa03f47448e7509f205fc8d4405d80be021c739808b1d0e022473d800d001239c41098005008238d400380130166330473a817f088a05748b6879d03c2041402e40b3800a03740208e3509f202cc3be877f0fa2199c74786e90b220dbc29c8311204d02ce02081651c69017e0048e710426001406e80411c6a016434987751d12017c0b28e8280bf00247388213008238d400280dd018e001c6278c4d1cfe0f1c00b8e77006e1da46fb401784ee323a00ac0091ce23a04109800501ba010471a91df001f010471a8cc7001300140208e35001203f473a897d22b2005482f800500123a2406e80411c6a313c62691131cf20e2c1c08607002e39ec1d1800f068e3a447d7872122961734742400fa22639e400a905f0c0e39ec00280090716005c8ac80fd1cea03740208e3500b21ecc15c8e77001e0b74349901d040a11aa00bd1131cf2005482f86071cf6001400483071cee3f9c5008e80802b1dd4002800901fa39d474480dd008238d4745850320d9002674580411c6a00242838e8e8013002474285cf1d1a3a2c0208e351cfa444c73c81150fee3a242b0862b0225002673e91131cf20ce4004877520a6417c54b913f03c6005c2654009808238d473e91131cf2001406e80c7000e313c62680091d1a172c74584f1022e01c473b803901ce3e046478e8280130ce40208e35000a15ac00a820b1cea330488c80b3041e002443c87be802b001406e8160800b017c7428179000a15dc05d8e8c800b03ac7408179016a017c7428067008238d400980051ce20854746880501723a42002ce89016a017c74280051cf200540208e350b9e3a2c74685030c5604543fb811281d705e402f80eb1d0905e674480b5002a001473c8339008238d436781791d0600e427c81651bee1dd400787b082f306dc73d8e89016a017c7428067002a001473c8339008238d43678059002611d40bc90cf01163a1c2b88ca901b63a041ab8e910cca001473c9155111d05e60db8e7b1d12017c7428067002a004c0bc81bb09be32a406d8e8106ae19920ddc015000a39e419c86cf008238d402c80b500be3a142b88e870116423c33585770aa506de05a8015000a39e4367880e82f3010471a8015000a39e4270811482cb00e427c8f8481d7084c10b910281cf0f2473f40b98d963a3a05ace890bee3a3400a80051cf20ce436780411c6a02d405c8e8100be3a140338563100a3a4205ac05f1d0a173c2fb8e8c80bf3a2400a80051cf20ce40208e350d9e13b42af913f0ee1001600a8361008238d4002835b1d223a2402f90d51d09017e02f800506b63a4400a8e8906b23a041a98e7b066a1b3c0208e351d1e141407382c91cee317405a405f800a0d6c74880151d121b9c2b183531cf602241ac8e81066a019436780411c6a13840738e7704ee447c7428e8f00be03260648e8c80bf010471a8059000e085c3c5869300621fd402f40e78112016401b831304e601c43ba877d21fe1f4417d917b01ce0db421486c70d2502d613b8015008238d400283531cf60d6c74880d900ca001c74386ab016a25ac7418055005e11d474284f30ce20b2459e4005800a3a2205dc0bb1cfd0016032801506c2010471a80131d1e141406d81651d0a435c748857b0aea3a3474381c322920d246b8800523361dfc05940e7866e445205dc26f042a39c200ac0151cf902ce2768f84802b3a3c0ad8015002619cc33a8e911d0a0d440db4015808238d400a806500ce165473c8e8509e639fc16e8e7704e200dc038877520a6417c0f180c30999005605d8e91008238d400980e702f239e434880eb0fda036c73d8015069e395474087bb20be46bc3098775016601043368e3482f30b2c073c15b01763a440208e3500260d1c07587ed01b6) (ReplayFast.packedGroup 6 0x108a209c41316f11ed62d787b48f7f038c2d4899e8f77094c0fd47b58b5a00ba3d9c6bf0ab11ec610e82688483081c12047af81fa11541c947ad8c82087c31c427584ea1eb23d5c223082a34823d3c0e91baa25aa33dc67b1ee91e962f085dd13911e86030804520a91e7e02484c08f3b169c2e9478f800e3c5a3c6c56321951e2e79f86e51dfd1e266008c090d2a2fd23c3c9f914061a544f942719e323b947888f0b04e23bb23bcc7590ee31bf42aa80f70edf155468c85508edb16940a7476990d61c6c60b4129874e04a236ec59f08de40d436e902a8ec702047ca46ef82de0fb41ec46dd88ea297236cc59f183a40d42fd847508dd1b3e1c184c28d9b188486146cb830238da33fcfdf210e25e40928a3e8cfb05cc08d41578036008c03081568cf7297470445ef8bde1e7a33bc16f0ada307440c9035033a11d4334c8c30cd1055e0ab81a88cdb0a64152802e8cd73ea48384669a0ca3ac2332c665219a049c0928a3c8ccb23f4453812d118918be38e868c8c57222c53e4617872e319230aceab1bbe3ae2309c6131d921b9476e46138dd21b8c766461197be177c5d246098c322a3a302c28b111517fe15387908bfb1c7438c871f15de23e4667868c8bf704cc0a1802e82230e9c08845f786723242107c3fd041d17d610391b08b9714ac52a45958ac61ed22a6c0290a99061e32b81868b23141489a421b8abe086a089c629022508e682c82388b0306445f345719722294206fc03301bd15be1f58e50815707e4055456d8b3e40a2110c221201115ae38a86d50d1e15e43a18fa11d7a00ea2b4c27917d5159e2d38d0e8acb0e9c50243778d720dda2adc57b0f0d154e2b18cd0868f0d1c4a8454d803a28b211ec39d047901ce0c580728a7f00743d542bb8e8a0aea290c743110113c61d2860489db03d483c447180a23f12138c2711b461efc8cd867f0ada11c478b44e7809e11dc2a684bc88af115c3a844e58c063df2267c6b50da2135c8d24087810e139c27884e909ca3972043c087099e13f427a8e62899f3c842818e5a810f021c79144cd829204dc43644cb8e661bfc381865b10a20ec2264c6b920dd131e03e84af8d7e360a23ec4d9206911ee1c5825508d111ae1c684c288cf1c94699442b828612b4211441b893611ba204c1b50bf50f9e2bd86da87cb0b2c51d43e189b2429a1e3c7251bc10f163ef8f5e858306bc16043c18e4e30a2043c0871e610efe35e837f222d0ece6008c090d8a301a1c3c6b9054e26a411f917286e3424c37e436d87da0f8c0a9436b81fa09aa1acc3e7102d0d5e16886f486a7167c60e846f00a612f423d847708ea17541e683c9007633b21a2c4330746305219fc8590cb90cd619f874b068a201419a83e91fb10d2e35186a1169d0d265ec8b15091e2d4a19fc22b03fa0cd4100810b08662cac1a2880520ee15ec468835d0eb622d43a883c50dbe0cfc440434580ce018c7048f65068315ec531433f90da234402286ef01fd0cd61ae822b03fa11040e78ff9066a1d34320433586ba08ac0fe8441039e3fe43a2857b1d7a1aa4614431f8e3a0e9c1d284af1bc50c1e06086551f66007c0a742ff894e406217ec5d30ba205cc66b41dd8ae6489a0ebc1d703ba089429642fb80a625ec25f42c9803e00a40a842b98196119a157c0530ff90a5e1dc8cb684ff013c3fe42738eba360a137c1fd009607ea122c051009a07fa118c2c31fa908a617a8ad08423043c43d420f84b63f5a106c3ed058e10e4427420b847e298c20342059f5a33ea0ecc10b03b102ae07a804b0155080e46e82671da105e61658fd5109e05bc541871f0e321c4c38e85d30baa28042bb822b09b6036c50b834f00ea05e41724007800e391c10186a50d3e2f92101ce4717e2195c72385fe801b051c006411188664624088914283c72c344168793095e2e7a0e8c75b0d720e1c37e41c387420f020ddc4b30845058e71680511c7905061cd83e502820efa0b0c39b07ca3052089c1130e5621fc5d88bbd02c224140b782cb1eae0fb45dc85d51faa0f7430f84db118601d40bc81ab0f420b920b0c1610e562ef45ad8163176e2c943528736836f1944118417980a2011c0d441638e5624cc5de411787360f947ea41138e561c0c5d88bbd0226292c08b8bc302c645444d4416394962edc3958bbd10fe0b2c75481630d4a2c9426c88430d1e446c6bb4163a18227a40adc3830d72411208bcbc70e562ef4165811702b60fb4482873702c31cac5de82cb10fe17b42f28b25170613642cf90291b9e05cc809415b978e1cac5de82cb02b61a3c591871b204a17420adc72b177a0b2c754811702c22edc43f86ff09b2056c592871f118640a45c184910cb505863958bbd059621fc3258db91d52056c46182ad05d6012428e415b8e562ef426c8b251faa24142f68f16822f1cac5de86a10d4e2edc2fe8b2482270e6c0898117178e1a845db83e314ed045e3958bbd10fe1b4c36883e3022d044e1f1872b177a044c5e386d10da621fc08bc39b05960f5c1ed8ea902e620542698d3a82271b841cd872b177a21fc4688113022e2c941f1872b177a21fc26c82cb07ae1a3c40290f2822f24142f6873682270e6c0b783e51faa305434488050bad03ae151901681cf1afc19940c9873638b41f0915308c50036157800c818300ac010814e817f242447b40bb8ae6)) (q (ReplayFast.packedGroup 6 0x1fee36884d70d2101ee1f4838d1ece3a7c02382cb11c21fec2b7807b10aa10e475d80da918b0e6c1f188c49327289c3528a5a93172f443528b3093132c643528b9692fb246c35288ec91972afc3528aec918b23141eb83db1402089c8be87c48ff70fb4165852516460f74317857902d61b4c06d842d00f63d9a1a5c34b11961a841f3c69717fd08361f4816f010208341078f9504960f9a215c59f07da020481a8fc120562c6c2158f9509aa134401788610ff60b0c176496b893600ba465c96b119505e61f6817891970d2c35288ca92d73b9c38a871b0596136480690bd1aaa446c42947cf8f9e036a4acc3a308663dec8c4495180be2ad249fc71f102e24f62568a88842f464c3198635089a112410b856120cd09360b783ed01023e5412f825d049a0f9c16383dd150645f417643e781b613547de434b97e61a6c5f4872d07ce1a9c1a549159d660b24484c1730fbd0f9e26c82cb05663b9c5ad88431aaa43cc01783e700f20d44481c51100aa0ba247ec619226123de09c802e91c30e9c68948cb8e5a0d2a0dec43307d206f2464c8611ed523161c882a901d61ca41d1874505960f6c29f80cf10aa11fc34748c3873638f445e810907b505061548140917b134c71648b984c23f6245ac10b02a122ae73788899b3e3a62443c3fd10f11e7630c879c91031ae48c0487f814e07f243dc37f1f4e42b243cc75d1a7d0d2e59d834b169921c6264807c90df24c40f844cb8b3e132a436c3750702036a431c0cb06b6020c174486181963dba42ec0cd01ae098a42dca7507bd21666398c3f0ff1131617584c505cd215e17582e70092131607d808287170e2c26247cf84c2190200dc01b0f9d1f7e00d87de8f6b006c3da44138036104a3dfc01b0f7d1b6600d86d88cef006c33b4471803611c2336c01b0cd917ee00d85fa8cd3006c33444cd803613321b8c01b06e110b600d842c863f006c18f41c38036070a05dc01b0175084600d821090ab006c4364853803622aa17ec01b05f905e600d817890a3006c7b8484b8036323a424c01b1c21002600d8008906f006c50b48318036288a3c9c01b0f2515fe00d857e898b006c262482b8036395a414c01b2025209e00d8a1c83c7006c0f1482580362f82123c01b048d159e00d85669047006c57c482180362ae2148c01b0521207e00d88889037006c4e043a180360e8240bc01b1185134e00d84d2901f006c4f6480d80362902402c01b15ad1fb600d87ec8ff7006c67247f5803632a21c4c01b07111fbe00d89b28f33006c5404783803620121bec01b06f9036e00d80da805f006c017472f80363d3a365c1af05e221222a7c76f015200847be445d8b6e0ec222dc6bf014e0cc222bcd990dd510de78e8d2887ff2a6c399417d8c1e10220abc6470a36166c24985b91ae63d4c4e9872f228d052e58b8903167103a609880cf803621c2063c01b205a2bd418187b480df08640f9826280cf127c2374065815607e40a78153021e3f6a031c0e90f31018600d81471399008e014830318d1006e067801b07fe1fd200dc01b1ba2033c3fd8061004605f40aa4061819e055c3c1837f018e006c0318061015a0802030c06500c6429403080cf02ae1e0c71482010a9e3cd2032c7fb00c6372c4154063819e1e0c032806308b62032030caad0d96033c0ab806104b21fba030c0cf07d2218c3c180cf071a1fec1b08061104e20846ee883680c338bc3c180cf071a20940ab80670e4e38a4032806110c201bc22a84571b7e372c2c4814b10aa212c175406f80ca018c1ee406790c61e0c06787fb1c52019c03180610d961174412843700de02cc22f811d1c361d4470980871a4a215a21bc7fb08ba218c45e8783019e0e343658e2900ce01844108ddd010e3854709843708ae3c7a22ec7fb1682055c36580cf04b21fec011801b1b96370c0aa4157819e055c0bec3f31b85055e00d80230ff6053c067815710520fa403180610165055e6e8817d0ff61e0c067881f1046206c6928157104a117422d864082fb37443c180cf0036008c3fd814f00c6018440d80b3101e116c0be481188da1252407c0cf00c60184059845b1579203622a83dc8f07019403082ed0d970fa406745c58eba43ba0bece9b0d9605f21e0d05f0eea220a135c6bd20dd033e033806500c61e0c067806100ce38bc289885c82fb018c0308e9b1c8205f471c40cf80ce018428980cf0b8a218a067c72b2092033c7ee880c819f376439587350ff62d042f280cf103241d2067ce291bf641d41e087fb1c5e033c063806700ca2094418826b0bd63b1476c86751dbd20363fd8e2f00ce01844138861110e14442558c3110dd1fee1f687f48ff3029c073443780ca018c21b47f580ce019403190030ba9055e03183ad0b62018469288251056055c0d547ef80c601843f781ab16811fbe031806100dd055e1298156886f10941ee425584aa10da3f5c0531591096e12d8468828b05147e546ef874e1bba3e3c02b004637ac3e390168dc71b8c3748f028fd324fc5f6893d18051a1e3a5846889bf0b6c34382cb0a12012423a84df019a05bc04147e3897e12ec3f0c6bb1c151a1e28480490d0e020c0248509058611d41658d9d0b5629745dc468788ea1424024819700c2033446184df07b20b343438ff5082502d605a840703bd1f7e2ea8e090e2e1c7c20947cf9e9e) (ReplayFast.packedGroup 6 0x8fc126832103de15d4083839b07c61604212856707b107be5668953137a235456185e5024e023c2dd859b03de0b0456c4107907e054c001858b0c5e041c4b889dd011e2d42317c8391275162e45188ef011e22ca2bacd4f0de2145211fc34b036210a40628575016b3de40ad8759184a0c842d986390f5a186430f8371133e10b43a482c70dee080c531823f016a162c44983e31491162e674908d190515d62ba8697085203145ce80c50d2e0d2c0d8815b064209344ca89fb12462dbc11981271b0915d634b8429041e03145678955041e031434b834b0362093419088d7158a1794093912a885310a42ba869f167515d60628be908531a940628697162206c4214857514420f8c1cd903f1bd61f1c1dd88e5023a033c1458b3d22ba3fcc58e8b050a56233a2bac6a5018a1a5c0d8834b06422c14249810711ca0fb40b78253129604740d344298d4a031434b8b11069606c44ae8429144203ac59e89cb08562c148d98b630a2e233c58e442b8eb218bc35b91790ef110a635280c50d2e06c41a5810711ca05bc190879d160a36b458e42039f66227a0d8c1b117a2080c39581b108522bf448d44298362083c101869f167610ac101869f036203141a584290e8a0e8c2ba8b27170a240c483858b149a1ca41f1839116b203ac43882a905360474759841322ba18d45d5458b820e2e122bac1b10c6615d4727858a90e303ac03e4635874607540b9842107b63ebc8cf46338852080c34f81b1018a0d2c4818b3a8853080c34f81b1041e0d2c39685751c9e027421485a1920e162e2ee88f48aeb2a64101456782e63aca214c3ed0102426c12344278e4e10ac2ba4203836203145f441b1841e031434b88c50362248c5eb85eb0852109c53083e31162080a213c0c50d2e23140d88429124616841a5872717ae17ac21389a7132910a65eb89230bd62e745538a6107c634bc5ac44278b3e1d14438874d183a206481481370936207c238807d19ea2bbc2b342178936207a0d8c697018a2f5c46285a10d2e083c062897d12462bcc55485eb04761a5c10780c515e62234447834b0dc2200c2cf8b6f089218d431982170852109c2b0858b0c1e298425681b105fa0f8c1618eec92fb231434b80c5017e248c5ce8aa71c862982462c5a1018a0d2c462890387460fb460a8fbd09aa10fc47bc975155523161a583ed0b42020484d820f048f02041f6816f0856112c7ca85f902c21bbc67985d509aa2b0412390708b4303142d04575a05640d423f8a5c8acf07dc198420f8696083c1e8c43315d1083e1a580c5041e0f441c686f706821d6c31c420f869603144be83d108723f84107872902c638b41cd829b0dbe15e42bd90f30825083e1a583d1041e25f406284390ace167c1b9c3730dbd159e1f481d1071a10e43ad86fd0d6e2ac436f89750af215ec2ba8f912036159c6348903118a320c0ff8ce90086143a1e8cae90695083e4be83d1131205bc815820f0f050f461f5897d069623dc4c484390876096c2bc838d220a02047f0892705da143c17783d10486005a4c4cf97069523de06285a111ed25f67f7834a92071f141ea85d691ef2cec34f8be88b431a5c3528b4284b71d6c1be825b01b508162d0820491971b4426e868a918b2ff45e5850e91272ff45e5851490b7013c10047a18e4e1d0c2d087208f0306d47a944ad895a145402284228df71bec287476586060cb221fc43d087e036a344c75901b61d9437b414d829a23da239c5a30e5e17ec259847284ff154413f85548b931c6c2e4868a8d0b091c09d81a28c5f1d645e245fd8d121a142ea817507a6148488e45818eb2400422443218eb2156a062c34b05963aa403d80c507d20e3446181d105ce3d9c0238817056a0f5c1ed8653108610ec21c82bd1dce137406d895b1fea1a1c3e040c586960c842c080c51325160603d88c48ab71adc5478371184903161a582cb018a156c34686910e36137436685808ab70d2c2fe80c5818a0c841a5807b131617ac4be40c5818a0c8446540c58642031431782cb0d2213741a5855b0c42160621686f68ab70d2c03d897d075a156c2c0462f869603142fec07b06420b2c75486d10eb225f45478621085a410c2c085cd8ada12f440c4581820e2622062c2cb018a1a44317834b00f60c841d6898b12fa2a9c11d89890ab6173c42d455b85961a4426e868d0e1e1c6c7f88ea90ba6430c0b9842d10aa1fec239814908e2160417442bd8e36173434740c586961b4c368832100f60b2c754866f131625f4553823b13121c9c2cf82bd0f020314341855b0bfa0f7c0b987a1105117f64c5889312f9031639386d105963aa41d185fd102e1e8488e8ff9043e08947618ec51daa031476347a18c4a442c4dd842d17651e0633782cb1d520d2c36886d30642262c03d897d04760af455389890f42240a15ec74512a22ad40ba821d12fe32e46848ce323d21e0480f82bc9207167c39386830ba1214623884228f430c844c5834b00f625f455389890b3e08ec1658ea90e321c741d383a5102e1c9c48087fb084611c43d082e88ff701545d9432186960b2c26c8b5b0ff64034369832110a23ba406d48518c4218942ad43219dce1c6c16587fb09b2406c1908829085a01e4481407b859605bc1f6890b10a2213c03d90ab0c5e01d436982eb0bf201440d148c5859623124cfc7991849))))) (q (q (q (ReplayFast.packedGroup 6 0x170420d85fa8a3f136441444cf839600ba0e9c1d3099e160c38f8b34899f074c2be42c1948a0b0433c40bf817e1a5c11144a7972e179448d446b973a1794491442b973a17745eb41d583aa2dca083c04d020d088e72785a082b31eac1118159077910a621582a9053610a2215c3bb0786051c1d0442980c20e841de442787fa351a0b3c4b102cd08161028c4a878b1afc837438782a6000a1b9c75920850c7e2468b6686171b4426e869085d7128c40f42698942217a12dc2ef07960ba2123c4b70946205c6768d410f25075e35d825a816b00ac2d58d40802f02d400b8c2d03ad059e35d8c19203204dc1344017816a005c1858167048e1a6c5da8a60855b0fa41bf85c482cf02d400b830b048e1a6c0b382ad0bca2e72156c167048e1a6c05a801706162a9c5ce4167816a005c18582470d36059c491429d919e448447e4247816a059c00b830b17fe2a6449685e5174d08364868b8b0bd623ea0b3c16f07da02d43928167055a0a740eb824d0102112c0d582110fbe174c45f84d1043e205c31385210cc614520ebc0b5002e0c2c18f416782de0fb400b80b50e4a1cb40b3824d010208340d882eb03561d7c1638f6b048e1af46c1416782de0fb405a801706161c941c387490d76405c0eb81b70a3a2fdc0b38075085221320ebc1d702de0dcc05a41d7816a0e1c35d801706161b541f6851d17ee075c1e2869b0d4e38345948b050b123c521e2c4271699075e05a87250e92227c28e86bb02de169c2908fcd1afe0e8c30181d70c460f14214c81708ea1f7a18fc31f0d361a9c5a144278d3e2f545cc8b6d0f522eea1e2c3ed00ea0bac1638684870f05bc05a85c306e7005c18581b6863f2d3434f8bfe86171c9432582cb12663b9c6dc8ea90ad6137444f830b06960c7c36d434b855a0a74017431f86a21ab43fd886286170b2c6dc84dd12660fb475e884e835300ec628823882e316ac0b985d482cf05bc7ca81a904a619aa03dc51d0e3611ba00bc0b50d6a005c03d904503c60c7c3ac8fd302ce1d6435a85ab02e6174c30f867882cf0e3c35a81e31352133c16582dd02e2036a03dc07b016a005c3ac86b50de6059c160c57b0c71059e3ac86b50de619e435a8199105a1cbc0b380d30da21c943258837047e2542134c0d30e4a148c38d871510a108fe2cf86cc80f702d400b87590d9e02d435a80170eb23f4c685872d004e01ec2158c2106e505c60b883da82cf1d64235407b9ebe0f1425089a90d6a1d6437e90d31ebe015432588cb0e4a09a441089b10ef1005e00b80b5185a005c05a86b503c6059c03d41b181020fb4177416787061bdc1c385790af6406a08dc0611bd501ee03d80b5002e219418586b503c600ac00e882d03620c7c0b985ab00fa046c2a682fd0baa219c26a80d504561b7c1ef82d70ded046e18f86b503c605cc1ec802b003a19a42d5882d1a3a0bf203dc0b5176a01ec3968167002e02d435a81e302e616ac2ea84d50ba62194185831f02a6046c112842d047e10941ef82c703d908fe56a88dd0891059e00b80b50d6a078c0b9807b10ca0c2c18f81670a3e122439a87010e5616e45ce41679a56109446e82c080f7059c00b80b510ca0c2c18f83ed12161d8c168807b0ded059e05a801710ca0fb404086b503c6059c177823f0ec50c2e00b8f5101690b0639a84490b79076e05e8dba82d70fac21d816b07b906c618f86b5094e0bfc0f1851505c20b5452741078152434c5df4017816a1cb401380170362076c43282c1020e0d2c4768b4316621cac57e42c1816a1ad4416872d08a6034c185872f1a8200ba0edc0b50d6a20b400b872d004e219416080d306161cbc2fd8817005e059c08d81db084d0d2e34f899517ae44945b742c1816a005c0d886b5184205bc5dc88df036e297423a8de284d31ad46f187ff0b85048e09181c880f721844ba807b0dbd06c600b872d016a009c35a882d148e06c40b9802f0f2612846f141b1948e1ad44168725036e1f7c6f184750361096e28f84a1100908fe35a88a1071e1ec2107c64f0bf506de326867a83633174518838f07061dba083caf30d3e2afa03dc0d704d1005e39680b5002e3d7c4d480550c961ad439288cb036201ec08380d30b3e2844410852f106e1d1c8178a010dfa020c1658e168363192c46580171ebe26a402a84b10942205c03d845303621d1481783691402337a0d8c0550c961c9414e8412802f1d6c7af89a900aa192c35a87251196005c08380d30b3e20dc817843b06fa1bf2083c7250976308475481b709b617f42e840178c96232c7af89a900aa12c4250810708a6005c1b4902f05c23fd466f40179ebe26a402a84a1102e1c94325875b0d6a2f3444f8017057a0f6c1ef844f0df9041e40b83eb02de3054334843b04b503167d98754816b041c160820f016a08fc0d8872706961d64062859f183a2064366842902b618e4612849b0c3e07cc49f8951085a282c39086f70c861b0c4fa8bef1a0a2a8a214c3210b3e1b3440c856d13a21c9c1a984bd08ea174430f857508521b5a2bac3210fb63b8c26282c70dbe1a22214c05f205d0b061a581b1016a08fc4e88697018a167c0ad89fb0e0e298211fc1070696031410781b1016a07be3ac859f0d9a18e430f842d184a1bdc15c86de820f03140d880b5049a1b7205ac34b0362031421480b5041e06c41a5842902b6) (q (ReplayFast.packedGroup 6 0x1d1c05ec29b015e1ca405e40dd9c5a0edc15582a307e61ca406e86cf0ace0f6c1ec82d105aa0b2c1a390850472080a1a3c6cf0e5211a43a3820281bb0374716431f85a2230206ec29b01b902f645e884b017909de2f2891084eb1d1c6c8419b8336281a0ddc6111255066e4d088051b0a2dea0b1c493174903761f980af027214bc1cf40c988be07f205ec4d10a2102be05787190e8e02f41f98f9f077a0b7c7c69006815f0fcc05e84430e5203247168e3d02c60e6c16f82d51f1a11841fb811707b610942198d9f010605cc5da80eb0536033406e80cf1096167424387d508fe3644003819b015e1aac77c8ef31e6e3bf436b8274815f06ec10d84e30fca20e45a490e91df63bdc7828e99015e17da0ddcef11e4a0d1c796419b9e823bd479c83471e65032628680bd1f1a217c0cd83c2817b02f45d780bd207e03247dd8368819306ec3ad80c90736058c71e8e2d07e61ca4286838d0eae0f5428041bb9c9a058c1cd80bd07e622c439487fd1c5a40fc214848708fe3eec36a8453000e021c40a4159863e2e4a05ec3f304ee1c641dd82a307e609dc38c83bb05560fcc0ac875d04ee1c641dd83bd10c620b405e827707e605642e381bb0e863e8438a8379216a07a434580068a7f20643cd85cc84ef38b41f9839b02b214fc2d283db04ee38f443c81630596185405a86ce8c2b1ca440c81391b9e1e6c6ce45a58eba118c234826110f20f543e2453f82b21d7429f8455019114fe0ac875d0c810be64f986a3140505661f981b302b109b617a894c83771c641de83bb00a21d1c15185a5071a08e483e40bd80760be411c82d101790566427839b02c638f471683f30e522ed414d81bb04061b3c0b0816f086610ec0ac8413042245942be8866837709b41f981ba84db3eec1f9826d07361ca423f81631c5a2ed4075829b109e367452e85ab0a7e174a242c6d50c2909b60b18e2d0e520a6c136816f0fbd09b65da826d07e6213c00381631c7a1d04242475790d20f5a3a0ce3d02720e6c5da826d01d61d04716913b05360a2c1f987290eae212c430484f890e38b230ac8391e3509b61c6826c890b0e6c394891484db0fcc394826d1c5a38f40b1839b02de1402136c75b07e6118c234821d1f221ca47168e3d02c60e6c21988cd0a0209b40b9859f19da11c42408485218d14061ed82770fbe084423f849714610da64e8845306d113f630a818502fe3a8227ac4f5109e141c27d85011cb913d6427888f09fa13d4735488f9cc2140c7944871805612fa42fc95b10bd213e427887109ee13e473648719cd213fc79e458996962c242c48b2e8b7b377c72543a18b7a11dc1d0486b8c962f343a4852290c7434c89c481590723d0a1d0c3a1102919ce43186730cea3c3a431ceeb0ce23bba430cf131e1215047494757960e2c1439f8b0287ef0fdc3ab846890bf3e341e148519dbe39b40bf8ec0909f3cac79385051cbd213602984be87eb0c9c210419b87ea1d6c0cd8fca907f00ac0108150907338345a6482d8472118a355cf371e5e1aac77c48258eba22e22d2d0851fb202a20ddc5a508de170424f81390376033a162c2c51e863c043738f3c902b05341de4805925e2f8c11a89a08fff0bd44f047c78b0a2dda0cdc19b1a011c162dc87050cb51e760b7879c8d131d0c1e343998f26205c676404d96862ffc4fd868916dd006e58784b10d762f742ac804d00360e6405480cd0a6e3eaa293c527151d1ec6395842a8a9f1fe46a98e01002209e402a8477109220941918b1e86871adc6128609151e09742a78526803329bc81089d306860062239c39908e621aa3d7c4b1188d1d9601683830cda1ae43b247ab9efa07223d4c149026e1e4a3d2ce011046004234fc69f1da5031606281508f1b1d6447b8c250f5a098a15cc2b90fdd1e2e3948c288d3f1a7c875906915c106ee38f81ba81d30e7407441b78c9606da3bcc7590df11a9627086a48eab194c63047358c42413a371c34f0f5d09a63268268845b1d24199822d06611b5e1888e94812300cc04846cf87363aca353c33d0f191a9628289208c87190c4d2469f92a6228c11d89828d13161c7a446858eb2249233dcf091e1a138c7894643938e1e942f389da8c6b1aec2e146338d7e027c51c462786660cc41ba830e8c470dd417344d380a61302113c4d307360b2c1f183d707b6089c21c838d0a1a3d9c07c830b1029089e269839b07c60b2c1eb83db044e017c3118c7f088116862f085ed11fd134e1cd82cb07c63f542d0862709a518be3a185a710a5189e1f182cb1d52230a269c39b07c60b2c1eb83db044e017c2698623890e0e42269c39b07c60b2c1eb83db044e017c8be8a010c46121e1cd83e305960f6c3948173090e134a311c3e307862e2417245fd807607767d081dd0bb116f6154805307850e7e0a684d3078506ee1cf814d03760e822d0c5a11dce194c159811b07360f8c16583db02de159a2d2c3f30e3e16942d180ce8b6b005c39b45a187360b2c1f183d716b640941f0458b802e1cca162c6e30f150a26162828887f3307440c9029026e126c407866d005e0c0c21081f706550f9e1f38bf281d30fe40748b5885130c0c14445818b4e18648e4457586fe221a0b4c4d90b6a210c24c84a9005e05a43df454d895633ba0d5c1ad021206aa297c49b1031106e397841b029e00bc24d801a8837) (ReplayFast.packedGroup 6 0x25e42f288a8817b1e6c05740b18aaa1fbc32040af9f02226204ec2451905006e3d7801a80c3089c51580b1013a02bc0758bb500c2061c5fa4061815e405c154829b0e520e743a2841307c63f2c1088bb501d602c404e80610406076432a91651096362c111847f0026082c3a886b70766043c46f883f04ce24bc40184fd000e3b82057c0b100c21ca4062811707c60e6c81f8deb176a405c0a3829b015e1adc05e811b04ea041c1b4827e817b02c435b901707360f8c030878b0eb207743798fe307ad02be030809d202e0a2c0758bb5021e051405780bd02810516062901705362ed405880070692046a0a0caa113e6416c5f6411793a2031603080eb07c60e6c0d1814d176a405c1de80c5022e05840a082c71ff61102062c39b07c60ef415480b10d6e018439480c50ace05143a383d922220d5a0a6d0170536053405841dd85a20dca0d1c09d202e0a2c1558bf501ba07720cdcd910aad05461b091368273115c17440b1880202c2083c2d502a2020a067c97f0bf207f2058c3e30162405c1458bb513a20274067842909a2310c0d140cf8296068a058c3e30e5202c43a2839d07222d64633829b05560aa409c87b508261d9c32a847f019e041a09cc3e301620e4414d8b59073a319c0ec40b187c602c409c839b00c23f543b18161058e17e209cc3e31bd6033c03082c9107e0a8a058c3e301d62ed46f580b10a0204e41f180eb1bd602c45da80cf07361ca40a283590d9e159c16a82d1040608e41ec41458736159c1ed4139813a2ed4067814b1e3a068a067c3e3073605147e5813903360f0c067419b9f9604e41cd849b019d01ee255807a828b167c1f1839b028a0fec39e8747205233b47f68818828b0f8c0a2806101d60e6c04e87291f9604745da81ed03de066a0f6c6d50766001c719853e82970f9c0a541a383462fd20eec0bd015d058e0b18b768347197c669864517f104f65ca85df179d043e57d8aeb027a2bc204ec0eb013903a6017821119f102765da822707c602745ac839107361d9c085829b0e521d1407481a303b2212c4dd810e8347287c21e839b07220a6c184823d00fa1d6431f861f085a07b2087c09d07c61d145ac839107361d9c08582a9053600bc394847f0422041e46f88b4813b03a41f181a3013a3f2c09c88b1021e127c6bc8107202d054650083d6821f0e6c067409d8346005c1cd80e907c61cb4394810f02a2027481f8deb026a0eec2298275019d02761f180e9002e068c08781510e5a077404e84370709077684e81dd022e2b0428682c3093200ba087c6b7021e40fc6f5878b0852051c2408349010607a2087c6b70686043a0a8c0e903461adc00b839b07c61ca40a88deb026a0eec06782751c4a09fa13ac6b7093213442a882751109054607481a30d6e0f8c1d0810f83ba0e6c0308fcb107e0b2422f810f0ab2012c0a8427f9b2209fa0eec6b711ee42743b7839b0e5202a42ac8fcb059208440a8851102120772280c141202d0e86394839b0346045c161851100c2005c1f18fcb023a0e82240c38f0a01068e1f181a3116203a4030814503de120400b850b04ce1a7a285c017202e0a2c6948c6d123a17ac5e9405f80be00ea240c1451162005c030826711ba3b7a0d1d0170516068c81f85b5094e005c2c442238a42459446741a3a02e0a2c00b80e907c6018489d81410f1a1cdc2c4822282830a6c030872902c2045c0b782c705a20b542fc82390346080c1cd80610e5205040b0816f1a3a104c108802f090217621d0c7310e021cac28542a39f960e6c08786ce81d3089c07483e3202e3f2c14d8139002e0e6c394881907420a8c42540e9844e16d4074852e8b1334a432e864517f514be00b82fc8a23172c32a852081d30e6c1f18729207e0504288874507222d64074829b03b21ed423f88de8a23050436a839b07c601843948161022e05bc2868a0111220b0c3ef802f06ca11fa286c39b1d6d0bf67b9846a821f007408781731a820bf41ec86691a39142e2dd897316fe2b3c5468fcf170d13f611d8233130d0e7e1cf84fd0476261a280c9750ef105362cf8067029a30720ecc9a30612076227ec8db073e255a184c0d50612443a09ecaf7027a270a246c86d05d10c7e18f88a6890f13f42de8e3e88bf20fc4264457809224e4041434989a2117a0acc34902b10e4e5d087ff1521069634a845682330d441c9409d813a04640d2445f8932142a1fbcba7216e2e8a1f9c98f06590f9e1f38b95091a12445b443e7891e12445aa43b79e8a162206ec0dd0f110e7e11a823315c90d1e34a892a863f243c11b88da817b34a439f8bf8815f300c6948bf080c3018405783f31f9604c480b839b01d602047ca8161210a116418f882d017903761f3869b0d422fa2030ce3d00c22ebc06e42a3873e00ea030ce3d1c5a02bc15183f314e210ec558838d068e09943ca8749053604d41db872900c2212c1e1c4d10a150d1e03f8f6711ed0a8e06e8135015e3eec71683b705520a6c39482a308720d1c1e18017117a0fdc22f43c3815e38b414d82a901ba04d41518439068e0aac1db8729073e0f0c32a845f89a21e6c28543c39c5a0a8c057829b0552037409a8439068e0e7c1db83c287ef0ecc6af43c38e52104a1cfc6d506ca0b7c0f4434789b23b9c16586910ca23e0c36d42a381ba04d471683b707e60f5c16882d508c6))) (q (ReplayFast.packedGroup 6 0x31c1588a5684d3004413482e507c2198429b914107c2029c39281cd0b5e0c8c0ff821f021a38041b587210cc61fe20a8c237089a054487b43f5884a06bc608439d8a2e1c2a08cc00d073a072c5b883f5023112ee1818186877b0ef4013410f824a043a254c3e918d5126685186ae85470a8c52c437380c22984395858a866b1fcc19a410386e626aa031c10300c5123e7a587328903192c31a804c88f718ac51242b185620a7c017445f86723b3a22bc20103fa042c5e54441802e053221bc2cb0d1e11d421689510ff620da0a6c59f029a11ba0c1c1810306394a214c27900c20ad2213c7130841108e38a903a834b1b140d243fb8d763e621fcc1450c32415a1f3c0f1200a1f5c18885390de10f8e00e887085ff0e9c7da401585fe00521f0c37f054e1fe21eec029003a0ad21e1c6131db63b843738eca877b12ac0d68522861f11bc25185fa85cb100c01782b103ad0aee38d89490e5d01d615382ff0d7a0dfc15d887b064a0b9411880748577326c05283bf0e4a0b0c16382bb061e1e4c1d1852112b10eee81a84d10bf50cae336832a87430bc456842bb877e04441874247848e380209fc13f1831083e85f80da81a70e9c15d407580ea0e82020c6b510ee0104069820e876f301c4fe859918010e86134802e8697192c49982cb0d1e15e41a5835707150d2e165864b0e4a24cc2b585650d1e15e474b834b08ea148c75e80b88737148c2e1805508250e4625084b5102d0e164cc812d17410dce4f0812d12690da61478a4286b3167c27886d886af10ec0ba83dc8693114c0a584b905d63c9a192c3a7149d085e49e821686130e9c0848f548547299c34a8a5e82d7020403082cb05463d9c102816b0716135c4218ee30a1d0bf65bd849317510bae1db8bdf0f8e2d2a166c765005d014602882b4842305bc07187bf059a400a09dc16f089604bc09d802f042213442ea4231874a08c2164c7dd10210b062bd86f6857716ac33e42ab8b5200ba154c16f09b2038c86f85a719e63fe42e4402586060092151c2cb11c20acc336820485370b1c311428990061b7213fc0a509521eca06ac0d501ae1b7a10bc217105509de19688f905c901767ed876d00b909d625f884d16e9091e0538c73048e07f2135c1cb0841021672c80851d2505160a28a36848f042c5fe423d97fa156211ac28f0635053624483fe826b01840a68235026a013452d414d802e04d4026814d026a01344c8414d972e053452d4235983a0474113c01720c5006628b8018826b018409a8227002e132c51a422780c204d451a8017044e418c0968b56844f25b46b9893712ce20d4831413580c2005c09a823507fe12242478a270e661c043958a6113760f84525860f1eba299209ac017026a005c83183ff023a089a11ac0170995089e067844b0cfd04d609a83fe84470e34213420b87fa0dfc6a34205859616320f7c549128507b633f9062834f194c0d340678b46019a0ecc7431f42314401d8577213e3fda0e2c59f07f1070e03087c0834f0ea41444065809601920b0c20102162caa09ac493147d046601581350385043e11a81f0819f124c2478b18809b005462c8015009a01ee32587251c161ab43a4889f036d013600a89a90c96043c02686ad059624cc34788d10a120464174404d802a26a408782cb0d5a24cc75488d1097604643fd4015802a01ec02681a6802b01340f6810f0e5a009c3af82050daa07140f786bd04d61a2457187150e3200ec00a816106ca44bc067832503b107be396810f03da013410281c5004e1b5440c859f094607bc53d803b06ca280444841c5838a01f2102c04d002e207439b420381422f020e2c3a3002a12dc251881f0c9e0c0c0e2404d83da01340878819047e30742b6829d12d204dc251805f073101362da801705fa01342df81ec834704ec42d404d821e080c00b85b5009a068c075404d809a1cca0d1c1a32071080e35a8759058107b60f68c2d03da018436e80c083db018400b87330e562654530814d173907766408b9c809b1cac0268af2835b1c6c3d4842282db0fac1288762821f05b47a8816d00f6043c0d3c5b50f62162a087c16d00f605b47a8816d0b6a219408783eb04be1d8a0b6c5b502da2ebc40e8819183a12dc09b81b70f261d242e1416d834e01840b681ad03da077406041ef8b3e091a0f6c38d034d06de25b84a3073106b60b681a7071a07742cf902b206a2974251846e82db16d407585b50e5a20bc03083eb034605b4335851c834f07b40d381ad0d7a0cb419980a1002a128c40f859f183a33dc0fc9040835b06b440c8c1d096e128c09b88170f260e643d087490e8e2b8c15d803b010610ec2f9847a835b0fac09f825112be1bc40d641a783da069c03081b703da3a7c06041b783da15bc4438997206a06dc890820483db16d4396882f0b6a221c07541dd859624cc1bc8db909ba1b6a0ecc2c313d5069e35e8333128e0cb40ec88f9034d076635e833308660fa423084ed015636020dbc59f02de219a060cc1d0ada167c0608d41029d069e1f482e4834705bc0db416d84be05bc0d3416192920baa00ac0150f5236020a6c12d20c503ee07d8332828f05b44204085810a202a0a2c5dd04ed050639085d502370f3401d411784160e2437b410f822e1794087411788d61514496410f88d615145d340eb8b422c642f288ec818b) (q (ReplayFast.packedGroup 6 0x1a0c37b407b803a00ac05a802901d2409403d801d005602d449984bc80f700ac00e802901d208ac0b98e490aee12c477183090d7e0cbc17080ff0fe90176042810b0b5605cc1d3801d00c2054c06082cb06120f7c1f4807b1f36060c171805d0106039c0a98727141628020c1c3a700c2054c39380c102e639242d5802b06120fa400e802901d215dc16583df0456042c174886d141608ac8be40b790a2060c05b41318b560e9c19281b3092d0216014802b0bf602147d483e302621aec70580b482630e9c00e802907220fb448582d5036502161d3890b035605cc7248509010a1c94331889f043206ca042c173005200743df81ab1c923f1c28485ab117e174c209802b0bf604c40bb811d1dc641fc16986ef06c60b1c1888539036608ac3f780db010a118c85782fe88c70ed415141ab87da06aa209c3ed051606ae1d3817307b20c94015801d0cd200a472480e90aee137c11581ab01b603f417743918e4a0e44331841288bf005c8318737118e17ac5294025804a01f2228c4d910850aae26a8e490556175210ec2d90eb6114437b82db08c608741ad80f907aa1e0c06d84578af2175a228c75b231611a210dcc9719321d420a1c21f043504fe2288f91156902de725818b1d7102a605b85d680cf231c44588d2803711cc09f8067003612c435d8143137602a221bc06114d108461068061054604ac3c28210841b083448f89130d423002125c12b129507d64458a9e82d70fac0b540e5980235645fa403f800e20e436a8f371e823cb42af880108da1f94864860b0fee039431481f50b62125401f8039115503963b9858f1cde039444441f588a63d0a0a3c24b028d01764a3804b02a601746cf4129825207d442e42f7802e123a10cc74307960bda0ebc769009904a610c81d6824704a4091403f89c600fa1a8c01d06a108161f68204802b120400a423187da08c21a2c3eb0689109e0148764820f011c08343c18eba1f3a09ece4f02790d0e7bc8342877b1adc2934151851605421c4c4cf13450dc601b83c108bd0ae62cf875d183a18f42b690951f3a174a157c3e914d90a1e35a83bc84f712746ad42178b3e085a132c37f231210cc1f480b908c61184856875d03ea03d410c834504c9091600b82a3042209146004279916e26ac09589e0848b04ac1064211802e2e6a0ebc1f50571075600b8c0083a708fc1074125824a21ba094c0130f5503de4d589e10206252a052c0a50c761d64261861f0c4210b2052c6b50eb20dc45474013814a0184009801f0746268c07b8603039103de07b8d868027018407b812903ae004a07bc6b7042203dc027855481ef04a410880a50eb201f40ea874b0d6e15543b780f70dee25d40e983a90c5d074e05282110d6e04a43ac807d0ede155407b81d50dee25d442a80cd03a61d6c3a587b5086d084603080a50a56075c0e4801f09ca1ac20eac02903a9075e094874b014a07242d3852b09ca203c5054129814a1adc09481d70e86073c3a887130ecd075e13d8211025202943a186b719fe091401684e504f2075a142c43f081509e613c8a0e84230294108427b814a1d0c35b8cff03920842122c74308cd084635b87708253084405286b702521dc40e784271985084609487430d6e33fc0e4860303af109c3a841298d6e04a40eb87430c061d4439481c883af029409486b70a56075c50782871f1e14a437e86791a960a1c142801f0e8618943f680f719da1f8c6bc41d78e8646442c941298d6e1d0c3a886b70aaa1c4443a80a50d6e46743b740a58252029425a81d303ae027c41e80da83af02944a24129814a12d40e9809f0602251406d40a588ae1adc3a186030a5204a40eb80a50ea1075e3898383166a107421087f5013e1282052c383025214ac35b866d06663edc0528303005d04a60eb84570c0214ac29486030d6e00a400e83ab10622cd421087f50712027c1998d79208604a40b980ff05c20b5485541298eb61d641338129075600743a1874b0eb6099c81b8821033a198c0578211055d075e22b86010a5614a43018c4110fe087c1c487f904f60914407802f026e04240eb80e3022d115e22b913d0a5a16b425a80a5059912d635b855489431adc19783331af20c0c424445780c207221c3c665070d10d66cf845688230c0421a840a8637005c6b940a98ab202a4876855083ef012c08581f7029d0b9605382e508b500b6016802105690a8e43e82a281c3087468a403d86ce0bd400b86eb06361ccc37686c70d921bfc3818f6d0d660c74208803d01c10d46014890882bb3c5c7898ebf1da618c410385ef02b90d1e06583510bc50b262f88536843715ec06d4191821201140c884a0807f086c01f85410591083610690d11231083634b8346837708340dd44a180c205521f0ccb1195e1d421a5c3e90695070639281c086d7005c82640bb81760042172c6cb03fd0926153804c80af01e402b41d78046380400883e308ee14a433684bf04ea116c3fc86330fd608643f640a3814612d42ab412f902e0f5a011c02310fe31cc08582a703ad008e0118249014e1af4153840305ca189c097909884d30a9c3134249894219346d34023804600b401580c780421e92011c06100462e0462c80b48047029c35e855504d22d9406385291c0212c41588f83047a116c01181fe818f095c12486bd0e4a26c481886370646) (ReplayFast.packedGroup 6 0x5dc03c81d1071a1d6c55886fd10ca1bdc4938749017200b415a80d5068200a413e835d00fe01e488281d10eb600242bc8821041e206c0ef80e117960272043c177010e256c5584087871a021610e82e680bf25bc563823716c100fe23a89f6805f3e3404180f303f900ae017880f208d002e2cf800b007e00ac40c80550b82018414c8217018100ae01f800b01ea039c04f859f0e4e00ac02f8087015e02f423f83e9010a1d6c26440878e8e0fa4254895b0365019e00b80871801017e033802b001603d4073809f0b3e1c9c40c80bd0e921d1c02f82dd0dfa001a033c00b01ea167c87a8727013e00fc0338f81005602f4415408797ea1a645a74085816e0212033c745020e06ca02fcdc705c207a2015c00b054a027c0158c1d02022062015c00b007e167c87a805f00ce00ac04381b305a6002c01f805f1d52019a043c2d51051019e2cf87151032019c55a91ab1b9d019e3a18715019a337c0d9868f07960f3c2fe405f8b3e136c26e846f00c2167c00590f501ea12f455a87431f42017c7fb859f001643d42e0829901d1017e2cf800b21ea1d1c3a4803f0d9a307405880c1069e0d546a9403f81ea027c81a902b0aee017c36e84db007e1d243a38743156a3fdc8a0822b0b9a02c433b8640807f40d42cf8727092e242a005c03f1032002c02fcc1d04620eea005c00b007e03d43ed86d8801700fc0b7809f0b3e200c35f88190b820a24259800b033e3d5201fc03f01a2206424d859f127a307409b802f0586167c01f881900be174486184d50a12123202fc03f1032027c2cf805f07be175411584d50a1221b412d405f807e200c06888191f92167c49e849b183a04dc0178067023a021c39381750b9e017c57780ff021604bc07282e30a2503962cf803f010e03440ba80e701ea200c60e89d11032126c033893d026e00bc3938fc900be2bbc08e80ff021612241958fa51f6e026c36a835f03a60374072410b879a0a6c68e40ff8b9e05d440c89d101ea039c04f8427080e071436a83cd10da187c07f80170ce6300207fc48901cb117c07240fb88a200ba068cc1d0b3e11bc81480fe810f3074043803f013e019c07a8ced1c5a0c1c10b828306fe42ea043c0671c5a00fc401809f0b3e1c9c3a487470e2a1d0c2e0846f205225a4060803b01a210ec21c80db041e135443385d102820f541a081db06c9019e01f80670e2a3b9a033c03f0b3e038c0b9809f0e4e40a4429403f8b3e170407a80e7013e167c39380670e921ae467680fb02160a0408880070caa45943cd803f0cf60b6c043403f800e00fc41c86d51e763cb429d8f4082230b2c085c0670d7e03d42cf809f0e921c9c0858c870b99042e07a809f00ce1d2467686bf00c20c1c0a48353098903ee2cf809f01ea019c3a486bf0e4e11fc4fb846e80cf03d404f859f0e4e03ec033801f0042012c1998627045a284432a810b092e13741ef8381087d042e07d8dce80cf03ec0338819001703d404f859f0baa174c23a860f0aee297425e81010e8e1d0c0ec8ab500160cb41aa8ff7045602c2080c59f0e4e33b442984cd003903ee07a809f0b3e1c9c0b9881900a6019c07d879b097a00bc577845b01ff018406040fb8e8603ec23b8e1e81f7046c0d940f58a9a1af40cc809f084633b4326859f179a02d41cc40e7813e167c39380e702de3ee41f883db0e8e0a0436c40e78e760fbc04f872710321e6c6768c1d0b3e40a403080c1026e3eec39e802f0e9a09f45778283025e0cb41988dd7069e07dc0ba8808818300740a7409f813e206205bc0070cf5027e2b683a5074e027c017849b093e11d481a8d9f0e3206dc2cf85d506a60f4c176832910ad027e2cf856d074a0e9c01784750baa0f241e9809f093602dc2008ea9000e1e3c0428f0d09d23c4a05bc3a507461af4134409f874a0e8c1bb86b9070615a41974085800e1212033cd9f01f6020a02ec5091c91007602e81731c92019c2d586cd0a12007401482ab010a0e9c1e082c71f2502160b9806700ba02140308153185a1c9c2d586cd003a00a415580e30056254417f406780ba05cc7248509003a00a415585ab01c6174c04283a70056027c03081530e4e12ac695822b00ce03041d385ab005602dc0574067813e017404281731c921424030815309560a2c07383e90222373403340e7810a0e9c0b985ab00ba038c04f806102a61c9c00e80290556174c0158d2b045603064a880ae813f018404f805d02e63924284801d00520aac2d580e30ba613840428153094a12ac09a80c1080201ea060c13507d23eec1178173074e04041ec8dcd02ba08ac12d837d0419027e02e81731c9214242d580e3010a00ac03081530e4e12ac04f82ff016f06cc09f82b6813f1c9c13382b702e616ac07182fe80f70e7c18f405d80ba05cc00e8e49016a065c03d82df05ba04c203dc0b500f60fa4184407b8056007401480e900ba02d40b98e49032e027c115808500c2054c2d583a700f63e3413180f504ce08e431b8bcd03860f147cd409f82e60e9c695407b810a01740b98e49016a00740cb8061005616ac01480e90aee0a2c08583a7045601ec6cf895108022f340e186831f36139c04f83270dee0a1403380b7002e1fa423d8c09058a0f0c2838181165901ee015801d005203a411581731c9215dc05a805d010a0e9c0a9807b003a065c2d5802b12a2)))) (q (q (ReplayFast.packedGroup 6 0x1c7481d404f8e4a100c35e83a30e8a0e6c326871b0bfe0e0c1538333009e0b340b985d280a33644091404d891245ba020c01508022b4a01fc2bb053e069a00ac03f002a20642448c1d023a162c38186ff002e01841d8865b14b500fe00a8c37185a075c030828b025e00540058017007e123c4d6403f802e1cdc2f680151032122401f82f714d228d4423858703dd00f62f38b8e802b00f42c5872b0e061bfc00b873700822e741b985e1168601e400a8be88083010400b8737009a05e4075404d8566162c00b873700ae0134028803d0dfe02a40628077019e09fc05b40cf89b205c442a8ee680ef13640b790df11be392438887170ea218dc07d8077019e09fc09a40cf8346080a062c05100ae013426c8017007a00fc39b858b0dfe1afc05b816f21be382430f8aba816f17942538d3711e102a626c803d217a0d44336405798b200f2026c4d9007a015c39286bd0c9601341a8827b0561015e054801700822e5c0bc84d9007a1cdc2c587030dfe0eb41d8848f03da196c08e8099051612241a882cb00ae147a028c0170e6e1cb44178eb5028900f600b87370b161cac396803d00a102a60308a3e807b00fc00b86290082162c39587030e6e00f40548bff15e622342358b9d13f62fec6648cdb1eda3d240bb8c810d9208242b180ef020d02a600b848f0516162c38183b100821bfc39b80a902f212042538d690cb616dc4f140a9808200fc00b8737174e17940bc892c807b00fc21b8017008202a40308a15108a29946648cdb1eda3d2401e86c90412158c0778431020a039a054c061135901e622e865a80a320bc21590891ea20144514811e808301e41f58041002e1cdc2c5872b0e5a20bc154842a80f3010400b81450e6d01061f480170b161cac39b807908d603ac2c080cd09b201044ea8baf021603140da806102a619fc05b80a91d4501e63ae825f0c8101062ba80170b161cac39b846b008206f40854041802e162c395873708d61d74380804104b212a2020c0eb0b02033403c85e5174625e420487810c1e01045ab4079925222a420487810c1e23c4020cf59239100fe02080cf007e044c0b78f7900f211f40884079807e010406781131ef202942c5872b0e06005c5f480610542265403c828903b9044e02080a5002e1cdc2c5872b02362fa45fd8061054211ac44d811282370e8c3a280a5137e0c8426c911b02361304393859f06a2214a08dc5b30f3500fe067803f0236005c39b844101d605bc5be80170e6e010401f811b088203ac30f87350262036c12e8c2482630e8c21e82cf0a49033e02087590262033c5478609077a30943d6861f18fe1fba067c13f007e005c0208737053a033422080cf16162d2458c815714fd033e2f08b571746033c8df403f8082029400b8737167617842f68b971236002c60e8819206a0d0c01f413f808202942c587010c120c840668a8f0c1e04fc5b58f5d17dd04fe0988041002e05344df88e706420294159879e82630104052858b0e561bfc00b873717d22aa4098846b152a2062098c58b0e560104380879d019a3de44ca817d151d046e2c5872b002e1cdc0308b43054217848268b9d0227002c4fd4041802e1cdc089811b03ae0a2c02085e700c20bdc52940418236044c2c5872b002e1cdc0988bd70bd60102098c1130236075c1458f5100c204be17b8a268083248c0208b428237044c00580170e6e162c395811f0bce04bc08d89fb00a22fa2097cb3b00a2273a08fcbd100a227c208dc72709b2210c1a8859f095a25ac4df4113802e1cdc2c5872b0e5a20bc0a28eb50855044605280e3064226fc23c907f0269042e54985e511a5021e04383e6820f021c3ec400f810e003a080c0870d4d03fe0438df681eb021c2a940f3810e1a4a073c08722b50396043900481c302dc6e040d589720bac0a58f0681a30aec18785c080af028402b4015854e0052066c0cd08022f22066c0d1002e03340898732819b03345db80d5164a2ec456d8c2d17050336066836b13d1033600b80d5164a03345db80e111b23dcc5de40e1819a09245db40cd8e5a038456f80cd00162e0a070cd6505160dfc74f9049177903562008bc90b6a035448285ed0bd22f246458bb081ab03547e38bc881ab17845c182310db103365e480cd16ba124c18d8bc2819b005c0668adb176103360668759002e0184525904d12c627a2066c06108022f245e386a10b62292c066904d1aca27a414583ff20c6124c08e885916b903460308a4a819b2e0c4c08a4b025a089c5e440bf817e0c5c18c8d7a817f34c418a8d34817b0a5c3938470816f026464b40b3852e0ee43e440b1841a06ec05f813d0d2a3002026c3fb009902be244811e81570474172408fa0c2266a045ca331282023c4d54089878a054c0538c54810f225404380890dfe162a044c08b01121aca054c22106a202a204fc2a704c9027604d843e810f100444e40858156190203cc13505162d7a028c441002e41340308a5315b628fa004c3d10011011e39384531b8100260bb800900a221940e8838d1d4e011c03c86d10da6011c165802d056a205c014865306ae04bc1ed851f01b63fd415e895b0d0e1c8203cc9330eaa0ad2028c009071a3d9a004c38d00120bb453883d505860bbc0e8807918760144059407980120e34176909b14e20f5436f834108ad00261c68085010e) (q (ReplayFast.packedGroup 6 0xce41b787cb21fa1f4c3338097065e37b404a85950aba00046248c390cde3ffa04bc7230e5229a439287270372277c5018539012e455c2cb40938e4a0c4418a8429184501ce6228073187a23a461c855d00de018c0258c1f067203c402387250e4e1ba46f6836f0a721f3483f90c908ea30d433a8fe480e701bc392872906220f74039804b007a0fb41764073987a018c3938729196e303c62286e9002e2612023c04b007a0ba427087250e4e011c0398c33187a201c23a8c3509d63112039c047187a13dc622404780e6024c6f280471c3103960fc8152812701cc27080931bf213cc70c40938e4a1c9c025803d0ff61e8a039c6a500df012c07d4063807a36846138063007a368461388bb00de1dec306804b019e024c072807303c236540758723007a1c943878dab1a960832075c03d032606746d28cc504823432039c0e5007a3684613804b1aae22ec04987270e52054c01e8da1117636540c9819d1b4a33146868f69040e111c03940e5807a324c04c8da4812701bc3bb90fd007a024c64981891b49024e0bb803d0e4a1c9c394897b02a607840728c6300661f9c0498d9b0a72134a072c1770e4e1ca40a9803d0a8e07e40848d0d02fe3312037c03d0e4a1c9c39481651b3601bc45680df00e240cc69a8c63006a05dc6498d95016625ec0a980a709a501be01e80638a063692025c2cb007a1c9439187290096368470c82a3002e03f40828063051e2fc41b383e915d5018e01e80e511760b2c39287230096386400384e101fa0414456877d0fa20b4c6d087270e9e1ca4085833304b60fb41228dd3194e057c0a981f91a3d012e01e80e505961c4c3a5874f0e5201bc07e80eb0622012c7ad83e904b60fb41e7841d01ea36ac6a68ddb19ba0c641098c7b03ee04a41f0848700c503d601e87250e461c9c3948017048a083407a8cc5192605fc0a981f31a1903d639287230e4e1ca43748bf115f61b0469e8c89088a054c0f98d0280970c4405f80f501fe0fb439287230e4e1ca410682111912421402581551a0604240bf8cba81ff005c39487250e460a8c393828f17e21ba41f683cf048a03fc10640f5807a36ac6a683131b1d03ae07e83e901fa01bc01e80e505961c9439187270e9e1ca4088825b07da0f3c07582a30ae2005c0858245041a0ccc07f86e901ea2bec6448d3d088a0db40fc8d0281ff00f43938c93198a0db40fc817f1a1903d62c8877f0cce00dc28286e91eee030c54e912681d700f445d80591b5635346ed8cdd006e0cec10980f51c623ffc0758e0f09c2157407f411180de00f407288bb05961d3c196810b1b5635346c7811109c223ac0758c5d1c6232f47074111807a0b2c3a7806f065a042c6d58d8f066e03946a680371eee1b9c36a8e3082171c9439180170f0d03f6037803d05dd01be16582d31b8a1c8c00b806e81cb03941698c2a81cb0b2c62280170e461c9401e8c27187a1ba45f888970e520a8c078874f05de306c07e86c1051e0ccc4748c3904b60f3c2ae8c2f18260cec10980e4820b35141698dbc81fb306c32c8c32817f00f405f8c6318ae0c4c62f4065833a019207dc03d05d103be3878d4a81cf19d460040d9994219d464640d78e4a1c8c26c820c80ef00546938185125d01ae19c82bf1105011e27f84f7187900f601e8713008e10bc035803d089e01dc07d8c2a80ef00f42198455089e01ac0b9816f1a221c8c39387291b8203840c581530a8e24bc1fc807680d7011c01e871307b6113c1ef4047859601aa01ec03d02ea01ac389871105960f7c11585d2807b01ac387803d01b20d1a01ec03d00d60b2c185842c807b01ac387803d01fa0b2c06d84dd0d1d00f60358727217a033c02380170d5200f471140478e2601ac165890b217a1d2c32080cf00d61c943918727008e114c1a482e31a463aa403d827509e901be36a83b31b9101ae07387250e4601bc0358379000e04141f487230e4a08443a587270e9e1ca410d81530afe035a037c06b07d23712035c01501ce01ac39186d500dd01ae0778375070201ac38987110216036c0ba896121863fdc602410b8e4a1c8c073800700d61c9c38884d52152174446f82df05b20b8c63780b104e103be07387250e46001c035871301ae0d8c1f686e31829035e2b887290e4a1c8c1518727016208444a7406b81ce1c9439180dd1b8a0fb46e282e3002a039c391806b2152042a035c7231b8a0b8c16b80ef002a039c03580d702173d8c037c3b31c6101ae391892f188a033c03580371aea1c4c3a5874f00de376c1ef8fe702e61edc87e810b07c20264711410b8e4a1c8c393872902a60bec2a381e11bde31ec0498539029501be3a587270e9e1ca41e6917d19ba10140bd817f07c2349c0a9825700de07844798cfc820f145406741058102051c854838a81f71c9c0c880e081cf0e3c07381750619039e3a5874f0de6039c38983df071e1c443c185d281df353416e8dc481d7386462280cf11d61ef427c8dee81cf0b64168834d07060b5c1c78dc10b661c4c3888d391b8a005c1bd90a901b6430c0ba822b07b1033e06783ef083e033e00a8b4e818b0c0c14f83f2816f0e5c1d882f3111604740d7828b0452300470586ad0d7633a2054cc59077e0e84600403d8bc200f203ccaa1051e283203bc16103f9015e3cd819a809f015c0278b3518b20e0c160811680af) (ReplayFast.packedGroup 6 0x33a003cd8907ea07aa001c1ad0c9a193c25b83888003001c001870f1436001c0008003007a1d2c3a786f90102007c00787250e4600a46d78df31c3a38c46e486e9104e0b845f886591aa100a60078727000e00040408003007a1d2c3a786f90e460ecc1fb88270bca36ac8358e18803f000400380030a124654007874b0e461c9c3a787110102175404c8191196632841f088270051001e016800300021c3c003801f05b61a32003c003007a1d2c3a786f9019e003c3928723232a001c70184e91c31003e001803d0e961d3c37a800f00060004392870f0e461c9c0188e23010206446e08cab05b61a34108403180060004392870f0e4600ca007c00300021c9438787230062003c019ce23000e1a3416d8dc08063000c01e874b0e9e1bd438885d5106600c4691821f000203e43918e2300d21c942bb80db00660204023403380061c3c58940318006389c01e8da51c461b942708cd900b60cf40008207006214246f48e150ac604042a0808718e900c671180031c4e1c8c6fe91950ce20752014c6711801007e01a80cf000600f43a5874f0df21c943918727000e31747188dab1c3237bc2a886e702b1000e000803305c2000c04c8e23002a00cc000801f00620b6c01440318132000a00fc003003e00540008509013200f43a5874f0dfa1c943918da500623522001c01f002a00cc000803d0e4a1d2c391874f00060b6c6d28d491c4600a428486fd006338546f486e90cb22fc2014cd6f1c461c3c3918dfd0d1e039a001c0310006007c00087290e4e01fc01982db17960424014897b008a1c4c074878307bd000e3a7803d006e0ccc018801f002a00cc00087250e1e1d2c391872707c2000c45782db208a352c3c340378e460054018892f003e00cc000803d0e4a1c3c393874f05b600dc024804b0072322432c813d208a352c36a40398002010c00f80330e4e1ca44bd815300ca2f2c0c88029007203a2025c001003e00cc3a587270e9e1ca41f080650322349c0c08cdc806f000400f874b0e4e1d3c394803707c22f2c0c8805c8093000400f80330e4e1ca464e80650322345c0c08ccc806f000401982db003e005401e87250e1e1d2c39187270e9e1ca428486fd0d1e02c4600864100ca0362018c031003f00cc1f6801e800700f46448c930632000a00fc01f019e00540198001007a1c943a587230e4e1d3c39482e11b3e10d41998665006e0e1c6448c9306320b6c02583e102720be200fc0150066000401e87230e4e1d3c39480f903420b847c680831b3e007c0248333009609e434080be80971d3c01e83330e4a1d2c39183e11912324c64e80030cb20c644f94047842206341064039806600043898335052900de00087270e52067c0a94033806600b400080811b823714000803d0e4a1c8c39387290e2203845e5810901c6249c058403181020002016cdc5019e00c40678035005a36d201ac0010e4a1c9c127403380021c4c3a586410c7203e43c1814306b60f5a018cdb709de3702016c4fb1b81005e00a814a80030004007c03d124d000604983ed002e000402380cf00c6012c007802d0e4600c4374807680631c9438787231c32352c108402d801e024c00b8001008e033c031804b0e4a1c9c394806f005a347c6538e1912f6054c65b80b30212091c66a86fb02fe035a016c74b0e4e1d3c39486e91a4e0f846ba8cb702121d8466e400f81260004023806300961c9c394800f1ad600c46538153005a07840fc8d45012231c2018c031001e1c9439182111c3100c6025804701de033a016c03d11761c94393872902a602cc0f081f9062201ac638400f808e033c025870f1a96018c00b86e70dd2024c01e80011176011c025874b0e4e1d3c3948d751c62003c3ba80df00e231ec01a80e507c1003e19c8059005a38ac2b0800f01e6376c10a83cd19b900b682f857b0c0e3ff46c74017807a012c17683e900c6012c0238001005a00c419c872307da0dc400b8033002a2bea00bc7250e1a1d2c39387291a06349c00b8985190a25ec059831101121e9c83f8d1680670054391874b125e08ec3208bde806300f445d8d6b1a0e00dc01c80330062358462d817711d240cc6b78d670efe18c42ae8812806f01c43ba877d21021f443b58d5d079a17d465f40318e4a1c9c3948031006a00e40198037191a358462d8d2d02aa054c0fb80b310fe090a016c03d00960ba4049804b0e4a1c9c0168d7500aa0c4404a80b3002e261464640958096024c0ce8c8d013235ba02ac093009600b46ba8d6b007a000445d8047019e018c3928727012a05dc0ce9033191a1454289877f006a015423a86671eee130406187c2812b1c9c3948017130a32340a981e103f2316c035c033195a037a016c03d000222ec0238063067200b41b781150f9900b6031809305161ca45348001008e00b400b83ed130a0ed2016c7250e520c441ee802d14d20a2c386874b0e4e1d3c388806b209a2e4c1f680bd122e04ac1f0406b8e461ca4534872517e2025403580351ccd0256392872318da2fc2049c03d00960bb2000c0470002041a039c015125d000661e806300021ba4622400180c601bc02a80731816024c0258c1f067230f407880470e4a1c9c1b787cb0fa643f433380970532000429c853d0486212461c4001807a1d3c0398047187a018c078806f18160154049804b183e))) (q (q (ReplayFast.packedGroup 6 0x4420a800d055a02540e5874500461afc053845b000219b2011c00b0296004a008c00b0746101c1788023028a004c0b08025016206bc7a986470d66145c00880f2804b166c075401380160034011814500261afc053887f00c207fc12985590aaa2ff428b80af05e2274c05840138046004c0a283a3084202c417886471a3603ca009c17f001a00940fe802b04ae004a015c40b083a0c0438f879902e20332012c00d0142026c012817100560594059402b801a028401281710139009604980cd02be00aa009c171087d00360118145001a03cc02380130162191c02c851b12ca06bc058800b004901660238023028a058402e4047801a03cc0778023028a03d4023805902ba002c0ba813f0739016600680f501de02c4079851b00460514079870b001604fa023c161035e0034058800b0291009660680ea801b029c031800d0ebe018403c80250402002c05386bf068a0222012c00d00c61d7c03c81cb0d7e1d1422c8047004a354c3fc841900b2380203cc0a700c621fc20882550192116405d854e80bb004c205841d05e21c7c05889c502e9008e62c805d009e02c40118143025e1924079406b8842102c1158c7c80bb013c04f874502c201741e3875f02ca05c431b826f03fa026c06d8301015e10843c9871f075205d44118da680bb05840288093019a1c6c24186bd00560ac43f5851880a305840bb400d80ba1d4c009802500a2046400687a480a301743a98013004a1d14008805102460eac06340338bbe253a010c3e90286018403586d51e36025c0198015004229a412f846501c901ae3ae86d5012d016e20780e8804306540308021013100e61f48008804306545d7806100720084039801507d2002402d812f0daa3abc15c815280b7152c0308015076a103c073834b00f100e60ca875d055e10cc01c402187d206143ae85c500b601ac5368461017209843b7857300420b240b140218ede008423b90c480d706140ca80730012016c045806b204a0d92045c1950a9600e202dc82500b500e603080150071016e0ca8117032a061402d80150116187c148408b881e03c202dc5c500c200543ae8a6d08c202e4117805b0116103c07380e91b0a037a045c0c3011607c20c5c00f0289060e04c80ab051e060a0c2c195030a005420780f106fe152a0c2c195022d00560ca818500c200540c4c099020704b406c40158f0a061403081310aea152c3c2818500c204c42ba8101017e06241b080e30206079c00a4103830a01843c281310aea040c17980b0802b040c00a831c831301843c28185110e04c20c2d095023a09640fd822507d2171430f838a82f715cc0bd4183816202ac5a280f08303334c05840e5881e03920bfc15d0199033e2ed80ce82fb1a8c067417b8be214ca0bcc5f10a6903362c980cc82ef160c06641758afa03320b9c52b019905c630d80cc82cb187406641638c3203320b0c1cf0199057e2d680cc82bb169c06640c18e860332054cfbb0151014e02980c082b31ce4075400980c200220abc739050d028e35d80a280d301a436e4155a0f60fd47df4127823a049c6b68072829b1c1c0a2411780c20262068c99b0289023e08a828f022d004e005808f0d72004c8c0405f8b0a033a009c15b03a20a2c0308013011e1094058804f00be03440a5c1af039e03340a4c0eb181a03ca068c421072a03161d78098815f0eac135405f828a017c7f980c480270184009815b0162013c0a2864701a20a2c1c186f71ff2197c0e480ae81a3023c1c181be811f0e0c04740c5971e01047df80be80bf017c2248112811f0bc4058804f011e0512041c1cd0199006e35e801b01a240a40624015802a020a0a3c0150c59051600a8bf4806f005401b4039802a00e201ec015007901e600a8078816f005405b40a9802a02a2045c0150115035600a80d480bf005402f407b802a01ea07bc01501ed040e00a8102828700546004141802a0eda09fc01505f904f600a8348827700548504139802a0baa09ac01502c504c600a8664825f00541d94129802a3ab2092c015112d047e00a8a72823700545724117802a275a08ac0151465044e00a8ac6822300545bb410b802a261a084c0151339041e00a8934820b00545094101802a28f207fc01513c103f600a89ee81f700544e140f9802a2bfa07ac015181103ce00a8b7a81e3005455940ef802a2f8a075c015175103a600a8a8681cf00544dc40e5802a2aba071c0151521038600a895681bf00544a640d9802a268206bc0151355030e00a8940817f00544bb40bd802a061c4528bf481672adc06d40b1802a301a055c015140d026600a8a6a812f00541758f14812b105c4d7409386460332021c7450746010a048c383036102260e5823c810f08c409d408382060e4c4ff812d04da0e1203fc233024901de49890f680e300545d2406f8606063a01fc3a30e8a00fc5e6406b8d7e012202bc88b081e0a2c05540018002015a028c00100a101a6000835880cb000434240638002131a02ec001095d016e000827280b3000442540558002330a026c0010fe1012e0008a0a809300046be4047800220ea022c0010ea1010e0008720807b29ac1cb8ab280732acc2078a6a806f2abc54f8a730f2e26e201ac00121ea070a019c69d019d00c62f480ce805b0a3c629402980021adc0118cc2803f0134677400f8922) (ReplayFast.packedGroup 6 0x2c401081450d7a316400d832c8047002c07880610132103c08e888b0516185c03980f9089a08bc10081fb014206bc0588c0d010600840a287932071008632b887301ba08140be400580c200140108057013100860588061000a004c05582f50132008407c802f1e8d008605882290285001600280f08027004407a400580560012008c0610132018400880350022008401180eb049601cc207811d0896009c0a28397131a02aa008c0210052008c016801301c62a7c073824b00e600444a5811d1bea16e402a8709131a051435a81e3004d00b6010801d004600cc07140218052008c030800b01d600840168033a2de037a016c00b04962a7c039802d006d00860308023005203ac1258073072e008407780c5005b0a2c0488b21004e033c0338705028900a60758061013202940a28023005245bc207888b01b20474095828b051e01cc05587bb0d962202014c0a5028a008c016804702b6039c0528028805b008c030916f18a6037c147800b01ed00a60168144804701840118105006603ec005811f0052008c01980fb0082282401d81128067008c0308105091200cc009811f0072222a019c06100460414188804101c241cc00e811e804705640308099004600cc50480f30077122424985ff028900ce03080230076004c01e803f006602940fa4033828a07d4019836900e500fe022888b01cd00f6244828b0f22051414780aa80771224314800d153a01cc01d80e711160a2c3c88145010e003a01dc629001a122401b803985160a3c3c88144806f00f41d74023804603ac01c8489006e018404c803b001e033c0a287910516040c53c403b80c200dc04c8a9d158201ca01cc0eb014a0514249802300c200cc0398131007202940a28759076a156c04740398eb2045406190430466240201bc06114a6051c207801d153d00ce24480a51582062a011c00b00c2026435c80330042008c06f8151076900860308099081e018401040338016018404c8033006b0084207403382b62a7a009c7450026011c3a684668063222c01183b4805304a4207401f82fa1c1200dc3a1028500660de8fbb03a231e409780b105e2027c068400b800e019400580ef01d603e400080d902aa049c01040078006006400d80b1028a001c0a190f1034a1afc09f400781f2000406c806100360514000809901d600844a59097000e003c14580288033006c058814500020c442028109024a018404c8121000604ec03883b512960a4c244813509161afc00c85508037045c00f85b1009e006a00fc00101b2007c075401b81d603d4058800101b203e41d1806f007e0aec0a18ad105e2101c2128449003608cc039401d803a2f6c00e807d008a011c00286b50e9a03d407c90011ed9007608b83ad000600842a580ab074600c408b803301ea029400e4033806603bc06c816f07da0f642128fbf01f100ce0398033023601fc0854033800601cc01a8033008100d603d807300ee2a7405f40318a9602ac1d186e1022e0eb405880311cce051401a86c3126604ba01ac3b509320bc41898c77084a111c07c4031800604c4094816f07da2a14664402f85160a3c3f0814480430624075401d9cce0512001c401006a000c00e902b02de40d42bb881909561ee449983e510ca3af200ec035103212c42558073000600e41a5812f0041000e2b68c1d006a167c0018137021a0074435800300a202d2001c03b006a01840a78167007600d4030814f0016167c0178003008500be01a8051007601840a78027023a00c440c823f09460e643a4874701823fac042804d005e05e40d44031801600ec039805100c2012401b810514a629a411d8031168d00ee60e81330b3e00d481a902b0aee30dc02980c102f611bc01d847504562542029c0350b3e06dc2374051985a00d60308401006900de20780368093016c08a4035983a00d4005859f00a2047406b840f01cd00d601a8c1d008e2064029824d009100d60238c1d006a2064024c74500d2014a01ac0490b3e002c3a28035008e307440c8053068a06c446483628093011c60e859f00922064814801d00a608c420d40498132002c0238745183a012407e810700d201cc02980312116016402f89d880b3043c0468d7880ab020c0694051829a0262024c59f029900a610280728047037c09680e2800b004c1d18005083a1094022918901f2332407a4005835e014407580050002011c3a28023038200a45ed875f1f8626dc3078517014615546c9863a804706bc030800100aa1d1403e80490162001402880eb0b3601147a98113022a008c0884051808e014414580010b86000e38e800280a30184000874500a2012403e4051808e055c0228c1d023a0ed40828a8b14d1012e2a18072808f05140008047030e03ca023c061008a051404c828f18a61224249881901d5011600080aa80571d3400080bc804b107420381af02c20bc45d6402387460d9c6648425080e0bc411a81450046050c56880b0804746647a3401380020152008c087019d00160b08001000a1c6c38e804a800b0034002816300a1001600680110e8a01240228001000a03340e3863703fa09bc009842100d6203c06581730159004e81e8fb102e61fd44064005801a0044000871f02be10843b389a30a620c1425d8fb10f3205140fe80050a3100460b8817e801b01f4000c0b10026)) (q (ReplayFast.packedGroup 4 0x50c39f828b0415001e0a28009000e03aa006c005000201d2005c00506fe0ff4000800b0d7a0a9c8a6400b8c520e5c00283fd00121b841d890b101a90006005800101e2002c02b8605001a002c002800106fe003c1fe825101022b2c13b400f80e6185c075400d801600243708005055a00340a2837f0622110c0be813d001e005c25c81390dda0ff4128828d1ae63b5c07681e5081a1182006c005001202a4058400b800a2ebc00580090dc20014006801186960024370812f0281002e023800b001e00440398a431116038a008c009028a1cfc0a1816b0009003e004814502fa0cfa005c005175e011c0a2828f01ce002407f800501fa185c039816d000d002600283e9001e002c0048117051600c2007c0f5000a074400e4009800a03d4004804a801703d4002800900e6088c43280110016238c0a2800f00c2001407a81d11432190c1478180802303d400281d1003a150c0308145020203fc05f80e300da02c2005c0f5000a0024039822310ca051400787051d4e019a003c0cf001e007a002c00501d6001c08b80d920e603c2003c011000e0072002c0110026001407c80eb01e6002c05580b11992109400d80f10746009200dc0f9001602ac0588367080a018404c8183016e0512005c00b01e2018404c8617111601cc145802306c2) (ReplayFast.packedGroup 2 0x1841f0001000e1f780018006045c00080f1000a006400e4001872e001c1d88001000a00540a3400780020eb40038131081d001e0068009000e03fc20286e100160012006c0070012101400086e1000a41cc083800b91160a3c0088144800f001400483fd001600340a2800702d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45889 : (runProg 6 (evenMask 217) (s45889,get4 s45889 0) p45889).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h104 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s45889 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3755,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1439,(R (R Z5868 u63 63) u127 127),Z1439,Z1439⟩,⟨Z2332,Z6644,Z2332,Z2332⟩⟩,⟨⟨(R u84 Z187 84),(R Z4658 u117 117),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z851 65),Z5534,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1701 65),Z6104,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2635 u179 179),Z6892,(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨Z387,(R Z4879 u117 117),Z387,Z387⟩,⟨Z1051,Z5656,Z1051,Z1051⟩,⟨Z1835,Z6292,Z1835,Z1835⟩,⟨(R u57 Z2940 57),(R (R Z7728 u108 108) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z553,(R (R Z5035 u63 63) u127 127),Z553,Z553⟩,⟨(R u84 Z1220 84),(R Z5764 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2035,Z6460,Z2035,Z2035⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4002,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),Z5358,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1498 u94 94),Z5980,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u107 Z2434 107),(R Z6692 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z290,Z4744,Z290,Z290⟩,⟨Z899,Z5575,Z899,Z899⟩,⟨Z1744,Z6142,Z1744,Z1744⟩,⟨Z2677,(R Z7051 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z446,Z4896,Z446,Z446⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5684,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1894,(R Z6332 u104 104),Z1894,Z1894⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z7798 u104 104),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨Z589,(R (R Z5056 u63 63) u127 127),Z589,Z589⟩,⟨(R u121 Z1271 121),(R Z5784 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2115 121),(R Z6514 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4286,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z780,Z5391,Z780,Z780⟩,⟨(R Z1603 u127 127),(R Z6016 u108 108),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),Z6749,(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z315 7),Z4794,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z943 u27 27),Z5601,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1763,Z6184,Z1763,Z1763⟩,⟨(R Z2821 u117 117),(R (R Z7288 u108 108) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z480,Z4950,Z480,Z480⟩,⟨(R u7 Z1143 7),Z5700,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z6376,Z1937,Z1937⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7848 u104 104) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z623,(R Z5243 u117 117),Z623,Z623⟩,⟨(R Z1339 u94 94),(R Z5833 u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z6554 u28 28) u108 108),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4502,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z804,(R (R Z5411 u63 63) u127 127),Z804,Z804⟩,⟨(R Z1653 u94 94),Z6056,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6861 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z336 7),Z4842,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1010 84),Z5632,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1818,Z6232,Z1818,Z1818⟩,⟨Z2878,(R Z7488 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4999,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1182,Z5736,Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z6418,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3317⟩,⟨⟨Z652,Z5275,Z652,Z652⟩,⟨(R u91 Z1421 91),(R (R Z5851 u63 63) u127 127),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2256,Z6604,Z2256,Z2256⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z713 7),Z5334,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,(R (R Z5872 u63 63) u127 127),Z1461,Z1461⟩,⟨(R Z2344 u110 110),(R Z6656 u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4686,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z859,(R (R Z5541 u63 63) u127 127),Z859,Z859⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨Z2658,(R Z6896 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z415 65),Z4884,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5661,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1848,Z6300,Z1848,Z1848⟩,⟨(R u57 Z2947 57),(R (R Z7746 u28 28) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z561,(R (R Z5041 u63 63) u127 127),Z561,Z561⟩,⟨Z1224,(R Z5770 u117 117),Z1224,Z1224⟩,⟨Z2044,(R Z6476 u104 104),Z2044,Z2044⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),Z5363,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1556,Z5988,Z1556,Z1556⟩,⟨Z2454,(R Z6700 u108 108),Z2454,Z2454⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4750 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z904 84),(R (R Z5580 u63 63) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1751,(R Z6152 u104 104),Z1751,Z1751⟩,⟨(R Z2689 u20 20),(R Z7078 u108 108),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨Z454,(R (R (R Z4900 u63 63) u117 117) u127 127),Z454,Z454⟩,⟨Z1114,Z5688,Z1114,Z1114⟩,⟨Z1899,(R Z6344 u116 116),Z1899,Z1899⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7810 u104 104) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z596 u108 108),Z5202,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u121 Z1279 121),(R (R Z5788 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6524,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4407 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z788,Z5395,Z788,Z788⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6026,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),(R Z6760 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4815,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z950 84),(R (R Z5607 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1788,(R Z6196 u28 28),Z1788,Z1788⟩,⟨Z2829,(R Z7439 u104 104),Z2829,Z2829⟩⟩,⟨⟨Z484,Z4973,Z484,Z484⟩,⟨(R u7 Z1149 7),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6386 u108 108),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u126 Z3197 126)⟩,⟨⟨Z629,Z5251,Z629,Z629⟩,⟨(R u91 Z1370 91),(R (R Z5837 u63 63) u127 127),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u107 Z2226 107),(R Z6566 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3545⟩⟩,⟨⟨⟨Z141,Z4562,Z141,Z141⟩,⟨Z808,(R (R Z5416 u63 63) u127 127),Z808,Z808⟩,⟨(R Z1658 u94 94),Z6068,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R Z2610 u116 116),(R (R Z6874 u104 104) u108 108),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4846,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5639 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1823,Z6248,Z1823,Z1823⟩,⟨Z2897,(R Z7563 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R u107 Z523 107),Z5006,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1198,Z5741,Z1198,Z1198⟩,⟨(R u7 Z1993 7),Z6428,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3321⟩,⟨⟨Z663,(R (R Z5291 u63 63) u127 127),Z663,Z663⟩,⟨(R u91 (R u84 Z1425 84) 91),(R (R Z5856 u63 63) u127 127),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨Z2260,(R Z6614 u108 108),Z2260,Z2260⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z5341,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5960,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2423 u43 43),(R Z6668 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z268,(R Z4709 u117 117),Z268,Z268⟩,⟨Z883,Z5549,Z883,Z883⟩,⟨Z1726,Z6124,Z1726,Z1726⟩,⟨(R (R Z2664 u116 116) u123 123),Z6900,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4888 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1076,Z5667,Z1076,Z1076⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z6310 u28 28),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2952 121),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z574,(R (R Z5046 u63 63) u127 127),Z574,Z574⟩,⟨Z1228,Z5774,Z1228,Z1228⟩,⟨Z2053,(R Z6488 u116 116),Z2053,Z2053⟩,Z3386⟩⟩,⟨⟨⟨Z35,Z4082,Z35,Z35⟩,⟨Z768,Z5368,Z768,Z768⟩,⟨(R (R Z1579 u27 27) u63 63),Z5996,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2472,(R Z6710 u116 116),Z2472,Z2472⟩⟩,⟨⟨(R Z298 u69 69),Z4777,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z909,(R (R Z5585 u63 63) u127 127),Z909,Z909⟩,⟨Z1755,(R Z6164 u116 116),Z1755,Z1755⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7158 u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z469,Z4932,Z469,Z469⟩,⟨(R Z1127 u94 94),(R (R Z5692 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6354,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7823 u104 104) u108 108),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z605,Z5223,Z605,Z605⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5822 u63 63) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,Z6532,Z2136,Z2136⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4466 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z796,Z5401,Z796,Z796⟩,⟨Z1638,Z6036,Z1638,Z1638⟩,⟨(R u121 Z2547 121),(R Z6789 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4823,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z997 84),(R Z5613 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z1793 107),Z6208,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2857,(R (R Z7449 u28 28) u108 108),Z2857,Z2857⟩⟩,⟨⟨Z488,Z4983,Z488,Z488⟩,⟨(R u71 Z1165 71),Z5711,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6398,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨Z638,Z5260,Z638,Z638⟩,⟨(R u91 Z1378 91),(R (R Z5842 u63 63) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6580,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3550⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4585 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u1 Z814 1),Z5518,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z6082 u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2619,Z6884,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4858 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1023,Z5645,Z1023,Z1023⟩,⟨Z1827,Z6264,Z1827,Z1827⟩,⟨Z2913,(R Z7610 u116 116),Z2913,Z2913⟩⟩,⟨⟨(R u91 Z531 91),Z5015,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R Z1207 u20 20),(R Z5747 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2016 71),(R Z6436 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3326⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5297 u63 63) u127 127),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1430 91),Z5860,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2295,(R Z6624 u116 116),Z2295,Z2295⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z5353,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1490,Z5972,Z1490,Z1490⟩,⟨(R u107 Z2428 107),(R (R Z6682 u104 104) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z284,(R (R Z4725 u63 63) u127 127),Z284,Z284⟩,⟨(R u84 Z891 84),(R Z5562 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1739,(R Z6132 u28 28),Z1739,Z1739⟩,⟨Z2669,(R Z7036 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u65 Z431 65),Z4892,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1088,(R (R Z5671 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1876,Z6320,Z1876,Z1876⟩,⟨(R u121 Z2960 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z580,(R Z5052 u117 117),Z580,Z580⟩,⟨(R u57 Z1245 57),Z5780,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2083,Z6500,Z2083,Z2083⟩,Z3425⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4118 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z775,Z5376,Z775,Z775⟩,⟨(R u91 Z1584 91),Z6006,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),Z6733,(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4783 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z5593,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1759,Z6176,Z1759,Z1759⟩,⟨(R u126 Z2813 126),(R Z7200 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z476,Z4945,Z476,Z476⟩,⟨(R u7 Z1135 7),Z5696,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1924,(R Z6362 u28 28),Z1924,Z1924⟩,⟨(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R Z7835 u104 104) u116 116),(R (R (R Z3118 u108 108) u116 116) u123 123),(R (R (R Z3118 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z615,Z5233,Z615,Z615⟩,⟨Z1328,(R Z5828 u117 117),Z1328,Z1328⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6544 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4486,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z800,Z5406,Z800,Z800⟩,⟨Z1642,Z6048,Z1642,Z1642⟩,⟨Z2576,(R (R Z6846 u28 28) u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z332 71),(R Z4834 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1002 84),Z5626,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u107 Z1799 107),(R Z6218 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2874 u117 117),(R Z7470 u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z492,(R (R Z4990 u63 63) u127 127),Z492,Z492⟩,⟨(R u71 Z1172 71),Z5729,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6408,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z647 u69 69),(R (R Z5267 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u91 Z1390 91) u123 123),(R Z5847 u117 117),(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6592,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3611⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4633 u117 117),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u65 Z843 65),Z5526,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1694 65),Z6092,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z6888,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z365 71),(R Z4864 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1044,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1044,Z1044⟩,⟨Z1831,(R Z6280 u108 108),Z1831,Z1831⟩,⟨(R Z2928 u104 104),(R Z7671 u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z547,(R (R Z5020 u63 63) u127 127),Z547,Z547⟩,⟨(R u84 Z1213 84),(R (R Z5751 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2022 71),Z6448,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3353⟩,⟨⟨Z689,Z5305,Z689,Z689⟩,⟨(R u84 Z1434 84),(R Z5864 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6634 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z705,Z5310,Z705,Z705⟩,⟨(R u84 Z1440 84),(R Z5869 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,(R Z6646 u116 116),Z2336,Z2336⟩⟩,⟨⟨Z189,Z4666,Z189,Z189⟩,⟨(R u65 Z853 65),Z5535,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1703 65),Z6108,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z6893,Z2651,Z2651⟩⟩,⟨⟨(R u1 Z389 1),Z4881,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1054,Z5657,Z1054,Z1054⟩,⟨Z1836,Z6294,Z1836,Z1836⟩,⟨(R u57 Z2941 57),(R Z7729 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z555,Z5036,Z555,Z555⟩,⟨(R u84 Z1221 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2036,Z6464,Z2036,Z2036⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4010,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),Z5360,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1499,Z5982,Z1499,Z1499⟩,⟨(R u107 Z2438 107),(R (R Z6694 u108 108) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z291,Z4745,Z291,Z291⟩,⟨(R u84 Z901 84),(R (R Z5576 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,Z6144,Z1746,Z1746⟩,⟨Z2678,(R Z7058 u28 28),Z2678,Z2678⟩⟩,⟨⟨Z450,(R (R Z4897 u63 63) u127 127),Z450,Z450⟩,⟨Z1103,Z5685,Z1103,Z1103⟩,⟨Z1895,(R Z6334 u108 108),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7799 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z593,Z5195,Z593,Z593⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2117 121),(R Z6516 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4290,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z782,Z5392,Z782,Z782⟩,⟨Z1606,Z6020,Z1606,Z1606⟩,⟨Z2507,Z6752,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z316 7),Z4796,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5602,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1764,Z6188,Z1764,Z1764⟩,⟨Z2825,(R Z7303 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z481,(R (R Z4951 u63 63) u127 127),Z481,Z481⟩,⟨(R u7 Z1145 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6380,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7851 u108 108) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z625,Z5245,Z625,Z625⟩,⟨(R Z1340 u94 94),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z6560 u28 28),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4506,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z805,(R Z5413 u117 117),Z805,Z805⟩,⟨(R Z1654 u94 94),Z6058,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2596,(R Z6864 u104 104),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z337 7),Z4843,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1013 84),(R Z5634 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1819,Z6236,Z1819,Z1819⟩,⟨Z2884,(R Z7508 u108 108),Z2884,Z2884⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5000,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1184,(R (R Z5737 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u7 Z1987 7),Z6420,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3318⟩,⟨⟨Z653,(R (R Z5276 u63 63) u127 127),Z653,Z653⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z5852 u63 63) u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨Z2257,Z6608,Z2257,Z2257⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3821,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z714 7),(R Z5336 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1464,Z5954,Z1464,Z1464⟩,⟨(R Z2345 u110 110),(R Z6660 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z864,Z5545,Z864,Z864⟩,⟨Z1720,Z6116,Z1720,Z1720⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6897 u108 108),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4885 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R Z5662 u63 63) u127 127),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z6304,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7750 u28 28) u108 108),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z564,Z5042,Z564,Z564⟩,⟨(R u84 Z1225 84),Z5771,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2045,(R Z6480 u108 108),Z2045,Z2045⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4046 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z751 71),Z5365,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1574 u27 27),(R Z5990 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2459,(R Z6702 u116 116),Z2459,Z2459⟩⟩,⟨⟨(R Z295 u69 69),Z4768,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z905 84),(R Z5581 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1752,(R Z6154 u108 108),Z1752,Z1752⟩,⟨Z2735,(R Z7080 u116 116),Z2735,Z2735⟩⟩,⟨⟨Z456,Z4901,Z456,Z456⟩,⟨(R Z1123 u94 94),(R Z5689 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1902,Z6348,Z1902,Z1902⟩,⟨(R u57 Z3020 57),(R (R Z7813 u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z597 u108 108),Z5206,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u121 Z1280 121),Z5817,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6526 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4422,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z790,(R (R Z5396 u63 63) u127 127),Z790,Z790⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6028,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2535 121),(R Z6762 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4818,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5610,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨(R Z1789 u43 43),Z6200,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2848,(R Z7442 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z485,(R Z4975 u117 117),Z485,Z485⟩,⟨(R u71 Z1158 71),Z5705,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1956,Z6392,Z1956,Z1956⟩,(R u126 Z3200 126)⟩,⟨⟨Z631,Z5253,Z631,Z631⟩,⟨(R u91 Z1372 91),Z5838,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u107 Z2228 107),(R Z6568 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3546⟩⟩,⟨⟨⟨Z159,Z4566,Z159,Z159⟩,⟨Z809,(R (R Z5417 u63 63) u127 127),Z809,Z809⟩,⟨Z1659,Z6072,Z1659,Z1659⟩,⟨Z2611,(R (R Z6876 u104 104) u116 116),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z341 7),Z4847,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5641,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1824,Z6252,Z1824,Z1824⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7590 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u91 Z525 91),Z5007,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1202,(R (R Z5742 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u7 Z1995 7),(R Z6430 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3322⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5292,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1426 91),(R Z5857 u117 117),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2261,Z6618,Z2261,Z2261⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z5350,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1484,Z5962,Z1484,Z1484⟩,⟨(R Z2425 u63 63),Z6672,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z269,(R (R (R Z4718 u63 63) u117 117) u127 127),Z269,Z269⟩,⟨Z884,(R (R Z5550 u63 63) u127 127),Z884,Z884⟩,⟨Z1729,Z6126,Z1729,Z1729⟩,⟨(R Z2665 u123 123),(R (R Z6999 u28 28) u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z427 65),Z4889,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1077,(R Z5668 u117 117),Z1077,Z1077⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6312 u28 28),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2953 121),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z575,Z5048,Z575,Z575⟩,⟨Z1232,Z5776,Z1232,Z1232⟩,⟨Z2054,Z6492,Z2054,Z2054⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4098,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z770,Z5371,Z770,Z770⟩,⟨(R u91 Z1580 91),Z5998,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6712 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z304 7),Z4778,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z910,(R (R Z5586 u63 63) u127 127),Z910,Z910⟩,⟨Z1756,Z6166,Z1756,Z1756⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7192 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z470,(R Z4933 u117 117),Z470,Z470⟩,⟨(R Z1128 u94 94),Z5693,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6356,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7825 u104 104) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z606,Z5224,Z606,Z606⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5824 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2140,(R Z6536 u28 28),Z2140,Z2140⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4467 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z797,(R (R Z5402 u63 63) u127 127),Z797,Z797⟩,⟨Z1639,Z6040,Z1639,Z1639⟩,⟨(R u121 Z2548 121),(R Z6791 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4825 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z998 84),Z5615,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1794,Z6212,Z1794,Z1794⟩,⟨Z2858,(R (R Z7451 u28 28) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z489,Z4985,Z489,Z489⟩,⟨(R u71 Z1167 71),Z5714,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6400,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u126 Z3301 126)⟩,⟨⟨Z641,Z5261,Z641,Z641⟩,⟨(R u91 Z1381 91),(R Z5843 u117 117),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),(R Z6582 u104 104),(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3551⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4586 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u1 Z817 1),Z5519,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),(R Z6084 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2620,Z6885,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z361 71),Z4861,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1027,(R (R Z5646 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1828,Z6268,Z1828,Z1828⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7616 u116 116),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5016,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R Z1208 u20 20),(R Z5748 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2018 71),Z6440,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3328⟩,⟨⟨Z679,Z5301,Z679,Z679⟩,⟨(R u84 Z1431 84),(R (R Z5861 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2308,Z6626,Z2308,Z2308⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3974,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z5355,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1495 u94 94),Z5974,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2429,(R (R Z6684 u104 104) u116 116),Z2429,Z2429⟩⟩,⟨⟨Z287,(R (R Z4730 u63 63) u127 127),Z287,Z287⟩,⟨(R u84 Z892 84),Z5563,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1740,Z6136,Z1740,Z1740⟩,⟨Z2671,Z7038,Z2671,Z2671⟩⟩,⟨⟨Z436,(R (R Z4893 u63 63) u127 127),Z436,Z436⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5681,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1879,Z6324,Z1879,Z1879⟩,⟨(R u121 Z2961 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z583,(R (R (R Z5053 u63 63) u117 117) u127 127),Z583,Z583⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5781,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2089 57),Z6502,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4221,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z777,(R Z5378 u117 117),Z777,Z777⟩,⟨(R u91 Z1585 91),Z6008,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6738 u28 28),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z310 7),Z4787,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z940 u20 20),(R Z5594 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1760,Z6178,Z1760,Z1760⟩,⟨(R u126 Z2815 126),(R (R Z7252 u28 28) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z477,Z4946,Z477,Z477⟩,⟨(R u7 Z1137 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1925,(R Z6364 u28 28),Z1925,Z1925⟩,⟨(R (R Z3119 u116 116) u123 123),(R Z7842 u116 116),(R (R Z3119 u116 116) u123 123),(R (R Z3119 u116 116) u123 123)⟩⟩,⟨⟨Z618,Z5235,Z618,Z618⟩,⟨(R Z1336 u94 94),Z5829,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6548 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4490,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z801,(R (R Z5407 u63 63) u127 127),Z801,Z801⟩,⟨Z1649,Z6050,Z1649,Z1649⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6856,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4836,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1004 84),(R Z5628 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u107 Z1805 107),Z6224,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2875 u117 117) u127 127),(R (R Z7481 u104 104) u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z493,Z4996,Z493,Z493⟩,⟨(R u71 Z1174 71),Z5730,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1977,(R Z6412 u28 28),Z1977,Z1977⟩,(R u126 Z3305 126)⟩,⟨⟨(R Z649 u69 69),Z5270,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R u91 Z1391 91) u123 123),(R Z5848 u117 117),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2253,(R Z6594 u116 116),Z2253,Z2253⟩,Z3613⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4634 u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u65 Z845 65),Z5527,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),(R Z6094 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2630,Z6889,Z2630,Z2630⟩⟩,⟨⟨(R u71 Z366 71),Z4865,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1046,Z5650,Z1046,Z1046⟩,⟨Z1832,Z6284,Z1832,Z1832⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7687 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z548,Z5030,Z548,Z548⟩,⟨(R u84 Z1215 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2023 71),Z6450,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3355⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5306 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u84 Z1435 84),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6636 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z707 7),(R (R Z5311 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1447,Z1447⟩,⟨Z2339,(R Z6648 u116 116),Z2339,Z2339⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4670 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z854 65),(R Z5538 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1704 65),Z6110,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z6894,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4882 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1060,Z5658,Z1060,Z1060⟩,⟨Z1837,Z6296,Z1837,Z1837⟩,⟨(R u57 Z2945 57),(R Z7732 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z557,(R Z5038 u117 117),Z557,Z557⟩,⟨Z1222,Z5768,Z1222,Z1222⟩,⟨Z2041,Z6468,Z2041,Z2041⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4022,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z746 71),Z5361,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1553,Z5984,Z1553,Z1553⟩,⟨(R u107 Z2440 107),(R (R Z6696 u108 108) u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z292,(R Z4747 u117 117),Z292,Z292⟩,⟨(R u84 Z902 84),(R Z5577 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1749,Z6148,Z1749,Z1749⟩,⟨Z2680,(R Z7072 u28 28),Z2680,Z2680⟩⟩,⟨⟨Z452,(R Z4898 u117 117),Z452,Z452⟩,⟨Z1105,(R (R Z5686 u63 63) u127 127),Z1105,Z1105⟩,⟨Z1897,Z6340,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7806 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z594 u108 108),Z5198,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5786,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2119 121),(R Z6518 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4309 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z783,(R Z5393 u117 117),Z783,Z783⟩,⟨Z1614,(R Z6022 u116 116),Z1614,Z1614⟩,⟨(R u57 Z2509 57),(R Z6754 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4797,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z947 84),Z5603,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨Z2826,(R Z7419 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z482,Z4968,Z482,Z482⟩,⟨(R u7 Z1146 7),(R Z5702 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6382 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z626,(R (R Z5246 u63 63) u127 127),Z626,Z626⟩,⟨(R u91 Z1368 91),Z5835,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2187 u110 110),(R (R Z6562 u28 28) u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4510 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z806,(R (R (R Z5414 u63 63) u117 117) u127 127),Z806,Z806⟩,⟨(R Z1655 u94 94),Z6060,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2607 u116 116),(R Z6865 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4844,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1017 84),Z5636,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1820,Z6240,Z1820,Z1820⟩,⟨Z2885,(R (R Z7527 u28 28) u108 108),Z2885,Z2885⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z5001 u63 63) u127 127),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1196,(R Z5739 u117 117),Z1196,Z1196⟩,⟨(R u7 Z1990 7),Z6424,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3319⟩,⟨⟨Z654,(R Z5288 u117 117),Z654,Z654⟩,⟨(R u91 Z1423 91),Z5854,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2258,(R Z6610 u104 104),Z2258,Z2258⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3822,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),Z5338,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5956,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2346 u110 110),Z6664,(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨Z247,(R (R Z4705 u63 63) u127 127),Z247,Z247⟩,⟨Z873,Z5546,Z873,Z873⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨(R (R Z2661 u116 116) u123 123),Z6898,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z421 65),Z4886,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5665,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6306,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2950 121),(R (R Z7752 u28 28) u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),(R Z5043 u117 117),(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u84 Z1226 84),Z5772,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2047,Z6484,Z2047,Z2047⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4058,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z754,Z5366,Z754,Z754⟩,⟨(R Z1577 u63 63),(R Z5992 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2461,(R Z6704 u116 116),Z2461,Z2461⟩⟩,⟨⟨(R Z296 u69 69),Z4770,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z906 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1753,Z6160,Z1753,Z1753⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7133 u28 28) u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z459,(R (R Z4902 u63 63) u127 127),Z459,Z459⟩,⟨(R Z1124 u94 94),Z5690,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1918 u117 117),Z6350,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨Z3071,(R Z7817 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z5207 u63 63) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1288,(R Z5819 u117 117),Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z6528 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4437,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z791,Z5397,Z791,Z791⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6030,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),Z6763,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4819,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z958 91),Z5611,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1790 u43 43),Z6202,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2849 u63 63),Z7443,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z486,Z4977,Z486,Z486⟩,⟨(R u71 Z1161 71),(R (R Z5706 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,(R Z6394 u116 116),Z1957,Z1957⟩,(R u126 Z3201 126)⟩,⟨⟨Z632,Z5256,Z632,Z632⟩,⟨(R u91 Z1373 91),(R Z5839 u117 117),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u107 Z2230 107),Z6572,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3547⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4574 u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z810,Z5513,Z810,Z810⟩,⟨(R u1 Z1663 1),Z6076,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2612 u116 116),(R (R Z6879 u108 108) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4848 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5642 u63 63) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1825,(R Z6256 u28 28),Z1825,Z1825⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7593 u28 28) u108 108),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u107 Z526 107),(R Z5008 u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1203 u20 20),Z5744,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6432 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3324⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5294 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R Z5858 u117 117),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,⟨Z2262,Z6620,Z2262,Z2262⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),(R (R Z5351 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1485,Z5964,Z1485,Z1485⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z6674 u104 104) u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩⟩,⟨⟨Z270,(R (R (R Z4719 u63 63) u117 117) u127 127),Z270,Z270⟩,⟨(R Z885 u20 20),Z5559,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1734,Z6128,Z1734,Z1734⟩,⟨Z2667,(R Z7020 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u65 Z428 65),(R Z4890 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1079,Z5669,Z1079,Z1079⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),Z6316,(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2958 121),(R (R Z7762 u28 28) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z577,(R (R Z5050 u63 63) u127 127),Z577,Z577⟩,⟨Z1235,Z5777,Z1235,Z1235⟩,⟨Z2055,(R Z6494 u28 28),Z2055,Z2055⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4106 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z771,(R (R Z5372 u63 63) u127 127),Z771,Z771⟩,⟨Z1581,Z6002,Z1581,Z1581⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6713,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 Z306 7),Z4779,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z915,Z5588,Z915,Z915⟩,⟨Z1757,Z6168,Z1757,Z1757⟩,⟨(R u126 Z2809 126),Z7196,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z472,Z4935,Z472,Z472⟩,⟨Z1129,(R Z5694 u117 117),Z1129,Z1129⟩,⟨(R (R Z1922 u69 69) u117 117),Z6358,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7828 u108 108) u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z609,Z5227,Z609,Z609⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5826,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2145,(R Z6538 u28 28),Z2145,Z2145⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4470,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z798,Z5403,Z798,Z798⟩,⟨Z1640,Z6044,Z1640,Z1640⟩,⟨(R Z2556 u117 117),(R (R Z6843 u28 28) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4832,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z999 84),(R (R Z5616 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z1796 107),(R Z6214 u104 104),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7457 u108 108),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z490,Z4986,Z490,Z490⟩,⟨(R u71 Z1169 71),Z5715,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6404,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u126 Z3302 126)⟩,⟨⟨Z644,(R Z5264 u117 117),Z644,Z644⟩,⟨(R u91 Z1384 91),Z5844,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6584 u104 104),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3609⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4587 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u1 Z823 1),(R (R Z5520 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z6086 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2623,Z6886,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z362 71),Z4862,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1032,(R Z5647 u117 117),Z1032,Z1032⟩,⟨Z1829,Z6272,Z1829,Z1829⟩,⟨(R Z2926 u116 116),(R (R Z7625 u104 104) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5017 u117 117),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u84 Z1209 84),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2019 71),(R Z6442 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3351⟩,⟨⟨Z680,(R (R Z5302 u63 63) u127 127),Z680,Z680⟩,⟨Z1432,(R (R Z5862 u63 63) u127 127),Z1432,Z1432⟩,⟨Z2310,Z6628,Z2310,Z2310⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3982,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),Z5356,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1496 u94 94),Z5976,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2431,(R Z6686 u104 104),Z2431,Z2431⟩⟩,⟨⟨Z288,(R (R Z4731 u63 63) u127 127),Z288,Z288⟩,⟨(R u84 Z894 84),(R (R Z5565 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1741,Z6138,Z1741,Z1741⟩,⟨Z2672,(R Z7043 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z440,(R Z4894 u117 117),Z440,Z440⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5682,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1888,Z6328,Z1888,Z1888⟩,⟨(R u121 Z2962 121),(R Z7780 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z584,Z5054,Z584,Z584⟩,⟨(R u121 Z1268 121),(R (R Z5782 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2102 57),Z6508,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4262,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z778,Z5380,Z778,Z778⟩,⟨(R u91 Z1590 91),(R Z6010 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z6744 u108 108),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z311 7),Z4788,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z5596,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1761,Z6180,Z1761,Z1761⟩,⟨(R u126 Z2816 126),(R (R Z7253 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z478,Z4947,Z478,Z478⟩,⟨(R u7 Z1139 7),(R Z5698 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,Z6366,Z1928,Z1928⟩,⟨(R (R Z3120 u108 108) u123 123),(R (R (R Z7844 u104 104) u108 108) u116 116),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨Z620,Z5241,Z620,Z620⟩,⟨(R Z1337 u94 94),(R (R Z5831 u63 63) u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6550 u28 28) u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4494,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z802,Z5409,Z802,Z802⟩,⟨Z1650,Z6052,Z1650,Z1650⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6858 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z334,(R (R Z4837 u63 63) u127 127),Z334,Z334⟩,⟨(R u84 Z1007 84),Z5630,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u107 Z1808 107),(R Z6226 u116 116),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2876 u127 127),(R Z7482 u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R Z514 u27 27),Z4997,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u71 Z1175 71),(R (R Z5731 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1981 7),Z6414,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z650 u69 69),Z5271,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u91 Z1392 91) u123 123),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2254,(R Z6596 u116 116),Z2254,Z2254⟩,Z3632⟩⟩,⟨⟨⟨Z185,Z4642,Z185,Z185⟩,⟨(R u65 Z847 65),Z5530,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z6096 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2631,Z6890,Z2631,Z2631⟩⟩,⟨⟨(R u71 Z368 71),Z4866,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1047,(R (R Z5651 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1833,(R Z6286 u116 116),Z1833,Z1833⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z7716 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z550,Z5031,Z550,Z550⟩,⟨Z1217,Z5762,Z1217,Z1217⟩,⟨(R Z2024 u104 104),Z6452,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3357⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5307 u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1437 84),Z5866,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6638 u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3800,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z710 7),(R (R Z5312 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1459,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨(R Z2342 u110 110),Z6652,(R Z2342 u110 110),(R Z2342 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4682,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z856 65),Z5540,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1706,Z6112,Z1706,Z1706⟩,⟨Z2655,Z6895,Z2655,Z2655⟩⟩,⟨⟨(R u1 Z398 1),Z4883,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1070 u69 69),Z5660,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1838,Z6298,Z1838,Z1838⟩,⟨(R u57 Z2946 57),(R (R Z7743 u28 28) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z559,Z5040,Z559,Z559⟩,⟨Z1223,Z5769,Z1223,Z1223⟩,⟨Z2042,Z6472,Z2042,Z2042⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4038,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),(R (R Z5362 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,Z5986,Z1555,Z1555⟩,⟨(R Z2451 u127 127),(R Z6698 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z293,Z4749,Z293,Z293⟩,⟨(R u84 Z903 84),Z5578,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1750,(R Z6150 u104 104),Z1750,Z1750⟩,⟨Z2683,(R Z7077 u104 104),Z2683,Z2683⟩⟩,⟨⟨Z453,(R Z4899 u117 117),Z453,Z453⟩,⟨Z1108,Z5687,Z1108,Z1108⟩,⟨Z1898,(R Z6342 u116 116),Z1898,Z1898⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7808 u104 104) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z595 u108 108),Z5201,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5787 u63 63) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6520 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4310 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z785,Z5394,Z785,Z785⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6024 u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),Z6758,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4798 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5606,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨(R Z1787 u43 43),Z6192,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2828,(R Z7430 u108 108),Z2828,Z2828⟩⟩,⟨⟨Z483,Z4971,Z483,Z483⟩,⟨(R u7 Z1148 7),(R Z5703 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6384 u104 104),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 Z3195 126)⟩,⟨⟨Z628,Z5248,Z628,Z628⟩,⟨(R u91 Z1369 91),(R (R Z5836 u63 63) u127 127),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2188 u108 108) u110 110),(R (R Z6564 u28 28) u116 116),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4550 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z807,Z5415,Z807,Z807⟩,⟨(R Z1656 u94 94),(R Z6064 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2608 u116 116),(R Z6867 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4845 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5637 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1822,Z6244,Z1822,Z1822⟩,⟨Z2888,(R Z7553 u108 108),Z2888,Z2888⟩⟩,⟨⟨(R u91 Z522 91),Z5002,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨Z1197,Z5740,Z1197,Z1197⟩,⟨(R u7 Z1992 7),Z6426,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3320⟩,⟨⟨Z657,Z5290,Z657,Z657⟩,⟨(R u91 Z1424 91),Z5855,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2259,(R Z6612 u104 104),Z2259,Z2259⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),(R (R Z5339 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5958,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2401,(R Z6666 u116 116),Z2401,Z2401⟩⟩,⟨⟨Z267,(R (R Z4707 u63 63) u127 127),Z267,Z267⟩,⟨Z882,(R Z5547 u117 117),Z882,Z882⟩,⟨Z1724,Z6120,Z1724,Z1724⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6899 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z422 65),Z4887,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5666,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6308,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2951 121),(R Z7753 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z573,Z5045,Z573,Z573⟩,⟨(R u84 Z1227 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2052,(R Z6486 u116 116),Z2052,Z2052⟩,Z3385⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4074,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z758,Z5367,Z758,Z758⟩,⟨(R (R Z1578 u27 27) u63 63),Z5994,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2463,Z6708,Z2463,Z2463⟩⟩,⟨⟨(R Z297 u69 69),Z4774,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z907,Z5584,Z907,Z907⟩,⟨Z1754,(R Z6162 u116 116),Z1754,Z1754⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7136 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z467,(R (R Z4903 u63 63) u127 127),Z467,Z467⟩,⟨(R Z1126 u94 94),Z5691,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1919 u69 69),Z6352,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z3079,(R Z7821 u116 116),Z3079,Z3079⟩⟩,⟨⟨Z599,Z5222,Z599,Z599⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5821,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),Z6530,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z795,Z5398,Z795,Z795⟩,⟨Z1637,Z6032,Z1637,Z1637⟩,⟨(R u121 Z2542 121),(R Z6783 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4822 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z961 91),Z5612,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1791 u43 43),Z6204,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2850 u63 63),(R (R Z7448 u28 28) u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z487,(R (R Z4978 u63 63) u127 127),Z487,Z487⟩,⟨(R u71 Z1163 71),(R (R Z5707 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1969,(R Z6396 u116 116),Z1969,Z1969⟩,(R u126 Z3204 126)⟩,⟨⟨Z635,(R (R Z5257 u63 63) u127 127),Z635,Z635⟩,⟨(R u91 Z1375 91),Z5841,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u107 Z2233 107),Z6576,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3548⟩⟩,⟨⟨⟨Z163,Z4578,Z163,Z163⟩,⟨Z811,(R Z5517 u117 117),Z811,Z811⟩,⟨(R u1 Z1668 1),Z6080,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2613,(R Z6883 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z343 7),Z4853,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5643 u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1826,Z6260,Z1826,Z1826⟩,⟨Z2908,(R Z7596 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z5010,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R Z1205 u20 20),(R (R Z5746 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6434 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3325⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5296,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R Z2267 u43 43),(R Z6622 u116 116),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z5352,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1487,Z5968,Z1487,Z1487⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6680 u104 104),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩⟩,⟨⟨Z271,Z4721,Z271,Z271⟩,⟨(R Z887 u20 20),Z5560,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1735,(R Z6130 u28 28),Z1735,Z1735⟩,⟨Z2668,(R (R Z7027 u104 104) u108 108),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z430 65),Z4891,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1082,Z5670,Z1082,Z1082⟩,⟨Z1871,Z6318,Z1871,Z1871⟩,⟨(R u121 Z2959 121),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z578,(R Z5051 u117 117),Z578,Z578⟩,⟨(R u57 Z1242 57),(R (R Z5778 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2056,(R Z6496 u28 28),Z2056,Z2056⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z774,Z5375,Z774,Z774⟩,⟨Z1582,Z6004,Z1582,Z1582⟩,⟨Z2490,Z6731,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z308 7),Z4782,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z917,Z5591,Z917,Z917⟩,⟨Z1758,Z6172,Z1758,Z1758⟩,⟨(R u126 Z2812 126),(R Z7198 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z473,Z4941,Z473,Z473⟩,⟨(R u7 Z1132 7),Z5695,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6360,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7832 u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z612,(R Z5231 u117 117),Z612,Z612⟩,⟨Z1322,(R (R Z5827 u63 63) u127 127),Z1322,Z1322⟩,⟨Z2151,(R Z6542 u28 28),Z2151,Z2151⟩,Z3500⟩⟩,⟨⟨⟨Z87,Z4474,Z87,Z87⟩,⟨Z799,Z5405,Z799,Z799⟩,⟨Z1641,Z6046,Z1641,Z1641⟩,⟨Z2560,(R (R Z6844 u28 28) u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z331 71),Z4833,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1001 84),Z5625,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1797,(R Z6216 u104 104),Z1797,Z1797⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7463 u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z491,Z4989,Z491,Z491⟩,⟨(R u71 Z1171 71),(R (R Z5716 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u110 110),Z6406,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z646 u69 69),Z5266,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R u91 Z1389 91) u123 123),(R (R Z5846 u63 63) u127 127),(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6588 u108 108),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3610⟩⟩,⟨⟨⟨Z182,Z4622,Z182,Z182⟩,⟨(R u65 Z840 65),Z5524,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1692 65),(R Z6088 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z6887,Z2625,Z2625⟩⟩,⟨⟨(R u71 Z363 71),Z4863,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1038,(R Z5648 u117 117),Z1038,Z1038⟩,⟨Z1830,(R Z6276 u104 104),Z1830,Z1830⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7632 u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z546,Z5019,Z546,Z546⟩,⟨Z1212,Z5750,Z1212,Z1212⟩,⟨(R u71 Z2021 71),(R Z6444 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3352⟩,⟨⟨Z683,Z5304,Z683,Z683⟩,⟨Z1433,(R Z5863 u117 117),Z1433,Z1433⟩,⟨Z2313,Z6632,Z2313,Z2313⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3986,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),Z5357,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1497 u94 94),Z5978,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u107 Z2432 107),(R Z6688 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z289,Z4735,Z289,Z289⟩,⟨Z897,(R (R Z5571 u63 63) u127 127),Z897,Z897⟩,⟨Z1743,Z6140,Z1743,Z1743⟩,⟨Z2674,(R Z7049 u108 108),Z2674,Z2674⟩⟩,⟨⟨Z443,Z4895,Z443,Z443⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5683 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1893,(R Z6330 u104 104),Z1893,Z1893⟩,⟨(R u121 Z2963 121),(R (R Z7787 u104 104) u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z586,(R (R Z5055 u63 63) u127 127),Z586,Z586⟩,⟨(R u121 Z1270 121),(R Z5783 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6512,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4274,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z779,(R (R Z5381 u63 63) u127 127),Z779,Z779⟩,⟨(R u91 Z1591 91),(R Z6012 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6746 u116 116),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩⟩,⟨⟨(R u7 Z314 7),Z4793,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R Z5597 u63 63) u127 127),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1762,Z6182,Z1762,Z1762⟩,⟨(R u126 Z2818 126),(R (R Z7255 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z479,(R Z4948 u117 117),Z479,Z479⟩,⟨(R u7 Z1141 7),Z5699,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,Z6368,Z1931,Z1931⟩,⟨(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R Z7845 u104 104) u108 108),(R (R (R Z3121 u108 108) u116 116) u123 123),(R (R (R Z3121 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z621,Z5242,Z621,Z621⟩,⟨Z1338,(R Z5832 u117 117),Z1338,Z1338⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6552 u28 28) u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4498 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z803,Z5410,Z803,Z803⟩,⟨Z1652,Z6054,Z1652,Z1652⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6859 u108 108),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z335 7),Z4839,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1008 84),(R (R Z5631 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1814,(R Z6228 u116 116),Z1814,Z1814⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7484 u108 108) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4998 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1177,(R Z5734 u117 117),Z1177,Z1177⟩,⟨(R u7 Z1984 7),Z6416,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3315 u127 127)⟩,⟨⟨(R Z651 u69 69),Z5274,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5850,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2255,Z6600,Z2255,Z2255⟩,Z3633⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4646 u63 63) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u65 Z849 65),(R (R Z5531 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6100,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z6891 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4867 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1049,(R (R Z5652 u63 63) u127 127),Z1049,Z1049⟩,⟨Z1834,(R Z6288 u116 116),Z1834,Z1834⟩,⟨(R u57 Z2939 57),(R (R Z7723 u104 104) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,(R Z5032 u117 117),Z551,Z551⟩,⟨(R u84 Z1219 84),Z5763,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2031,(R Z6456 u28 28),Z2031,Z2031⟩,Z3359⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5308 u117 117),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u84 Z1438 84),(R (R Z5867 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6640 u108 108),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45889 ok45889)
