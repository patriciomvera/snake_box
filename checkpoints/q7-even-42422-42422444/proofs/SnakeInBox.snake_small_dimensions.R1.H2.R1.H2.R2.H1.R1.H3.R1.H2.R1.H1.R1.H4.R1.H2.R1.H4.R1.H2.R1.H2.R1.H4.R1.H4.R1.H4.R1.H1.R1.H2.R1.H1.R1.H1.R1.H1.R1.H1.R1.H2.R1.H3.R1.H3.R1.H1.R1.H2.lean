import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s35585 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 810740301231980584) (lf 155653) (lf 155653)) (node (lf 95119098552453) (lf 837761896781660200) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101532535098593296452) (lf 9150593979034708475980) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 132507124957360) (lf 7969786148149640167432) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 9887652997286160605188) (lf 102265856147496) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 4094042157) (lf 105564659859500) (lf 4094042157) (lf 4094042157)) (node (lf 14430150867) (lf 1130494775062216712) (lf 14430150867) (lf 14430150867)) (node (lf 210014640652350) (lf 8560172032700990390284) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161207443) (lf 16107700336) (lf 14161207443) (lf 14161207443)) (node (lf 3959840787) (lf 7896161325630509187124) (lf 3959840787) (lf 3959840787)) (node (lf 136354476007636) (lf 1130494776270176282) (lf 136354476007636) (lf 136354476007636)) (node (lf 3522869) (lf 8191327234213792120864) (lf 3522869) (lf 3522869))) (node (node (lf 88521223348365) (lf 810733701947621404) (lf 88521223348365) (lf 88521223348365)) (node (lf 4094009373) (lf 1116992771199893558) (lf 4094009373) (lf 4094009373)) (node (lf 16040927399) (lf 138001997496390) (lf 16040927399) (lf 16040927399)) (node (lf 3457393) (lf 127550328799294) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1335443) (lf 918836583665713159) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 954855486019764264) (lf 11745435815) (lf 11745435815)) (node (lf 1679437) (lf 1080980466318475348) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 8781532959386884407304) (lf 2023603) (lf 2023603))) (node (node (lf 385055) (lf 116559775957036) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 963864885371519020) (lf 1433647) (lf 1433647)) (node (lf 121510599237781) (lf 1130485979237498892) (lf 121510599237781) (lf 121510599237781)) (node (lf 3260681) (lf 891794095449096212) (lf 3260681) (lf 3260681))) (node (node (lf 810733704834072708) (lf 136353669906516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557072917) (lf 1008905279289163828) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 1130512368859136032) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 8191264186018032074788) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 918839887569453084) (lf 4228112407) (lf 4228112407)) (node (lf 13624713411) (lf 8265105217603160948794) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365385072806) (lf 1130534363252768862) (lf 1108016365385072806) (lf 1108016365385072806)) (node (lf 3375485) (lf 8560289158177139441734) (lf 3375485) (lf 3375485)))) (node (node (node (lf 11074084997) (lf 1117004867103031372) (lf 11074084997) (lf 11074084997)) (node (lf 2751766537) (lf 9150666016837537234984) (lf 2751766537) (lf 2751766537)) (node (lf 1062970472097415308) (lf 123152416637018) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147479) (lf 8781695088973470040072) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695903) (lf 12080414772) (lf 1695903) (lf 1695903)) (node (lf 62125695672361) (lf 9150666019036560490540) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441748167) (lf 1130531059214909452) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227927) (lf 8560036930209727168534) (lf 3227927) (lf 3227927))) (node (node (lf 963857191810515078) (lf 868452) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 100617327796375) (lf 918839889314283574) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843297) (lf 1130500274633703462) (lf 1843297) (lf 1843297)) (node (lf 3539285) (lf 8560172046994641551398) (lf 3539285) (lf 3539285))) (node (node (lf 106113677893777) (lf 1116978477548650524) (lf 106113677893777) (lf 106113677893777)) (node (lf 116561924366530) (lf 1117004870659801164) (lf 116561924366530) (lf 116561924366530)) (node (lf 61030076801099) (lf 6493929528659879837704) (lf 61030076801099) (lf 61030076801099)) (lf 10470121500))) (node (node (node (lf 1122313) (lf 94568469331996) (lf 1122313) (lf 1122313)) (node (lf 128104984289417) (lf 8264961094718503436332) (lf 128104984289417) (lf 128104984289417)) (node (lf 16040714439) (lf 137997837049864) (lf 16040714439) (lf 16040714439)) (node (lf 136905708437736) (lf 7231799293808627335180) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11879456909) (lf 112162668904506) (lf 11879456909) (lf 11879456909)) (node (lf 106114751733905) (lf 918839889180065844) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510288983) (lf 1130488178931875862) (lf 6510288983) (lf 6510288983)) (node (lf 3227943) (lf 972859988790345750) (lf 3227943) (lf 3227943))) (node (node (lf 837756402579759242) (lf 864785696924467228) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 4228358203) (lf 954863183674900534) (lf 4228358203) (lf 4228358203)) (node (lf 7181475939) (lf 138001863180350) (lf 7181475939) (lf 7181475939)) (node (lf 3514795) (lf 7969885249331675054128) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 6715425583125804515368) (lf 11208532131) (lf 11208532131)) (node (lf 5973352519) (lf 123158188032096) (lf 5973352519) (lf 5973352519)) (node (lf 16175194319) (lf 8191093033839028895752) (lf 16175194319) (lf 16175194319)) (lf 14228217940)))) (node (node (node (node (lf 9518817198302440767492) (lf 1116987274916986924) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 774711505958748292) (lf 105564391292968) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979623499) (lf 1117004865827848268) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 891787497708175368) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 117659019165736) (lf 112710479093893) (lf 112710479093893)) (node (lf 4094009357) (lf 918828888023990316) (lf 4094009357) (lf 4094009357)) (node (lf 14430134419) (lf 1130512367248523272) (lf 14430134419) (lf 14430134419)) (node (lf 3227907) (lf 8191029990041315360788) (lf 3227907) (lf 3227907))) (node (node (lf 46732801122323) (lf 13690945612) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 954862084163272756) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224275530) (lf 1130512368456482842) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391803) (lf 7453232293481722200100) (lf 3391803) (lf 3391803))) (node (node (lf 990879889489084564) (lf 7822239228152575868956) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4228341791) (lf 954868686601748538) (lf 4228341791) (lf 4228341791)) (node (lf 16040878279) (lf 1130534361642156102) (lf 16040878279) (lf 16040878279)) (node (lf 3391859) (lf 1071975465952673854) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1089541) (lf 1008908577555300359) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 963862685274521640) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388872717) (lf 1008923970718351446) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859795) (lf 8560181037701221892104) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 11543543852) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 94565114265644) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 1130493675819008012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 1044916484390387732) (lf 3244301) (lf 3244301))) (node (node (lf 7822230220957683957892) (lf 14362165334) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134152566751396) (lf 98963160858676) (lf 134152566751396) (lf 134152566751396)) (node (lf 6376087639) (lf 1130531060557086752) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 792724799251415078) (lf 3457353) (lf 3457353))) (node (node (lf 10805829783) (lf 1008911880117026844) (lf 10805829783) (lf 10805829783)) (node (lf 14161600707) (lf 1008908578226700346) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227497) (lf 6124949611188743929864) (lf 62129454227497) (lf 62129454227497)) (node (lf 3473789) (lf 1044953867785797712) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221601413) (lf 123154631229530) (lf 13221601413) (lf 13221601413)) (node (lf 7046832169) (lf 7527082324569524437036) (lf 7046832169) (lf 7046832169)) (node (lf 6376005711) (lf 131948912394330) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 6051198665889813790732) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 102266795671606) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795126800) (lf 7896026217641687826484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804250415303) (lf 1130488178797658132) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195163) (lf 972859988790198294) (lf 3195163) (lf 3195163))) (node (node (lf 32437539397651) (lf 16643981418) (lf 32437539397651) (lf 32437539397651)) (node (lf 135252212596886) (lf 105565330898998) (lf 135252212596886) (lf 135252212596886)) (node (lf 1585320401457315920) (lf 1130514568285077542) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391835) (lf 972868784883367974) (lf 3391835) (lf 3391835))) (node (node (lf 1008894837821505680) (lf 1080949679992897564) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 116561924366468) (lf 116561118314580) (lf 116561924366468) (lf 116561924366468)) (node (lf 16175177933) (lf 675614716265152520) (lf 16175177933) (lf 16175177933)) (lf 11543863340))) (node (node (node (lf 756683911430455428) (lf 12886179868) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1044931881915957384) (lf 864793394579718188) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 62128917192783) (lf 138000521404464) (lf 62128917192783) (lf 62128917192783)) (node (lf 2056379) (lf 693631312589963276) (lf 2056379) (lf 2056379))) (node (node (lf 1204243) (lf 123157785346106) (lf 1204243) (lf 1204243)) (node (lf 7084346957107568115856) (lf 1008911881727639604) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 66526963769429) (lf 1130500273559961622) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244331) (lf 8560262110191096102934) (lf 3244331) (lf 3244331))) (node (node (lf 18143888236565) (lf 774704904525938716) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576115739) (lf 8265105215404137693238) (lf 34638576115739) (lf 34638576115739)) (node (lf 57731139264581) (lf 16844980286) (lf 57731139264581) (lf 57731139264581)) (node (lf 3457381) (lf 107757508788286) (lf 3457381) (lf 3457381))) (node (node (lf 15235080355) (lf 7822230227550390878248) (lf 15235080355) (lf 15235080355)) (node (lf 5973270537) (lf 131954281152612) (lf 5973270537) (lf 5973270537)) (node (lf 62129856716849) (lf 747672309095251976) (lf 62129856716849) (lf 62129856716849)) (lf 1138778)))) (node (node (node (node (lf 1335429) (lf 98965375451188) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 1080969474960392232) (lf 1368103) (lf 1368103)) (node (lf 12175328513094859710530) (lf 9150548947436481200212) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 2023669) (lf 1044909887320473608) (lf 2023669) (lf 2023669))) (node (node (lf 7526974222789667537028) (lf 11275157544) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130304007577765) (lf 7896161321232462676012) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 1130522262853320712) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 7305649324896429572116) (lf 3318163) (lf 3318163))) (node (node (lf 10182981059645083369476) (lf 131955086458956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824099) (lf 8265105214304626065460) (lf 12550824099) (lf 12550824099)) (node (lf 12765570287405265141786) (lf 1130525562596212762) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244351) (lf 7231916400593078714404) (lf 3244351) (lf 3244351))) (node (node (lf 1302559) (lf 864793393505976348) (lf 1302559) (lf 1302559)) (node (lf 1581216) (lf 105565599334458) (lf 1581216) (lf 1581216)) (node (lf 16577847463) (lf 1130531063375659082) (lf 16577847463) (lf 16577847463)) (node (lf 3375481) (lf 8560181070686570725444) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630585349) (lf 102263910383674) (lf 4630585349) (lf 4630585349)) (node (lf 3288670247) (lf 92366091010088) (lf 3288670247) (lf 3288670247)) (node (lf 121509793849485) (lf 1117010363385856086) (lf 121509793849485) (lf 121509793849485)) (node (lf 991349) (lf 972852292208951304) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 100067638165556) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1008900881645305900) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 137998105034764) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 6125057705276382412822) (lf 3244303) (lf 3244303))) (node (node (lf 10256777031044682629126) (lf 819290) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499191) (lf 1116991671688314932) (lf 1499191) (lf 1499191)) (node (lf 123710025162959) (lf 137999715647524) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457357) (lf 972868784883220518) (lf 3457357) (lf 3457357))) (node (node (lf 14966579351) (lf 1116998271174115356) (lf 14966579351) (lf 14966579351)) (node (lf 8338874188302428700867) (lf 9150666026733141884986) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8121098345) (lf 630578719991365640) (lf 8121098345) (lf 8121098345)) (lf 3383707))) (node (node (node (lf 73735) (lf 136348770959450) (lf 73735) (lf 73735)) (node (lf 92919941079177) (lf 810742497637990444) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731147) (lf 1117015860944076896) (lf 7449731147) (lf 7449731147)) (node (lf 2023639) (lf 7231790286609372577804) (lf 2023639) (lf 2023639))) (node (node (lf 2214731785) (lf 117659958689846) (lf 2214731785) (lf 2214731785)) (node (lf 106114751783081) (lf 819754095341912116) (lf 106114751783081) (lf 106114751783081)) (node (lf 9076798002144061571270) (lf 1130500273425743892) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3490077) (lf 7305793441184017317910) (lf 3490077) (lf 3490077))) (node (node (lf 10404224882845128286226) (lf 6862945485923151052828) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 3691421737) (lf 7822338321638029361206) (lf 3691421737) (lf 3691421737)) (node (lf 123710025179297) (lf 1130534359494672422) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211615) (lf 8560262118987189125158) (lf 3211615) (lf 3211615))) (node (node (lf 1335331) (lf 864785697729773608) (lf 1335331) (lf 1335331)) (node (lf 13893165251) (lf 1008923977160851542) (lf 13893165251) (lf 13893165251)) (node (lf 1957999) (lf 6051225685288554807304) (lf 1957999) (lf 1957999)) (lf 12214951990))) (node (node (node (lf 92368641532038) (lf 123155772080156) (lf 92368641532038) (lf 92368641532038)) (node (lf 7181131821) (lf 837764095804915756) (lf 7181131821) (lf 7181131821)) (node (lf 7584096337) (lf 138003608412254) (lf 7584096337) (lf 7584096337)) (node (lf 2056413) (lf 7969732107153134878732) (lf 2056413) (lf 2056413))) (node (node (lf 3422773267) (lf 136351925076026) (lf 3422773267) (lf 3422773267)) (node (lf 8855301943827497287824) (lf 1116998272784728116) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 136903762043093) (lf 1130514567211335702) (lf 136903762043093) (lf 136903762043093)) (node (lf 3178801) (lf 999883785980330010) (lf 3178801) (lf 3178801))) (node (node (lf 33537051025429) (lf 6715425576528734748700) (lf 33537051025429) (lf 33537051025429)) (node (lf 16778748082) (lf 100062672404534) (lf 16778748082) (lf 16778748082)) (node (lf 13134604255219359170596) (lf 138004682096702) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3441003) (lf 108857020432446) (lf 3441003) (lf 3441003))) (node (node (lf 55528357437477) (lf 810740298614734888) (lf 55528357437477) (lf 55528357437477)) (node (lf 5436383241) (lf 1117024661869101168) (lf 5436383241) (lf 5436383241)) (node (lf 1657386792259289136) (lf 747672310303211528) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 819207)))) (node (node (node (node (lf 1597575) (lf 837769595577647158) (lf 1597575) (lf 1597575)) (node (lf 10846892702916925472774) (lf 918826689671823400) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 927853687049044106) (lf 1117009263874228308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007219) (lf 882780299124572168) (lf 2007219) (lf 2007219))) (node (node (lf 139271) (lf 100067101294636) (lf 139271) (lf 139271)) (node (lf 129754184655012) (lf 8855392013067104190508) (lf 129754184655012) (lf 129754184655012)) (node (lf 12544308436063486509076) (lf 1130534357481406472) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3383707) (lf 7453367392674450538516) (lf 3383707) (lf 3383707))) (node (node (lf 99516339626117) (lf 123159530176596) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187605) (lf 98962758123572) (lf 3557187605) (lf 3557187605)) (node (lf 14832804045) (lf 1130494776672829472) (lf 14832804045) (lf 14832804045)) (node (lf 3547567) (lf 8560081973902582349860) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 8264979100320919928860) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 918836584605384762) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365787955366) (lf 138004279394384) (lf 1108016365787955366) (lf 1108016365787955366)) (node (lf 3473785) (lf 972886377069412422) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483200005) (lf 954875280248963148) (lf 2483200005) (lf 2483200005)) (node (lf 7046766631) (lf 8855446054063609479208) (lf 7046766631) (lf 7046766631)) (node (lf 990904631520952460) (lf 117654858530902) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 8191327221019652587528) (lf 2040053) (lf 2040053))) (node (node (lf 1302663) (lf 116560312827956) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 1080958476085919788) (lf 16040468655) (lf 16040468655)) (node (lf 65427317907527) (lf 137998105182220) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195157) (lf 6494001593950499291158) (lf 3195157) (lf 3195157))) (node (node (lf 100615985488019) (lf 15033204832) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691307031) (lf 7896044233139708969014) (lf 3691307031) (lf 3691307031)) (node (lf 123160269340830) (lf 137999715794980) (lf 123160269340830) (lf 123160269340830)) (node (lf 3391829) (lf 7305793449980110340134) (lf 3391829) (lf 3391829))) (node (node (lf 10625756950164884652048) (lf 8855355975473992138780) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6778691653) (lf 1008918479602712652) (lf 6778691653) (lf 6778691653)) (node (lf 16175145129) (lf 7305577260705321746440) (lf 16175145129) (lf 16175145129)) (lf 3506559))) (node (node (node (lf 1122439) (lf 136348770959460) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 864791195556429868) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893198023) (lf 131948912394340) (lf 13893198023) (lf 13893198023)) (node (lf 8121147481) (lf 7969660049559096819724) (lf 8121147481) (lf 8121147481))) (node (node (lf 5436088337) (lf 12214681654) (lf 5436088337) (lf 5436088337)) (node (lf 132503030833321) (lf 8264979113515059462196) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777753) (lf 1130514567077117972) (lf 1777753) (lf 1777753)) (node (lf 3244321) (lf 8560172038198548529174) (lf 3244321) (lf 3244321))) (node (node (lf 102815008792731) (lf 9150341751067296202780) (lf 102815008792731) (lf 102815008792731)) (node (lf 171527438237736) (lf 7896161326730020814902) (lf 171527438237736) (lf 171527438237736)) (node (lf 123709958095008) (lf 138000521101360) (lf 123709958095008) (lf 123709958095008)) (node (lf 3408225) (lf 972874282441359408) (lf 3408225) (lf 3408225))) (node (node (lf 3422871587) (lf 8264916056523206393896) (lf 3422871587) (lf 3422871587)) (node (lf 5436399685) (lf 123158187999322) (lf 5436399685) (lf 5436399685)) (node (lf 7584211023) (lf 7231862342004387381256) (lf 7584211023) (lf 7584211023)) (lf 1573003))) (node (node (node (lf 1663115) (lf 136349911810076) (lf 1663115) (lf 1663115)) (node (lf 1342130966965370924) (lf 963875884916981804) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5839167571) (lf 1130488177992351752) (lf 5839167571) (lf 5839167571)) (node (lf 7986864191) (lf 792710505600253964) (lf 7986864191) (lf 7986864191))) (node (node (lf 12013707411) (lf 1572954) (lf 12013707411) (lf 12013707411)) (node (lf 3959857203) (lf 918833286741590068) (lf 3959857203) (lf 3959857203)) (node (lf 123159866687700) (lf 1130531059885998102) (lf 123159866687700) (lf 123159866687700)) (node (lf 3309873) (lf 972862187813601306) (lf 3309873) (lf 3309873))) (node (node (lf 10478020867438799912972) (lf 7822230220953321111580) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4094124077) (lf 1008906379203444790) (lf 4094124077) (lf 4094124077)) (node (lf 15638225095) (lf 1130522266879852612) (lf 15638225095) (lf 15638225095)) (node (lf 3285391) (lf 972888576092618814) (lf 3285391) (lf 3285391))) (node (node (lf 95119098552483) (lf 864793394311282728) (lf 95119098552483) (lf 95119098552483)) (node (lf 7047159889) (lf 8265105227498765598796) (lf 7047159889) (lf 7047159889)) (node (lf 132507057856689) (lf 8781397851398063046664) (lf 132507057856689) (lf 132507057856689)) (lf 16107233392))))) (node (node (node (node (node (lf 286739) (lf 92368305684520) (lf 286739) (lf 286739)) (node (lf 99517145063557) (lf 8855274917277769089064) (lf 99517145063557) (lf 99517145063557)) (node (lf 12101532535098593280008) (lf 112157300392012) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 132506990739632) (lf 8191147077034557440008) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 9887797112474236461060) (lf 12886278184) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 3288702989) (lf 1080969475228827692) (lf 3288702989) (lf 3288702989)) (node (lf 14295916739) (lf 1130500272620437512) (lf 14295916739) (lf 14295916739)) (node (lf 210014640521278) (lf 891789697402585100) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 12013756563) (lf 16644571256) (lf 12013756563) (lf 12013756563)) (node (lf 12282405043) (lf 954862083089530932) (lf 12282405043) (lf 12282405043)) (node (lf 52232909905995) (lf 1130500273828397082) (lf 52232909905995) (lf 52232909905995)) (node (lf 3408183) (lf 6494001601647080685604) (lf 3408183) (lf 3408183))) (node (node (lf 121506840682645) (lf 8855247889082935050268) (lf 121506840682645) (lf 121506840682645)) (node (lf 11658617006051033448476) (lf 1080963973644107830) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 16577798343) (lf 1130522267014070342) (lf 16577798343) (lf 16577798343)) (node (lf 3482023) (lf 130849266335806) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 918836587893719098) (lf 1597587) (lf 1597587)) (node (lf 12282306727) (lf 954855486690852904) (lf 12282306727) (lf 12282306727)) (node (lf 44535388921925) (lf 1117009263874310228) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056419) (lf 891787498379329544) (lf 2056419) (lf 2056419))) (node (node (lf 647199) (lf 117659287601196) (lf 647199) (lf 647199)) (node (lf 401455) (lf 9150548925446248644652) (lf 401455) (lf 401455)) (node (lf 119311307415701) (lf 1130488178260787212) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 8191246162823429537812) (lf 3293449) (lf 3293449))) (node (node (lf 954848892909928580) (lf 14362034262) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 33538661720085) (lf 1008905279691817012) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332690034775) (lf 1130514567882424352) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342663) (lf 999889283538616356) (lf 3342663) (lf 3342663))) (node (node (lf 6375596055) (lf 954868684588482588) (lf 6375596055) (lf 6375596055)) (node (lf 14161584323) (lf 1008908577555562554) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 1130534363923857512) (lf 1908841) (lf 1908841)) (node (lf 3391869) (lf 972888576092667978) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221568645) (lf 116557293060180) (lf 13221568645) (lf 13221568645)) (node (lf 7046766629) (lf 6715425585324827770924) (lf 7046766629) (lf 7046766629)) (node (lf 1695823) (lf 1117015860944044122) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 5534689831825006821388) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695919) (lf 12080463924) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 6863008549512073887796) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 1130534357749841932) (lf 119311441748119) (lf 119311441748119)) (node (lf 3277079) (lf 8781397859094644441110) (lf 3277079) (lf 3277079))) (node (node (lf 963870385950048390) (lf 16107044964) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968320663) (lf 954868686333313078) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690018385) (lf 137999849865254) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424599) (lf 891803991053746214) (lf 3424599) (lf 3424599))) (node (node (lf 123708011454621) (lf 1008892085149630492) (lf 123708011454621) (lf 123708011454621)) (node (lf 954875284410613892) (lf 963886881375436884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960523) (lf 675614715057192968) (lf 7449960523) (lf 7449960523)) (lf 11275395112))) (node (node (node (lf 2751602697) (lf 98966515908636) (lf 2751602697) (lf 2751602697)) (node (lf 792726454291169416) (lf 819749697295401004) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 137998105485324) (lf 16040845519) (lf 16040845519)) (node (lf 136905708437720) (lf 7453160222693544607756) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607913) (lf 954868686199095348) (lf 132504104607913) (lf 132504104607913)) (node (lf 66526963769431) (lf 1130491477466808342) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 999881586957221910) (lf 3260711) (lf 3260711))) (node (node (lf 837755303000948874) (lf 7822194192156302082076) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 34638710399003) (lf 8855392018564662329398) (lf 34638710399003) (lf 34638710399003)) (node (lf 7181459491) (lf 138001997414462) (lf 7181459491) (lf 7181459491)) (node (lf 3375461) (lf 972874282441506864) (lf 3375461) (lf 3375461))) (node (node (lf 12013838499) (lf 6862999535715749363752) (lf 12013838499) (lf 12013838499)) (node (lf 7047094343) (lf 123158188081248) (lf 7047094343) (lf 7047094343)) (node (lf 131957436039342) (lf 8560027915313891016712) (lf 131957436039342) (lf 131957436039342)) (lf 14362402902)))) (node (node (node (node (lf 1106053) (lf 105565196288007) (lf 1106053) (lf 1106053)) (node (lf 810740302977712260) (lf 1008911880922333224) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979639883) (lf 9150666036628746534988) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 74772159905800) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 11275026472) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538124849165) (lf 8265060173910305767468) (lf 33538124849165) (lf 33538124849165)) (node (lf 963886882651390098) (lf 1130514566271811592) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3252619) (lf 693635710636474388) (lf 3252619) (lf 3252619))) (node (node (lf 46732801187861) (lf 123158993305676) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550856883) (lf 8855392017465150701620) (lf 12550856883) (lf 12550856883)) (node (lf 1558297154224275482) (lf 1130514567479771162) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522875) (lf 747687703466000420) (lf 3522875) (lf 3522875))) (node (node (lf 990879889489084556) (lf 8264961085922410414108) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11732412989545260630046) (lf 963875885856505914) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 16040878247) (lf 138002265931850) (lf 16040878247) (lf 16040878247)) (node (lf 3424627) (lf 1071984262045827134) (lf 3424627) (lf 3424627)))) (node (node (node (lf 872488965) (lf 1008908580441292858) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 8855401018067335692328) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920104516) (lf 117654455795798) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1859763) (lf 909801896888844296) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 11543593004) (lf 1187975) (lf 1187975)) (node (lf 385063) (lf 1080958476085837868) (lf 385063) (lf 385063)) (node (lf 9002984002601856041108) (lf 1130494775330652172) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293453) (lf 8191327227616722354196) (lf 3293453) (lf 3293453))) (node (node (lf 954862087519248516) (lf 131955757547606) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134152566751380) (lf 1080962874132430900) (lf 134152566751380) (lf 134152566751380)) (node (lf 6376087631) (lf 1130534359092019232) (lf 6376087631) (lf 6376087631)) (node (lf 3490121) (lf 8560081975002093977638) (lf 3490121) (lf 3490121))) (node (node (lf 14966595743) (lf 105563586068508) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8855446063959214129210) (lf 15235342531) (lf 15235342531)) (node (lf 8121032805) (lf 630578718783406088) (lf 8121032805) (lf 8121032805)) (node (lf 3506557) (lf 1071975465952673872) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11074183301) (lf 7114276871) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 7822230229749414133804) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449747535) (lf 136347495776346) (lf 7449747535) (lf 7449747535)) (node (lf 2040055) (lf 6124985642184786214924) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 12886392886) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914795094032) (lf 819754094268170292) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 119311441649815) (lf 1130491477332590612) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244315) (lf 999881586957074454) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 136355548954736) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107986125593821334) (lf 105565330948150) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401457315872) (lf 137999850012710) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3440987) (lf 999890383050244134) (lf 3440987) (lf 3440987))) (node (node (lf 1008911880453079196) (lf 1116978477548732444) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1630279) (lf 1080980471687282772) (lf 1630279) (lf 1630279)) (node (lf 16175177901) (lf 7969669054559328321544) (lf 16175177901) (lf 16175177901)) (lf 12080701492))) (node (node (node (lf 79174032212100) (lf 116558702215196) (lf 79174032212100) (lf 79174032212100)) (node (lf 1044931881915941000) (lf 7527109346167288709164) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 6510223437) (lf 16845283390) (lf 6510223437) (lf 6510223437)) (node (lf 958525) (lf 720652910354235404) (lf 958525) (lf 958525))) (node (node (lf 1543675923) (lf 12483067962) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827497320616) (lf 105565196681268) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8120901717) (lf 137998776123414) (lf 8120901717) (lf 8120901717)) (node (lf 3260715) (lf 720660606935629850) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236557) (lf 774704904928591900) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341787) (lf 963870382527004726) (lf 4228341787) (lf 4228341787)) (node (lf 55531981545509) (lf 138003205521470) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506533) (lf 972885277557686334) (lf 3506533) (lf 3506533))) (node (node (lf 1351717) (lf 7896017203845363302440) (lf 1351717) (lf 1351717)) (node (lf 7047012361) (lf 136352327729252) (lf 7047012361) (lf 7047012361)) (node (lf 62129454063665) (lf 7231871349203642138632) (lf 62129454063665) (lf 62129454063665)) (lf 15033171975)))) (node (node (node (node (lf 1597573) (lf 1080962875944468532) (lf 1597573) (lf 1597573)) (node (lf 30239321546787) (lf 1116998271979421736) (lf 30239321546787) (lf 30239321546787)) (node (lf 12175328519692063703115) (lf 1008922871206723668) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 2056437) (lf 1071931485487349768) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 131952670539816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 954857685043019820) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486623812) (lf 1130525561388253192) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3416479) (lf 8560036929110215540756) (lf 3416479) (lf 3416479))) (node (node (lf 99516339626131) (lf 136353133035596) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 8855401024664405458996) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 1130531060154433562) (lf 15101305045) (lf 15101305045)) (node (lf 3277119) (lf 7453277329477995986980) (lf 3277119) (lf 3277119))) (node (node (lf 2214846491) (lf 7527109337371195686940) (lf 2214846491) (lf 2214846491)) (node (lf 12953452704) (lf 105565599383610) (lf 12953452704) (lf 12953452704)) (node (lf 16040648871) (lf 1130534361910591562) (lf 16040648871) (lf 16040648871)) (node (lf 3408249) (lf 972885277557784644) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1409392645) (lf 1116994971498381370) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1116985074618417192) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886871693) (lf 1008923971389489238) (lf 130305886871693) (lf 130305886871693)) (node (lf 958565) (lf 999873890375827464) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 102266661453876) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 8855446056262632734764) (lf 7449468967) (lf 7449468967)) (node (lf 48934106488855) (lf 1130511268005314572) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 738672806421889046) (lf 3260687) (lf 3260687))) (node (node (lf 10256777044238822162438) (lf 868442) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3691405335) (lf 9150666023434607001652) (lf 3691405335) (lf 3691405335)) (node (lf 123710025162911) (lf 1130511269615927332) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490125) (lf 999890383050096678) (lf 3490125) (lf 3490125))) (node (node (lf 999887088878043286) (lf 918820091930968092) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1613893) (lf 954875284074168396) (lf 1613893) (lf 1613893)) (node (lf 7584161833) (lf 7969624018563054534664) (lf 7584161833) (lf 7584161833)) (lf 3408255))) (node (node (node (lf 188423) (lf 123154631262304) (lf 188423) (lf 188423)) (node (lf 128104447402149) (lf 810742498040643628) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 1080987063388291168) (lf 6375989319) (lf 6375989319)) (node (lf 2023607) (lf 7305577262904345001996) (lf 2023607) (lf 2023607))) (node (node (lf 3288473609) (lf 12214550582) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607919) (lf 8855256909476329340980) (lf 132504104607919) (lf 132504104607919)) (node (lf 9076798002144061571222) (lf 137998641905684) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3522845) (lf 7453367393773962166294) (lf 3522845) (lf 3522845))) (node (node (lf 10404368998033204142098) (lf 7527028272577902870556) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8120623157) (lf 918834385582129206) (lf 8120623157) (lf 8120623157)) (node (lf 123709890961569) (lf 138000520953904) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277151) (lf 8560289140584953397286) (lf 3277151) (lf 3277151))) (node (node (lf 2617548835) (lf 7822194198753371848744) (lf 2617548835) (lf 2617548835)) (node (lf 14430036163) (lf 117660629893206) (lf 14430036163) (lf 14430036163)) (node (lf 7584211051) (lf 693629114774667272) (lf 7584211051) (lf 7584211051)) (lf 12483354682))) (node (node (node (lf 92368641532036) (lf 10469802012) (lf 92368641532036) (lf 92368641532036)) (node (lf 7181131823) (lf 8855274919476792344620) (lf 7181131823) (lf 7181131823)) (node (lf 6510223377) (lf 1130480481410842632) (lf 6510223377) (lf 6510223377)) (node (lf 1941725) (lf 8191093036038052151308) (lf 1941725) (lf 1941725))) (node (node (lf 5570256915) (lf 13691781196) (lf 5570256915) (lf 5570256915)) (node (lf 8855301943827363070096) (lf 7822338320538517733428) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 136904298930391) (lf 137998776270870) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211569) (lf 1044919782925123610) (lf 3211569) (lf 3211569))) (node (node (lf 18143888187405) (lf 6862999529118679597084) (lf 18143888187405) (lf 18143888187405)) (node (lf 16778748058) (lf 1080963973643976758) (lf 16778748058) (lf 16778748058)) (node (lf 13134604253569890156580) (lf 1130512371275055172) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3457387) (lf 972886377069330494) (lf 3457387) (lf 3457387))) (node (node (lf 55528894308389) (lf 8855247895680004816936) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047159877) (lf 954875277900152908) (lf 7047159877) (lf 7047159877)) (node (lf 132507192107241) (lf 7969741112153366380552) (lf 132507192107241) (lf 132507192107241)) (lf 1106020)))) (node (node (node (node (lf 1204363) (lf 918834388870463542) (lf 1204363) (lf 1204363)) (node (lf 10846928735012546469894) (lf 8855355982071061905448) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 113263389532298) (lf 1008922871475208276) (lf 113263389532298) (lf 113263389532298)) (node (lf 2056439) (lf 7969876220142187741192) (lf 2056439) (lf 2056439))) (node (node (lf 253969) (lf 102266124582956) (lf 253969) (lf 253969)) (node (lf 129754184654988) (lf 9150539918246993887276) (lf 129754184654988) (lf 129754184654988)) (node (lf 119311307530389) (lf 666609718516678668) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 882786896194338836) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 14227898452) (lf 117108525670533) (lf 117108525670533)) (node (lf 33538661834773) (lf 98963160776756) (lf 33538661834773) (lf 33538661834773)) (node (lf 14832803997) (lf 1130500274231050272) (lf 14832803997) (lf 14832803997)) (node (lf 3162439) (lf 882795692287361060) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 837755299309240348) (lf 2080595991) (lf 2080595991)) (node (lf 5570650179) (lf 954865382295502906) (lf 5570650179) (lf 5570650179)) (node (lf 1071984269831225510) (lf 138004682096720) (lf 1071984269831225510) (lf 1071984269831225510)) (node (lf 3506553) (lf 1044943972181082182) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630683653) (lf 112159514902604) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 1080956277062664232) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062962225558880396) (lf 1080981565830103126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 8560262102494514708488) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 117659824472116) (lf 1433735) (lf 1433735)) (node (lf 16040452263) (lf 1116987273641754668) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 1130522263121756172) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 7453232285785140805654) (lf 3227925) (lf 3227925))) (node (node (lf 118209782145171) (lf 15033253984) (lf 118209782145171) (lf 118209782145171)) (node (lf 7986405415) (lf 837769592289312822) (lf 7986405415) (lf 7986405415)) (node (lf 123160269275294) (lf 1130525563267301412) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424597) (lf 882796791798988838) (lf 3424597) (lf 3424597))) (node (node (lf 1297089471455674384) (lf 9150503880653881835548) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 55531042086981) (lf 112163071754316) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712016041) (lf 666607517010395144) (lf 16712016041) (lf 16712016041)) (lf 3539327))) (node (node (node (lf 1237127) (lf 136348770959466) (lf 1237127) (lf 1237127)) (node (lf 97318121808009) (lf 7822239236948668891180) (lf 97318121808009) (lf 97318121808009)) (node (lf 14966972619) (lf 136347495776356) (lf 14966972619) (lf 14966972619)) (node (lf 8121032793) (lf 8191020978444014092300) (lf 8121032793) (lf 8121032793))) (node (node (lf 5436219409) (lf 131953610063926) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 837768493448773684) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 137998642053140) (lf 53332287348821) (lf 53332287348821)) (node (lf 3277089) (lf 891795194960723990) (lf 3277089) (lf 3277089))) (node (node (lf 102814874558611) (lf 6641602571436743295004) (lf 102814874558611) (lf 102814874558611)) (node (lf 1405189058061565992) (lf 954863182601158710) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 123709958062240) (lf 1130525564072607792) (lf 123709958062240) (lf 123709958062240)) (node (lf 3440993) (lf 1044931877553029168) (lf 3440993) (lf 3440993))) (node (node (lf 6644097059) (lf 774711501595705384) (lf 6644097059) (lf 6644097059)) (node (lf 5973270597) (lf 12885721178) (lf 5973270597) (lf 5973270597)) (node (lf 7449960527) (lf 7305649318299359805448) (lf 7449960527) (lf 7449960527)) (lf 13691314252))) (node (node (node (lf 1155085) (lf 94569274638376) (lf 1155085) (lf 1155085)) (node (lf 1342130966965370914) (lf 105564659728428) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6107603027) (lf 1130491476527284232) (lf 6107603027) (lf 6107603027)) (node (lf 7986733119) (lf 7969786150348663422988) (lf 7986733119) (lf 7986733119))) (node (node (lf 14161191059) (lf 15033958496) (lf 14161191059) (lf 14161191059)) (node (lf 3557187603) (lf 918833287144243252) (lf 3557187603) (lf 3557187603)) (node (lf 1117015867454570708) (lf 1130534358420930582) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3391797) (lf 8191327230915257237530) (lf 3391797) (lf 3391797))) (node (node (lf 88521223397525) (lf 810733700873879580) (lf 88521223397525) (lf 88521223397525)) (node (lf 4094124061) (lf 8855446061760190873654) (lf 4094124061) (lf 4094124061)) (node (lf 15638225063) (lf 1130525565414785092) (lf 15638225063) (lf 15638225063)) (node (lf 3375473) (lf 1044946171204288574) (lf 3375473) (lf 3375473))) (node (node (lf 99517145063587) (lf 7822257249148155150376) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973352457) (lf 963882477154910284) (lf 5973352457) (lf 5973352457)) (node (lf 132507124990184) (lf 7231916385199915925512) (lf 132507124990184) (lf 132507124990184)) (lf 16644104312))))) (node (node (node (node (node (lf 548883) (lf 810742494416699399) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 9150422822457658785832) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1080976068271964236) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 8560081958509419560968) (lf 974947) (lf 974947))) (node (node (lf 9887797121270329483268) (lf 112161460944936) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4094009381) (lf 1116998272247857196) (lf 4094009381) (lf 4094009381)) (node (lf 14295916691) (lf 137997836599304) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 1044912086343876620) (lf 3187075) (lf 3187075))) (node (node (lf 14161240211) (lf 116561923440716) (lf 14161240211) (lf 14161240211)) (node (lf 12550840499) (lf 8265096207105371308084) (lf 12550840499) (lf 12550840499)) (node (lf 52232909840411) (lf 137999044558874) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277113) (lf 747687702258040868) (lf 3277113) (lf 3277113))) (node (node (lf 121506572181645) (lf 9150395794262824747036) (lf 121506572181645) (lf 121506572181645)) (node (lf 4228341815) (lf 1116992771199942710) (lf 4228341815) (lf 4228341815)) (node (lf 16577798311) (lf 1130525565549002822) (lf 16577798311) (lf 16577798311)) (node (lf 3506545) (lf 999917870841004094) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597603) (lf 102260621656071) (lf 1597603) (lf 1597603)) (node (lf 6715398561535624495238) (lf 954855487093506088) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535388921869) (lf 1117009263874359380) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056403) (lf 7969885227341442498568) (lf 2056403) (lf 2056403))) (node (node (lf 647215) (lf 11543461932) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 1008900880974168108) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 1130491476795719692) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 909808493958610964) (lf 3178765) (lf 3178765))) (node (node (lf 954862087519248530) (lf 123159664394326) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 93091568025196665124454420) (lf 8855446060660679245876) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510338139) (lf 137999447359520) (lf 6510338139) (lf 6510338139)) (node (lf 3408201) (lf 8560262117887677497380) (lf 3408201) (lf 3408201))) (node (node (lf 6375858207) (lf 963875883843239964) (lf 6375858207) (lf 6375858207)) (node (lf 15235326147) (lf 102261695660090) (lf 15235326147) (lf 15235326147)) (node (lf 66528037642341) (lf 5460866824533992112136) (lf 66528037642341) (lf 66528037642341)) (node (lf 3416479) (lf 8560289160376162697290) (lf 3416479) (lf 3416479)))) (node (node (node (lf 10000375941) (lf 1117009264881107028) (lf 10000375941) (lf 10000375941)) (node (lf 57727112224777) (lf 6862999537914772619308) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465227) (lf 7114358874) (lf 5436465227) (lf 5436465227)) (node (lf 974935) (lf 5682263784414951669772) (lf 974935) (lf 974935))) (node (node (lf 7600842271574581133446) (lf 131953475846196) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11216124826914795126824) (lf 7527091336166825705524) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 122610110881991) (lf 1130485979774369812) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293463) (lf 882787994900611094) (lf 3293463) (lf 3293463))) (node (node (lf 963870386419851398) (lf 16643981412) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 100617260679318) (lf 963875885588070454) (lf 100617260679318) (lf 100617260679318)) (node (lf 53332689952801) (lf 1130511269750145062) (lf 53332689952801) (lf 53332689952801)) (node (lf 3490135) (lf 7969885243834116915238) (lf 3490135) (lf 3490135))) (node (node (lf 123708011454609) (lf 1008892085552283676) (lf 123708011454609) (lf 123708011454609)) (node (lf 112163408068740) (lf 116561118183508) (lf 112163408068740) (lf 112163408068740)) (node (lf 7181459531) (lf 7231799291609604079624) (lf 7181459531) (lf 7181459531)) (lf 11275427880))) (node (node (node (lf 9740061023700435124228) (lf 100066027552796) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044931881915957412) (lf 8855256905078282829868) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1071978770998051014) (lf 137999045009434) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1121531563521933528) (lf 675616915288408076) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11879456905) (lf 117660227125306) (lf 11879456905) (lf 11879456905)) (node (lf 132503030800529) (lf 963875885453852724) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120901719) (lf 1130493676490096662) (lf 8120901719) (lf 8120901719)) (node (lf 3309863) (lf 1044917583902015510) (lf 3309863) (lf 3309863))) (node (node (lf 837756402512576650) (lf 774704903854850076) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4094124059) (lf 9150539923744552026166) (lf 4094124059) (lf 4094124059)) (node (lf 1859779) (lf 138002265882686) (lf 1859779) (lf 1859779)) (node (lf 3391845) (lf 8560262124484747264048) (lf 3391845) (lf 3391845))) (node (node (lf 15235063971) (lf 864790095776350248) (lf 15235063971) (lf 15235063971)) (node (lf 5436399625) (lf 1117015865776078944) (lf 5436399625) (lf 5436399625)) (node (lf 1974385) (lf 8781388844198808289288) (lf 1974385) (lf 1974385)) (lf 14362435670)))) (node (node (node (node (lf 1138821) (lf 918833285130780679) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 105564391374888) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979607107) (lf 963886874530332756) (lf 58829979607107) (lf 58829979607107)) (node (lf 679987) (lf 972852292208803848) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 123156577386536) (lf 112711552966797) (lf 112711552966797)) (node (lf 11068316686594672459788) (lf 918828889097732140) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1744981) (lf 137997836746760) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 720657308400746516) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122309) (lf 13691027532) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388643) (lf 9150539922645040398388) (lf 12282388643) (lf 12282388643)) (node (lf 1558297154224209946) (lf 137999044706330) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309885) (lf 8560036937906308562980) (lf 3309885) (lf 3309885))) (node (node (lf 990878240020267148) (lf 819740901202378780) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953452704) (lf 105565599252538) (lf 12953452704) (lf 12953452704)) (node (lf 15235342503) (lf 1130522267282505802) (lf 15235342503) (lf 15235342503)) (node (lf 3506547) (lf 891820483728162884) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 102261695397895) (lf 1409359877) (lf 1409359877)) (node (lf 22542605918217) (lf 9150548923247225389096) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495237412451287052) (lf 117654858448982) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1728691) (lf 7969903241739952013320) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 131952938975276) (lf 1302673) (lf 1302673)) (node (lf 516143) (lf 1116987273641672748) (lf 516143) (lf 516143)) (node (lf 9003002017000365523092) (lf 792710508083281932) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 693636810148102166) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 136353804124246) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 1116991671688265780) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376087583) (lf 792723702222815268) (lf 6376087583) (lf 6376087583)) (node (lf 3195211) (lf 891803990382592038) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 105563586117660) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 1080966172667314234) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 7231754255613330292744) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539325) (lf 8781695136252470034526) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13221666949) (lf 9329000538) (lf 13221666949) (lf 13221666949)) (node (lf 7046766601) (lf 810742496966901804) (lf 7046766601) (lf 7046766601)) (node (lf 5302214727) (lf 1117024657037197402) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 6493920523659648335884) (lf 16712130775) (lf 16712130775))) (node (node (lf 3288473613) (lf 112162400469046) (lf 3288473613) (lf 3288473613)) (node (lf 97318524526761) (lf 8264961099116549947444) (lf 97318524526761) (lf 97318524526761)) (node (lf 135804250415255) (lf 1103472078591655956) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277083) (lf 1044917583901868054) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 6346436651858344083484) (lf 50031738724379) (lf 50031738724379)) (node (lf 135252212498582) (lf 1080969475899916342) (lf 135252212498582) (lf 135252212498582)) (node (lf 12986944728738332016672) (lf 1130525563401519142) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3473755) (lf 1044926379995037734) (lf 3473755) (lf 3473755))) (node (node (lf 1008911880453079184) (lf 6641602578033813061672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12027664488512300269574) (lf 1117009268706312276) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906480301) (lf 8191029983444245594120) (lf 15906480301) (lf 15906480301)) (lf 12080734260))) (node (node (node (lf 756683911430455428) (lf 117658213859356) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3959808045) (lf 837764094731173932) (lf 3959808045) (lf 3959808045)) (node (lf 7583965261) (lf 138001997799494) (lf 7583965261) (lf 7583965261)) (node (lf 25502318652) (lf 7231862344203410636812) (lf 25502318652) (lf 25502318652))) (node (node (lf 1812111379) (lf 12483117114) (lf 1812111379) (lf 1812111379)) (node (lf 8855234388183685070992) (lf 105565196730420) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8120967257) (lf 1130511268676403222) (lf 8120967257) (lf 8120967257)) (node (lf 3375405) (lf 6493992588950267789338) (lf 3375405) (lf 3375405))) (node (node (lf 33537319477275) (lf 8855211860285916020764) (lf 33537319477275) (lf 33537319477275)) (node (lf 3959840795) (lf 1008906378532306998) (lf 3959840795) (lf 3959840795)) (node (lf 57731139018789) (lf 138003608223806) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359083) (lf 999906875724562494) (lf 3359083) (lf 3359083))) (node (node (lf 55528088969251) (lf 810740297943646248) (lf 55528088969251) (lf 55528088969251)) (node (lf 5973352517) (lf 131954281152618) (lf 5973352517) (lf 5973352517)) (node (lf 1657386792662138960) (lf 7305658325498614562824) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 15033491552)))) (node (node (node (node (lf 1204359) (lf 1116991672695062580) (lf 1204359) (lf 1204359)) (node (lf 30239724216359) (lf 7822338313941447966760) (lf 30239724216359) (lf 30239724216359)) (node (lf 12175328519692063694914) (lf 116555346821204) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 2007267) (lf 7305793433487435923464) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980976582794) (lf 136350717116456) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 954857685714108460) (lf 130303739076749) (lf 130303739076749)) (node (lf 12544308436063486623764) (lf 1044909888193232904) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3482023) (lf 882786895388983316) (lf 3482023) (lf 3482023))) (node (node (lf 117108525670547) (lf 117661971955796) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 9150548929844295155764) (lf 1482805) (lf 1482805)) (node (lf 15101305037) (lf 1130534358689366042) (lf 15101305037) (lf 15101305037)) (node (lf 3309887) (lf 7969786163542802956324) (lf 3309887) (lf 3309887))) (node (node (lf 2214846487) (lf 7822257242551085383708) (lf 2214846487) (lf 2214846487)) (node (lf 12953452704) (lf 1080969476168351802) (lf 12953452704) (lf 12953452704)) (node (lf 16577519783) (lf 138003205521488) (lf 16577519783) (lf 16577519783)) (node (lf 3424633) (lf 1044942872669454404) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483134469) (lf 12885721095) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128487) (lf 1008898682219397160) (lf 57727649128487) (lf 57727649128487)) (node (lf 130305886822541) (lf 8855446079352376918102) (lf 130305886822541) (lf 130305886822541)) (node (lf 958549) (lf 1044909887320621064) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 12886376500) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 9150593961442522431532) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 1130512367516958732) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293455) (lf 7231862349700968775702) (lf 3293455) (lf 3293455))) (node (node (lf 10256777044239291965446) (lf 16107044954) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228309031) (lf 864793395250806838) (lf 4228309031) (lf 4228309031)) (node (lf 123160269340878) (lf 1130512369127571492) (lf 123160269340878) (lf 123160269340878)) (node (lf 3178833) (lf 1044926379994890278) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 918820092602056732) (lf 1318945) (lf 1318945)) (node (lf 5704884293) (lf 963882483328925772) (lf 5704884293) (lf 5704884293)) (node (lf 8121032745) (lf 8559919828922833928200) (lf 8121032745) (lf 8121032745)) (lf 3441023))) (node (node (node (lf 319495) (lf 1117015862219309152) (lf 319495) (lf 319495)) (node (lf 97318121824393) (lf 8855247897879028072492) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 1117015860944126048) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 7453151215494289850380) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (node (lf 106114751766697) (lf 9150404814656219037748) (lf 106114751766697) (lf 106114751766697)) (node (lf 9076770979996205891734) (lf 1130511268542185492) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178785) (lf 882787995705966614) (lf 3178785) (lf 3178785))) (node (node (lf 10404369013426501156891) (lf 7822176177757792567324) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120623145) (lf 8265060179407863906358) (lf 8120623145) (lf 8120623145)) (node (lf 123709958095064) (lf 1130512369932877872) (lf 123709958095064) (lf 123709958095064)) (node (lf 3318163) (lf 8781695105466144456742) (lf 3318163) (lf 3318163))) (node (node (lf 303139) (lf 7895981175048344272936) (lf 303139) (lf 303139)) (node (lf 14430101703) (lf 117660629942358) (lf 14430101703) (lf 14430101703)) (node (lf 62129856929871) (lf 7969687068957837836296) (lf 62129856929871) (lf 62129856929871)) (lf 12483387450))) (node (node (node (lf 1155211) (lf 10469851164) (lf 1155211) (lf 1155211)) (node (lf 1342104577880981538) (lf 918839888643194924) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 101553901350691461298487312) (lf 1130484879457419272) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 137455329968348) (lf 8560027917512914272268) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10134659219) (lf 14228652116) (lf 10134659219) (lf 10134659219)) (node (lf 1466419) (lf 918833286070501428) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 1130522263792844822) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244337) (lf 8560172040397571784730) (lf 3244337) (lf 3244337))) (node (node (lf 10478020867438799962132) (lf 864790094971043868) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 137451504287898) (lf 1116992771199811638) (lf 137451504287898) (lf 137451504287898)) (node (lf 13134604255219358924836) (lf 1130514570298343492) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3506539) (lf 999907975236206654) (lf 3506539) (lf 3506539))) (node (node (lf 55528088969221) (lf 7527091329569755938856) (lf 55528088969221) (lf 55528088969221)) (node (lf 5973254153) (lf 9150539935839179931724) (lf 5973254153) (lf 5973254153)) (node (lf 132507192107185) (lf 8191102041038283653128) (lf 132507192107185) (lf 132507192107185)) (lf 1138788)))) (node (node (node (node (lf 1335435) (lf 963870384875814966) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 9150503887250951602216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112163810721930) (lf 1008922871877861460) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023651) (lf 8191237149027105013768) (lf 2023651) (lf 2023651))) (node (node (lf 385041) (lf 12886310956) (lf 385041) (lf 385041)) (node (lf 129753983254668) (lf 963864884297777196) (lf 129753983254668) (lf 129753983254668)) (node (lf 121510330785941) (lf 1103463281961631756) (lf 121510330785941) (lf 121510330785941)) (node (lf 3211529) (lf 8191237155624174780436) (lf 3211529) (lf 3211529))) (node (node (lf 117110136348821) (lf 14227947604) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074917) (lf 1080962874132348980) (lf 4094074917) (lf 4094074917)) (node (lf 14832738461) (lf 137999447212064) (lf 14832738461) (lf 14832738461)) (node (lf 3211591) (lf 8191237164420267802660) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 837755299711893532) (lf 4228112411) (lf 4228112411)) (node (lf 6644392003) (lf 9150539925943575281722) (lf 6644392003) (lf 6644392003)) (node (lf 1108013066850189478) (lf 1130534362850115672) (lf 1108013066850189478) (lf 1108013066850189478)) (node (lf 3187075) (lf 8191327255104513048646) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 1008918476045942860) (lf 9463472261) (lf 9463472261)) (node (lf 3288670245) (lf 1116985074618499112) (lf 3288670245) (lf 3288670245)) (node (lf 1062970472097464460) (lf 1117010363385987158) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007221) (lf 8781623031379431981064) (lf 2007221) (lf 2007221))) (node (node (lf 1695879) (lf 12080332852) (lf 1695879) (lf 1695879)) (node (lf 130853696299174) (lf 1080958476085968940) (lf 130853696299174) (lf 130853696299174)) (node (lf 65426780905495) (lf 1130525561656688652) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162391) (lf 7969741119849947774998) (lf 3162391) (lf 3162391))) (node (node (lf 118209782210711) (lf 131956428636256) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 837769593363054646) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926440472734) (lf 1130531060825522212) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473749) (lf 7969876236634862157862) (lf 3473749) (lf 3473749))) (node (node (lf 106113677910173) (lf 85768618590236) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289283) (lf 112163071803468) (lf 117111747289283) (lf 117111747289283)) (node (lf 136905372803241) (lf 6051207670890045292552) (lf 136905372803241) (lf 136905372803241)) (lf 102263909990407))) (node (node (node (lf 1368199) (lf 1117024658312331376) (lf 1368199) (lf 1368199)) (node (lf 128104984289445) (lf 7896026213243641315372) (lf 128104984289445) (lf 128104984289445)) (node (lf 16040714443) (lf 1117024657037197412) (lf 16040714443) (lf 16040714443)) (node (lf 13872496543863466164312) (lf 8559955859918876213260) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9731940489) (lf 136351656640566) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607917) (lf 837768493851426868) (lf 132504104607917) (lf 132504104607917)) (node (lf 5973401685) (lf 1130525562193559572) (lf 5973401685) (lf 5973401685)) (node (lf 3162407) (lf 7969885235038023893014) (lf 3162407) (lf 3162407))) (node (node (lf 6862900449933387776138) (lf 6715389547731715719196) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 171531867422760) (lf 8265096208204882935862) (lf 171531867422760) (lf 171531867422760)) (node (lf 123709823844512) (lf 1130531061630828592) (lf 123709823844512) (lf 123709823844512)) (node (lf 3473761) (lf 882802289357127728) (lf 3473761) (lf 3473761))) (node (node (lf 417827) (lf 774711501998358568) (lf 417827) (lf 417827)) (node (lf 7047012421) (lf 12885770330) (lf 7047012421) (lf 7047012421)) (node (lf 7449960495) (lf 7453223270889304653832) (lf 7449960495) (lf 7449960495)) (lf 13691347020))) (node (node (node (lf 24740152582149) (lf 98967321215016) (lf 24740152582149) (lf 24740152582149)) (node (lf 1417261) (lf 1008911881190768684) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 7449862207) (lf 1044912086343729164) (lf 7449862207) (lf 7449862207))) (node (node (lf 10403111059) (lf 1572964) (lf 10403111059) (lf 10403111059)) (node (lf 3959873587) (lf 8855355988668131672116) (lf 3959873587) (lf 3959873587)) (node (lf 136354006221012) (lf 1130491477735243802) (lf 136354006221012) (lf 136354006221012)) (node (lf 3424565) (lf 8560036935707285307424) (lf 3424565) (lf 3424565))) (node (node (lf 88521223397517) (lf 8264952078723155656732) (lf 88521223397517) (lf 88521223397517)) (node (lf 4094074925) (lf 9150593966940080570422) (lf 4094074925) (lf 4094074925)) (node (lf 16577847529) (lf 1130534361507938372) (lf 16577847529) (lf 16577847529)) (node (lf 3408241) (lf 118753162035262) (lf 3408241) (lf 3408241))) (node (node (lf 99517413499043) (lf 837761895707918376) (lf 99517413499043) (lf 99517413499043)) (node (lf 7047094281) (lf 1117004865827717196) (lf 7047094281) (lf 7047094281)) (node (lf 1085498367919587504) (lf 7305703361494888349704) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 16644137080))))) (node (node (node (node (node (lf 548899) (lf 94567328989228) (lf 548899) (lf 548899)) (node (lf 810742502202319010) (lf 954868685393788968) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 58829040083011) (lf 1117004865827799116) (lf 58829040083011) (lf 58829040083011)) (node (lf 974931) (lf 882780298319216648) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 116559507521576) (lf 112711552868493) (lf 112711552868493)) (node (lf 3020201997) (lf 7822338316140471222316) (lf 3020201997) (lf 3020201997)) (node (lf 14430134467) (lf 1130511267736879112) (lf 14430134467) (lf 14430134467)) (node (lf 3195139) (lf 8191327223218675843084) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 117661435084876) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 954862083760619572) (lf 12148170915) (lf 12148170915)) (node (lf 50033349713947) (lf 1130511268944838682) (lf 50033349713947) (lf 50033349713947)) (node (lf 3359035) (lf 7231871364596804927524) (lf 3359035) (lf 3359035))) (node (node (lf 720662262378037388) (lf 6863008536317934354460) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4228341807) (lf 9150666024534118629430) (lf 4228341807) (lf 4228341807)) (node (lf 15637995687) (lf 1130531063107223622) (lf 15637995687) (lf 15637995687)) (node (lf 3359091) (lf 1044953867785797694) (lf 3359091) (lf 3359091)))) (node (node (node (lf 7158066364012550996100) (lf 102263910252602) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 8855392010868080934952) (lf 1384489) (lf 1384489)) (node (lf 42336231399437) (lf 9150666041026793046100) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056371) (lf 8191246156226359771144) (lf 2056371) (lf 2056371))) (node (node (lf 9961593105864873607174) (lf 123156845821996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 4228259887) (lf 94564711612460) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 738667312554737676) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 999880487445594132) (lf 3195149) (lf 3195149))) (node (node (lf 954862087049461892) (lf 14362116182) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 99517816152213) (lf 9150593965840568942644) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338135) (lf 1130525562998865952) (lf 6510338135) (lf 6510338135)) (node (lf 3424585) (lf 792724798043455526) (lf 3424585) (lf 3424585))) (node (node (lf 10805829787) (lf 105563585986588) (lf 10805829787) (lf 10805829787)) (node (lf 13624729795) (lf 1080966172667232314) (lf 13624729795) (lf 13624729795)) (node (lf 7584161893) (lf 6051162634893771505672) (lf 7584161893) (lf 7584161893)) (node (lf 3441021) (lf 999917870841004112) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074117765) (lf 1117009265149542484) (lf 11074117765) (lf 11074117765)) (node (lf 3288670217) (lf 864790096044785708) (lf 3288670217) (lf 3288670217)) (node (lf 5436465223) (lf 136347495727194) (lf 5436465223) (lf 5436465223)) (node (lf 974903) (lf 5903624713299868942348) (lf 974903) (lf 974903))) (node (node (lf 1187857) (lf 136351522422836) (lf 1187857) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 7822239241346715402292) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122610110881943) (lf 1103466581033435156) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326231) (lf 909809593067487254) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 16107044970) (lf 1269787) (lf 1269787)) (node (lf 135252212596902) (lf 105565330817078) (lf 135252212596902) (lf 135252212596902)) (node (lf 53332287299617) (lf 1130512369261789222) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359067) (lf 8560199068592405823526) (lf 3359067) (lf 3359067))) (node (node (lf 864779649745649808) (lf 85769021325340) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 116561454579844) (lf 116561118265428) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545429098570) (lf 7305586267904576503816) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 11543830572))) (node (node (node (lf 92918464454789) (lf 102265050841116) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044928033423917192) (lf 9150404810258172526636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6510223439) (lf 137999716098084) (lf 6510223439) (lf 6510223439)) (node (lf 136905574121688) (lf 6051225687487578062860) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 11879587985) (lf 12482986042) (lf 11879587985) (lf 11879587985)) (node (lf 132504104607889) (lf 105565196599348) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288981) (lf 1130494776001740822) (lf 6510288981) (lf 6510288981)) (node (lf 3195179) (lf 8191327228716233981974) (lf 3195179) (lf 3195179))) (node (node (lf 1286173) (lf 8264916049926136627228) (lf 1286173) (lf 1286173)) (node (lf 4228341811) (lf 963870381855916086) (lf 4228341811) (lf 4228341811)) (node (lf 1859747) (lf 7852392510) (lf 1859747) (lf 1859747)) (node (lf 3424613) (lf 891820483057057854) (lf 3424613) (lf 3424613))) (node (node (lf 12013854883) (lf 7527082322370501181480) (lf 12013854883) (lf 12013854883)) (node (lf 7047159879) (lf 12885770340) (lf 7047159879) (lf 7047159879)) (node (lf 62129856913457) (lf 6494001586253917896712) (lf 62129856913457) (lf 62129856913457)) (lf 1106010)))) (node (node (node (node (lf 1204357) (lf 98962757812231) (lf 1204357) (lf 1204357)) (node (lf 810742502202318980) (lf 105564391424040) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12175256455500821782594) (lf 8265105231896812109908) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 13651122103079349665842) (lf 999873890375680008) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6346382602072256233604) (lf 11275108392) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390243469) (lf 9150503889449974857772) (lf 97318390243469) (lf 97318390243469)) (node (lf 46734814781461) (lf 972852294155173896) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293443) (lf 7231862348601457147924) (lf 3293443) (lf 3293443))) (node (node (lf 10182836931262867980292) (lf 13691076684) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 963869282344288308) (lf 12282388627) (lf 12282388627)) (node (lf 1558295504352788506) (lf 1130522264061280282) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211583) (lf 8781397866791225835556) (lf 3211583) (lf 3211583))) (node (node (lf 990879889489035404) (lf 8855256896282189807644) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1581232) (lf 1008911882130292794) (lf 1581232) (lf 1581232)) (node (lf 16577847495) (lf 1130525565817438282) (lf 16577847495) (lf 16577847495)) (node (lf 3252619) (lf 7969885260326791331908) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 102263641948218) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 92365688356904) (lf 57727112241189) (lf 57727112241189)) (node (lf 1495239061920055308) (lf 1080981565830021206) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9224480056518695862450) (lf 8560199052099731406856) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433745) (lf 136350985551916) (lf 1433745) (lf 1433745)) (node (lf 909359) (lf 1008900881242652716) (lf 909359) (lf 909359)) (node (lf 9003002018649834291348) (lf 1130500272888872972) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211535) (lf 8191048005539336503318) (lf 3211535) (lf 3211535))) (node (node (lf 10256632915856606773254) (lf 15033172058) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 134152566636692) (lf 1080962874132480052) (lf 134152566636692) (lf 134152566636692)) (node (lf 105784551419033653416149022) (lf 1130500274499485732) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391821) (lf 909818389160509478) (lf 3391821) (lf 3391821))) (node (node (lf 14966579355) (lf 1080969474155085852) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1116994970223149114) (lf 15235375299) (lf 15235375299)) (node (lf 7047258153) (lf 7453115184498247565320) (lf 7047258153) (lf 7047258153)) (lf 3359103))) (node (node (node (lf 13221798021) (lf 136348502523994) (lf 13221798021) (lf 13221798021)) (node (lf 97318121824421) (lf 8264952087519248678956) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989323) (lf 123152416669792) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 666609714825691148) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 116560447045686) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 819754094939258932) (lf 106114751783085) (lf 106114751783085)) (node (lf 122609976533143) (lf 1130494775867523092) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293467) (lf 1071939182068744214) (lf 3293467) (lf 3293467))) (node (node (lf 50031738707987) (lf 6641584557038233780252) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107986125593821334) (lf 1116998272918945846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1585320401054597152) (lf 1130531060959739942) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490139) (lf 8191327237512327004198) (lf 3490139) (lf 3490139))) (node (node (lf 1008911880453062800) (lf 6862963506918730334248) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118211393151171) (lf 117660629811286) (lf 118211393151171) (lf 118211393151171)) (node (lf 131957301805228) (lf 8559964864919107715080) (lf 131957301805228) (lf 131957301805228)) (lf 12214919222))) (node (node (node (lf 92368171745412) (lf 10469720092) (lf 92368171745412) (lf 92368171745412)) (node (lf 7181033517) (lf 837764095402262572) (lf 7181033517) (lf 7181033517)) (node (lf 62128917192781) (lf 16845283408) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056429) (lf 7453223273088327909388) (lf 2056429) (lf 2056429))) (node (node (lf 1812127763) (lf 131953878499386) (lf 1812127763) (lf 1812127763)) (node (lf 8855301943827497320592) (lf 1080969475765698612) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709622509781) (lf 1130512368188047382) (lf 123709622509781) (lf 123709622509781)) (node (lf 3457325) (lf 8560036932408750424090) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 9150359765465805717532) (lf 15944730714125) (lf 15944730714125)) (node (lf 11584834534455804051482) (lf 100062269751350) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 13134604255219359170628) (lf 138004279394366) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3391851) (lf 1044942872669356094) (lf 3391851) (lf 3391851))) (node (node (lf 29140078370853) (lf 8264952085320225423400) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047094341) (lf 136352327729258) (lf 7047094341) (lf 7047094341)) (node (lf 1657386792662138928) (lf 7453232278088559411208) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 15033524320)))) (node (node (node (node (lf 1335431) (lf 837769590141796359) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 8265060171711282511912) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 113813212455107) (lf 1080980466318393428) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007251) (lf 7453367386077380771848) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980775231620) (lf 98967589650476) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 96768634421388) (lf 954857686116761644) (lf 96768634421388) (lf 96768634421388)) (node (lf 12544308434414017740820) (lf 1130531058946473992) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3514795) (lf 7305793440084505690132) (lf 3514795) (lf 3514795))) (node (node (lf 117110136283283) (lf 14227816532) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187621) (lf 1008905279020679220) (lf 3557187621) (lf 3557187621)) (node (lf 15101304989) (lf 1130493677161185312) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 8191147092427720228900) (lf 3350935) (lf 3350935))) (node (node (lf 4228128799) (lf 837755298638151708) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 1116998273187381306) (lf 1597507) (lf 1597507)) (node (lf 1108016365787955398) (lf 138003608223824) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3449251) (lf 8560262135479863541828) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630618117) (lf 12885770247) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 1008898682622050344) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472097464516) (lf 9150593984532266614870) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 958517) (lf 1071931485487497224) (lf 958517) (lf 958517))) (node (node (lf 1695883) (lf 112162266251316) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 94565114347564) (lf 11879702695) (lf 11879702695)) (node (lf 47834326425623) (lf 1130514566540247052) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178773) (lf 8560027923010472411158) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279781031942) (lf 16643981402) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228309015) (lf 7527109351664846848054) (lf 4228309015) (lf 4228309015)) (node (lf 1008928926440472734) (lf 1130514568150859812) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3375445) (lf 1071947978161766438) (lf 3375445) (lf 3375445))) (node (node (lf 1297054836638056464) (lf 918820093004709916) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 6778626117) (lf 112163071672396) (lf 6778626117) (lf 6778626117)) (node (lf 16712081641) (lf 7231790284410349322248) (lf 16712081641) (lf 16712081641)) (lf 3473791))) (node (node (node (lf 581639) (lf 131950724382820) (lf 581639) (lf 581639)) (node (lf 128104984289447) (lf 9150395803058917769260) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449862223) (lf 9150666047623862812768) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 666609716033650700) (lf 2039929) (lf 2039929))) (node (node (lf 3288604689) (lf 12214632502) (lf 3288604689) (lf 3288604689)) (node (lf 97318390276241) (lf 864793395116589108) (lf 97318390276241) (lf 97318390276241)) (node (lf 9076798001593970114710) (lf 1130512368053829652) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211553) (lf 7969876227838769135638) (lf 3211553) (lf 3211553))) (node (node (lf 10404369013426501148690) (lf 756690505345335324) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 8120606761) (lf 918834386655871030) (lf 8120606761) (lf 8120606761)) (node (lf 1013431976714764448) (lf 1130514568956166192) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375457) (lf 96762392461360) (lf 3375457) (lf 3375457))) (node (node (lf 319523) (lf 774711500924616744) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 1117010368217940054) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 62129856929839) (lf 6125057697579801018376) (lf 62129856929839) (lf 62129856929839)) (lf 1572999))) (node (node (node (lf 1269899) (lf 131951865233436) (lf 1269899) (lf 1269899)) (node (lf 1342130966160048162) (lf 954868685662224428) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1728595) (lf 1130485978969063432) (lf 1728595) (lf 1728595)) (node (lf 7986864223) (lf 8560036924712169029644) (lf 7986864223) (lf 7986864223))) (node (node (lf 10403094675) (lf 14362869846) (lf 10403094675) (lf 10403094675)) (node (lf 3691421747) (lf 8265060178308352278580) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454570708) (lf 1130525562327777302) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3260721) (lf 7969885237237047148570) (lf 3260721) (lf 3260721))) (node (node (lf 10478020865789331144716) (lf 7527082315773431414812) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4094124085) (lf 1008906378800791606) (lf 4094124085) (lf 4094124085)) (node (lf 16040927459) (lf 138001863278660) (lf 16040927459) (lf 16040927459)) (node (lf 3211631) (lf 1071965570347876414) (lf 3211631) (lf 3211631))) (node (node (lf 55528894341157) (lf 8264961092519480180776) (lf 55528894341157) (lf 55528894341157)) (node (lf 7046995977) (lf 963882476483821644) (lf 7046995977) (lf 7046995977)) (node (lf 132507192074417) (lf 8560036922513145774088) (lf 132507192074417) (lf 132507192074417)) (lf 1138794)))) (node (node (node (node (lf 1597579) (lf 100064887078966) (lf 1597579) (lf 1597579)) (node (lf 11342766243) (lf 7896161319033439420456) (lf 11342766243) (lf 11342766243)) (node (lf 113263322349706) (lf 9150593983432754987092) (lf 113263322349706) (lf 113263322349706)) (node (lf 2023635) (lf 8560172030501967134728) (lf 2023635) (lf 2023635))) (node (node (lf 647185) (lf 112161729380396) (lf 647185) (lf 647185)) (node (lf 1062946280693858444) (lf 8265105209906579554348) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237829) (lf 1130484879725854732) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227913) (lf 8781532965983954173972) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 131955623329876) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074901) (lf 1116991671688183860) (lf 4094074901) (lf 4094074901)) (node (lf 1008927826794610844) (lf 1130511269347491872) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3227975) (lf 8560172045895129923620) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 8855274910680699322396) (lf 6375596059) (lf 6375596059)) (node (lf 13356277955) (lf 963872580879171642) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365787725990) (lf 1130531064717836382) (lf 1108016365787725990) (lf 1108016365787725990)) (node (lf 3219847) (lf 8560262136579375169606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 112159246549068) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 1116985074618548264) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 9150666042126304673878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991351) (lf 8560289124092278980616) (lf 991351) (lf 991351))) (node (node (lf 1433759) (lf 123157382692916) (lf 1433759) (lf 1433759)) (node (lf 1450033) (lf 1116987273641803820) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 1044912087216488460) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3211543) (lf 8191102048734865047574) (lf 3211543) (lf 3211543))) (node (node (lf 819742003734659206) (lf 136354475212896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730988573316399126) (lf 8855274924974350483510) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122609909481630) (lf 1130534359360454692) (lf 122609909481630) (lf 122609909481630)) (node (lf 3490133) (lf 8191237165519779430438) (lf 3490133) (lf 3490133))) (node (node (lf 123708011454623) (lf 85769021243420) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 1080976073640771660) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355549880488) (lf 6124994647185017716744) (lf 136355549880488) (lf 136355549880488)) (lf 10470088732))) (node (node (node (lf 1630343) (lf 92369446043676) (lf 1630343) (lf 1630343)) (node (lf 128104447385737) (lf 819749696221659180) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972615) (lf 1117024657037197418) (lf 14966972615) (lf 14966972615)) (node (lf 1121531563521933528) (lf 8781316788803793485836) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715085) (lf 12886425658) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833297) (lf 8855274923874838855732) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 1130534358286712852) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211559) (lf 909809593470238742) (lf 3211559) (lf 3211559))) (node (node (lf 711654513434574986) (lf 6862963500321660567580) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1531963) (lf 954863183272247350) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 1130534360165761072) (lf 1859683) (lf 1859683)) (node (lf 3490145) (lf 891809488611885104) (lf 3490145) (lf 3490145))) (node (node (lf 811043) (lf 9150359772062875484200) (lf 811043) (lf 811043)) (node (lf 4765294601) (lf 136352327729242) (lf 4765294601) (lf 4765294601)) (node (lf 13503521126143666798638) (lf 738665111048454152) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 14228185172))) (node (node (node (lf 42334217805837) (lf 100066832859176) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703013) (lf 105564659810348) (lf 3288703013) (lf 3288703013)) (node (lf 6107586579) (lf 747672312786239496) (lf 6107586579) (lf 6107586579)) (node (lf 210014640652382) (lf 882782498147827724) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013723795) (lf 1572970) (lf 12013723795) (lf 12013723795)) (node (lf 3691405331) (lf 9150503893848021368884) (lf 3691405331) (lf 3691405331)) (node (lf 136354476007638) (lf 1130493676758532122) (lf 136354476007638) (lf 136354476007638)) (node (lf 3473717) (lf 1044923081460006944) (lf 3473717) (lf 3473717))) (node (node (lf 86322065875085) (lf 810733701544968220) (lf 86322065875085) (lf 86322065875085)) (node (lf 4094074909) (lf 100062672486454) (lf 4094074909) (lf 4094074909)) (node (lf 16040927431) (lf 1130514570432561222) (lf 16040927431) (lf 16040927431)) (node (lf 3441009) (lf 122052099571774) (lf 3441009) (lf 3441009))) (node (node (lf 99517413531813) (lf 8264979106917989695528) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159817) (lf 1008918473428697164) (lf 7047159817) (lf 7047159817)) (node (lf 132507124990128) (lf 792708306576998408) (lf 132507124990128) (lf 132507124990128)) (lf 918820090991050759))))))
set_option maxRecDepth 524288 in
private def p35585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34740d390891962032489d513d81a244ea107c1ad041d44ee89b805104fa019434d869d0f3a1e7c36e86b920ae350c89c8cb1050e0a0c698824f1aa544e603b866902fe334c087816702c2058c056800f011d05fe03b866902fd44de03b8669005600b46588cd302ff03dc0bf8162a12f0bf41c2836e8e0f037c84b46998d321c1a3d7c7b10f5e40aa89ac5c31a1544ce020903ea26308c46a4512f846234027e4cfc918f144b633784632257180c2f15129808201aa893c03f207d4496229844f2221448e06e90e0a08f02b40599046a24344848918c9f02d2328a891c17302d63322890cccb19fa05bc6524ca9850632a27fdc0411ff5447e0eb821ca23b1e3c370511b81a6033463951198db2445e3c7869ea22b322c22c8c88a10f01541199086a227114422a91119a9211646a3510f80a6029c8518136a21b12c425d853f1a99442e37882caa213036c053510787421102882c4591b01440e06b80d318f532a613f8ca8858f41441634fd9a1be3f627e0c60f0cda3f043c351018d0643fe3368fc10f5d43f67d98762a1f736048748d96a1f332d48748cbca0cf183c8338762a1ef3f8c2b847a78f4e19b287ac047011d43ce86f90e0a1e300f487150ef80aa075c86982770dbe43b63cf86e6a143428437050eb83860e52874c45f2189439e1db8fe4a1cb1ab43ce86a4a1c7037403550e180ea00f404750df80b6437603590db8ce200f401f818ca1b3114422a8d7ea1af1ac405350d580aa015c6a350d383ae0862868c3990799433e02d806aa19b085c07786f98df21b8a865c399219312ec1e650c7a112346a862c4cf0a7d430e22884552183355c22c8d54a17f170c1cc85050829083e03b820ea17b00fc7eb50bb88b2361285cc425122142de029909ea16b342422c8d0aa163038c85850b380ca00040974fcb80823f2a164c2c9014d42c6020806ca15f1e7c379468b8d161b040974b83807e01a259fc03f01c601ca532c669167e29941388b82a15b428c053509fa13e029a855c78f0d8142a606b90529423283c2e98a10a14f174c44950a580ba01b2851c6c121431e3c358509f8d661be67f5812e85931ad416486918d221be284ec24718f1426e1f58d5ca133170c678509780ea060482350958f3a1af2849c053005e0344826c065014e413434d50918bb6029a366c7790d9934ce6998c7d07be34d2847cff3058542361138225066204ba825d04b1b35422e0cd812ea11305f483a5087805a0192842c25100d9420e3ce86dca1030164034507f81be0e5282dd05b0d6941f60db907b814e41e682686d4a0ef00f403650758cd241ce03b8160a09341240b5807519851a16342869b00c941c607a813ea0df085c836c6c30ef21b8a835c6bd0f3a1a6a834c79f0d71419e3d88786a0cb03646cd5063807a01aa7edc0791fb54186029812ea0bf1b1482ec1d720b7085c82cc6910dc941563d9876f8f4a1dba107c66920a9081e1038011041d415e0eb8216a0ab03f40b2505385864146053904f8de241363ce86aca097036c16186f10d0a1ab40538445088e410a824c16702d205ac66f8cc3208f0114047504588a6113c821cd8908b2364a820c1e1044940fe02c806e8f0317bc34ac6950f0140f6021806ca07718fc3408fb59f6a197281cc0dd00d940de0718068a06b19a4819c07702c940c622f8554a00b13b423885b12009198e31d84f10cc507a60f381e90c5d1a5e34b879aa05f18ec33a502d829a05d2815c63f0d0540a632e86310d261e4a37dc7a50df5409631e90248d331a643d0c7a10cd9409e3d18548a04b0c0c19550238c9e4062810c54b0f471d64349c6930f4619b232fc6390cbd407e0f18026a03718e424084f1203540763238682a03704742544fe18a921ce43d287588dfb19b47f086fca03318e4331478b8f16183a39dc7970e75405e31c85b70c96198280ac7370e8f1ec43a350138e8e1ec43c8465f8b6e197a808c1c30ab9403e285900d8c1e1d2c3cb878a86e719a41b9500b8f2e1bf2804c393200f0b9c16980c48c2b188c30a8fc68ef719fc2f687af0f621dea802c65d20071524800c7950f2e1d6a7ffc63509ba11e42494ffd801e008c1e14ffb80b2097c0374419874e106222cc07908b20e9c20f4ff98c7a0ca27fbcff71c620f8c7124ff79fde38d41f38e229feb0484010820a9fe71b743ce86f086eb19a41ba4ff1816203040e44fef87f20f847144fed80be19441eb4feb8ef21b0a7f4c30506513f9e05b80bd004d3f9631985751fc719b43b38fe18f2e1e9a0f1c1e303ca18ba7efc05f08b20f5a7eec07919263f6e22d841e9d57038c0d481c69d47145421e4e899d563a242598ea288eb111423a4fd981c606a40e44fd781c63f5602c806a9fa703d409141cf8a2a11020e5c1cf015a072a7e8c5cd0ce9199e31c86669f9f16fc32586629f9b0164072825b00d93f2e02c825f00d9106603c845908313f266458505192514e632884d28a6b14e406085348c2f189430b8fc78a3a19d27e2c4090a123f0e33687471f831ec43d04fbf8f261d963d287648ddf19b437787830f513ef631286171f7717347dcc5150ce91446295851108a219fa7dbc4090a1d3ed63c88fb38f621eba4d7c9af06f62e522ebc483090a009a2eac5d50bae029a7d8c52308fa14225e8c4e509da2f4232ec6310cb93ebe23684711801) (ReplayFast.packedGroup 6 0x6bc67b919719d60ac40d38ce301a2064402880a70d5e1e7c34386ad0f3a1b5434d86a5028e33fc059866900ca084c20381632333059c0db4407841e069c67180c10166008c07480f7083e00246628cf1080e05cc0415189841e06bc67b919719d60ac40d38ce301a2064402880a70d5a1e7436a869b02fe33140168065045a33948c490f4a32f113c2298cf108b233ba8cac1a700a20cf489b8d1d01a2019434d879d0d5a0aac8c7519382ce058a8c8c44f014d463e0d38d1d01a206bc6b6819100a2029c8c6c44f0892114c8828d64a317354c19e8ce8a313059c0d3820f032206dc67151818556075c8c05187832a19a403b816501d20aac8c2c1d7025e460e361877923031b8c10e517f86d634528bec4cb0b411c8e02d81b1098e0502367c19d0d9d1c5e38b8722a2f717dc2f146cf8716054438a87550d9d439687280a6a2f31e7c8bbc6af014d1ade06880c91a321adc655517586d6354a88cd119036d45ce1b58150a2e302b4174516f81de04ba8b6c36b04e945ae23e85230a1545a602e90408bc3178433785fa82c301dc3388669056e0ba405680e102c2458e81a80f7031d4576337829c8e131e94384514b80a203440ca81b7025e427685586d899ff1bcc107914b105d1bce3798cff1a0642748ae8cc90de6089c8934cffa2ba3324379822719fe016401f80e500d933fe63c882f0c4e186c1a4882f0c4e186c8b188ff22ba332407a805b1a0a0144379866911da1fdc1c3838922d20e4412080e7035233fc0a080c50096078425884431fce0f3c1cb8d09079a1c7c3c786b1014e03546865169905e459e313861b068d45961f28d08a2c70adc1a346ab8eaa1aaa8b0ccff01c20a3c17450f580ea038414790f490eb24740858874a2bb041c8ae86f3044e184c30d88c306ae0c844a48cff0cc23fec63c82371a0207842c3820b1a12013c8afc3df1a0d457630986270655456e0da8390a2b31d543475157841e03040d785e322a733dc33e8cfaa2930adc1125145801e00f40c78162905f20bc8a2838511b12ea605680b9170520be3348ba5105e45248ab8ce122a603d409f81a9036234442928ba90ce215628abd1490cd220c48a29141041e455c4ce816102c602fc05680c1035e069c00780f719ee0e4c6718cc50cfa05cc67d8ca10bc60b740475157841e45243348ba50ce2454c07b817b206a06bc67b85250ab22ea28a9c6690c26189c8a9832b15b9454e3348b3d06a21bca8a4c669167a0cdc8a246978d2e1cfa820c2b72081451646c88ff0c26189c3348d05072201dc0d3914502ca03dc19551458de60d4446150ef8f661d263d287488f2b1e5c3ca4c338d6a029a403cd05041e33aa3a2c7450ec21ee239cc7a50e711bce448826d84da29948a2820f2292354c67580530de634740ca8807017e03040d78d6d01ae0a8c6198d710bc6179416390ef08a6350c8a6c5931ac530ce22b9152900f083c8a48ceb0de634740ca80531aa6201c3348165004645346198d7122a6110c2289155883e35928a9c2a3215130ce68e8ceb0ce2186c312915108c611846b48d6d0ab2358c26b8545097630ca8a8c66f0bc616e4301514d9aa60a8c40380c3083e35948a682bb21de350a8a6cd53054635c422890a88de7201c8a486f3034e42248a6514f8bd235a28a6c66f05362a02379cd530cd20e4c0d3816502c2422407b81671962334c066803301021a9c3cf86f305460b0a8a4c20f2292452e313861b069145063349140a28b29948a591451a01452e1118d05229319a41c79141a2822e4a8a2ca6504220e3c8a248078cde01d414d8806a28b19a45c98d050c4e186c1a3914095a3015482b4a6584da29945688d05228a0b548a086270c36451a8a2cad11a0a2994313861b070a451c5315141870a2d2a568c20f15a20b544554ad195a20b645404ad18c4e186c1a48a650c262d2c5f6838519d60ce46a182570cc235bc5f785a517cd29963348a7105aa2e4a136c26d0d711eee33785fe8d7319a447643018c8a149c341426d8d722994682820f19d6014c1368ad11a86415c37287550d8a189c30d834f16e20c0481a8191035e35b429481348603299435c8d05041e33ac029826d15a2350c82b86e50eaa1b14180870b0e321eec074812f0266068c322868295a3083c313861b06922b441c78b4a95a3184c313824f1a620ca456881f716fd1ae65329141041e33ac8a491450d714526107833919d544e66b284511ae11ae61078ceb00a609f4309861b1a864524698825104a6093c64286611aa644dc069828300ca32c434e817f0f3e334c35c80eb22720d4c5f751498c26189c0f58329050e32c40bf8cd30642230a8a2c33907220e3c6a181a7049e42246988287196145065328d0486030c04532d141070a451413e86270c3629941c791471695299630986270c36093c12e83470cc2344c5a58b8505c629942d28b7ea28b09f430986270c3633fc1438ca3065245148a3c223068d45165a58ad107220c843838cc8a2870cd46805141870a083c313861b0692236235bc1a721110c061bc836f06020bf417c826d0d6d44ee38383948d6f44ec35b513f807a03747ea46b784fa3414642913d1962083c67580dd21c205f468e819502fe334c029812f0d7a1b0c3ce87790d6e1b8c89c90570072350c1288d30a27b0a1c1418d3104b6354a89dcd05227a)) (q (ReplayFast.packedGroup 6 0x1ad437890cd23160e4c16591410bca17542f18cfaa19b06c410a81ab19c603441098ce119ce33ac158819100a21b943aa86b5014e1b843c786e9018202fc311861b03ae0dac13d85db19f6178c2fb859d19e611642228cf0a0bf0ac40c891aa842b08548ce90cd067a08dc82f91bca357415c8d586e0a0bf0cf4158819100a2417c8b751c188a211548cd51bf8cfa45fa8dec2b10426030405f910715a21b743ce86f10cfa34542f185e5237a340c06982caa37b030405f85e3042617dc68683fd1a2543368ce823704263414866919ca377029c358878f0dc208628dcc2a5018202fc2f185e504323fce7f982caa36f06ac68e50cd867243323c4c7a50f12183a866c1d70322014415590cca36b034c82e46ab81021aac37251b383ae0dac8d7c27d04e9441e68881ab19f91c6e3348b47070a2e3235bc02f00c9085688381910d6e467438d80d100a20ac482e8227047608548d78213017e064405680511a06344c17681d70bee343468a844b014e1ac488e821c842b46740c886b70e36186c10980c1017e188c8d98cff1a06085416e85e31a2a44d422c85a0a36706441588051235f45bc36091ab8f1e1c448c7519d8d6e084c0c880511a02350c8b786c10f1e1c44156918f86d60e2a35bc3390d6d460688b86f4a2c303bc36b8150a20f06d4856c12d042606cc6b483e507f642b46b184c51ad542b606080b907ca0fc46b18d61073e0f5a676cd6317430f946b446d78d961b243c7879f0d821b5c09881b9837212c42a085348d6f0cdc6a1421581a2084c0c880c1015a02fc05986710cde085438d86b71a0633fc155905d044e08ec1788d130bee345488391348e37034411982a520b91ade02881910d6d08560c88051042a1ade8b786c30ef2460210ac0d103220854155905c842b084c05f8227046608b48b08d02842706bc10982150d6e353210ac215231e46bc38d8ced032201445d08001226e04bc15690ac974346bc10a871b19da064406080b300a219a45d08163004603a420f812f0d861de43598721014e0ab41578d651ae2164c8658d629743069c0308ba1233a2e848d68167042a1c6c67681a70322014405386ad0d6246d43ce878f23561b543608283026a46cc68d51ad855a0a8c6a94ba182ce0854676814719fe069c0d7820f03220144338861b0cd218948d691af236a029c15682af04e634746b885930ab235a426b8d630a8a12ec5d051b58e3633b40d3819100a21ab4358879d0f1e1b54360812f026a03ac8d891b38a4e06e28d8cca502fe332a8d7c1a7232946b60b3814719fe069c0c88051019246ac13e826f014e1ab43ce869b00ca089c1c88160a357032410a871b19da064402880810d521a9c3c7879f0d821abc09a80a7097646a615682af1ac6164c6b842158e3633b40d381af032201446b68d2701a20ab48d480a70d5a1ac43ce878f0daa1b0410a51a9835e030405991a5234f363c22c8d7b883e36141d083df1af51c6e67681af0e360cdc6b651a5889a11446c285931b4135162e18d8e8e371c6c35bc213224a33b46a186b7028e33fc0c88051055a029c358878f0e3e35146a485c31aa2432c6a3857f2343353c1fe8d4a999f00ac0168cab02fe333a6a2c213018202cc22c841f1a8e0e841ef8d448e371c6c8c7c4570892114c822912b8b26360238dc1a700a2468438d871f0f3a1e3c34d86b1225600bc8d28d1d231e034415780651ae209142c08d6ea34b0cdc676512b99da44ac19b8d30a25733b4198814719fe030405f80b90cde0784112824f04a646948d185c32256467a8d2c0c1017e188c30d866f08b244ac2cb51a3866e35928d0cced00a2468419b90c89a67030405980611a6e116420f83a11a65432606080b31aca116420f8d63072e43228d0c14719fe170c67680512196467c2c983371ac5467e19b8d70a2af164c2c08d35048a361a676c213028e33fc1078ce719da33c42e1915719f533b606080b308b2107c67783a107be33b28abc5930b0233e41f58cee8427069c0d7820f03220144109915719c633ac67b80d10562465c8c4c0a70d621e3c370911ea2af069c03091572312467606891031a3546268ab8213034e01448c482331a3646043bc86c30db608528c4c21303224624158905d80a241728abc213032201448ab91890562467482ed05d2167014435186c5216546768ab91890562084c0d3819100a203440648ca502fe1be666580eb0df2415a850c4572089086e850821aa313084c0d381af032202cc0288669226e34746b680d100ca1a6c34f879d0f1e1af436c812f026a03a429391889a5334a42fb8d2aa337348c22c8d20a313058c0b381b8a2af069c11d91952312455a8cac0d12327035469251898426069c0d780c1017e01448c087790d861b6c10a8d271a5219f48bd8d2a842b064405980510cd208528abc213034e064405980510cd2347406891810ef21b0c36d8215825e06dc07491928427051c67f81a7035e064406080bf01660144109833d232a34746b68233047608540688d531ade455c2f18d7108ae170c0538d650d62116420f878f1ac60e5c38f90c8a2af17dc6b88d6908ae151483cc0a720f206ea883c41b220e107a109c1a7041e01446718ceb01a20ac4109918b0466101e1078ceb035e33dc8cb8191017e029c356879d0de20b2c2f291568427083c8c48ca10056) (q (ReplayFast.packedGroup 6 0x9f404783e5197133e667c854123d20f9469251e9a37a064402882ad20f133e615691bd0322014405386af0f3e1b9c0a685d90d621e3c35987790e2634f48f1814b02ce1b0467c81b10a6a12c48f491eb0262338a8f5c16923ca33128f4c19123ca479e6508ce5208e46be0ea91aea3cb014409851e382d6345c0ea828704e933e62ec90c3237a084c0c88051055a029c35987790e26053469e8167036633e40b4816b23c6337c33e8cdca3c7184c31380f51a3e0ca409051e1818202b4059841b012232dc2828cbc9a3f013402283df196533e686180c1016634ac69383df19f2347c8efc3a1083d34f610a82ad032202fc05c81e1049e0894198838a8d6f0144113824f04ae1adc69e51dd99ee337465e80ef02de05428edc1df03ba3f028e9c213238b33fc89a8d14a383170c20a51bda18611542238d9aa34f0fac6cc5193896246360778130a1870854822c58107d60f946cc4d5da36e35b22ecc5d91aa608542ec90452186357c2c085931aba0fac6aa5045842a176415682131a060dac634819100a219a405386af0f3e1b2437390451aaa11646ab85931abe170c5d2827b04f219e4283800303be07740a8910787023f0284dc2ad06d600140038157081a09ea822c5d9055a064402880a721361ac43c786c1042617646818215032201442c08d5f0cfa356c0d88ce901de0cdc09745d9842a030405f866f0bb217562ea85e28bb31764109819100a246b482291b71a3a34146358d711ada06a48aa8ceb014e03bc3578a110f3e170c28286c90e5a46f40ab5045a35a17641098669208a45548838cfd07260dac5c985c3231945562289154a20f06ac0d485d9235a4114109819100a2029c35987790e2619f48838cf706d60cdc1c55045842606440288d2b22fe06a40d58cfb1b42411405386b30ef21c4c8cf838aa31b0304059867d231a06ac6918459083e34841d091c4a31b030405991a6a2ab470422b8455035642ea864c4591b1d412e33b836d1f8128460c8918d014e1ac43c7871f2191283e25d910e84ef03040598051005e07540048277072e170c8aa45d9a326030405f85e3036a0e4c8e98a0f235a064402885d9048e412a2ecc19100a217641239052941f030405f85e3042a0b045078d710bce284413f8d6f04a634c2507c2c1042a476c50782232281476e16080c1017e178c10a866904e227e42e9827f1a7e094c6d185eb1b35474e0da9193072619a48e98b9504e22fb28e9c0c1017e464c2f191ad036a0e4c109819100a219a41648b9517da176c8bf8d70a32719bc8c985fea1b343646c4844d1b2547366b681b119d51a7e028802f047e019434f878f0dea0b2a8d0c6ad014d464e33785d5042933b61b58a688bab16043014215842619c433485d5042a06a48c98d011a32350c6a68ced072615646a5836b0a8a2e3a676d19319da43348d05193a39233b410a81a90baa01448c98d2701a2474c8e691d523b6356a8eac6230c3643342ce8d9708b211146c751d3a32633b42ea82330476356c8668d9ea39b06448cd5193a39208540d48213032201448ea919319fa034485a919b83ae46ea85ac44f08a642d28c9d1d5239208540d4819100a247340eb91932376113c229919aa39b47548e4819100a2188c30d80d1239a168c2ce845903ae46ec22491d1889e362a8e6c0d123aa47348e480c1017e33b42f185e5042a06a42ea819100a247448ee91d3209f029c82782caa3bb114c8ec91db83ae46e28eccd5d0afe35528ead1cd046608ec8e9c21319da475c10a81a90ba2030405f85e323a647528ebcd03219a344a8eacd291a35474e6768215035217548e88d5d0afe35541f28d58a3a319c4311861b0cd243342ce85591b3211642a28d910a0a473e1b58ba2a39b47246768215035217540c880511a3a075c6b680d1231a46ec119823b1aa643346b751c985560ab46a14ced99da465e8cb82b3056a350a8cbcd51056235c2676d197042a06a42ea8ced1aa234ac6b891c91b41472e1718392a393084c68a819100a2411405386af0f3e1b9c36480c1015a02cc1b581d704ea09f482481550a0a364c22c841f1b120e841ef8d7c99db465c2ea821319da35346b68d1106d647242288455217742ec6c751c983ae064406080b300a2029c357879f0dce09ec2e191a699db084c06080b319da33fc89a8459083e342425cc3a122bd12d625c84b51f8133b68cb8ceca38b0f7c68f4ced88ae064402880a70d5e1e7c39691c508b219f467651c787ca358a8e2c4570cd219f46358d650a0a470e2e18ba5237b10541b2836d22f719dc8bd4cf98cd233e468e519d8b862e928cbc2150352465267ccd2306d6170c2828ba4842b08542ea8cf7232e339c0eb819100a20aac8ce8cfb19f2086437287550d6a029c06a8cf299f308cc11d8ce9219a33e28cec2150baa33dc33e8ceaa2f70e6c1ce8fc0a0bf08dc10c45d5842a06c467385d5046633a411d8cf9219a084c6708ceb06d6075c15881ab19c603440c8805120be33ec311861b04f61b9c2d0879f08b21abc6788451014d417e0d8821519ce17541198ce9047633e482f90cd818202fc8bd505f8c46186c67d85a10b86116467846dd888a029a2eac2150362339c0eb8ceb0562014410c8051042a06c4675821319c2339c0d58ce301a2417c15886270c360d3c0c880c1017e1b9436e87550f3a) (ReplayFast.packedGroup 6 0x52e0a48215032201440a585d9035206ac8d48d33014e1abc3cf86c90dce1cb437485931a7a1ba422c86d7213203bc0ab837b06d60db46358d6d1aca45ec8e046d799f61b5c6b846e999de358c36bc0ef06d6055a2ecc14b029208540c880510cd241240d891a91422176436b84591a7a1b243cf86af014e33e489c836b174a1ba42ed8d2a9a7b054c0aa80ef06d633aa2ecca11209206c40a581490322014433485d91a7a116467c913901de0dac5d281570bb61b2c3c786c1233e45ba69ecd8921b2112c88245d9942208540a49049235206c40a585d9032202b402880a70d5e1e7c36486e70e5a411c69e8459213203bc0ab836b215942666758cf12136470269ecd6306d634f2824c149042a46a450882150bb20524699814b0322014405386af0f3e1cb437386c9032241240aa8153000a0dac6b18d7108b247046b25049832202b40598167208e41246b18d1d08b205a40b58d6519a632c42e180450826108404850498cd20dac69e8ba508b2351633e8d44a08f34ac6b8904906d609f40ab800304e9052e0a48215032201440a581a9035612e48d48d3306d6029c357879f0d921b9c508814f08b21a24616904701de0542823cd371b2b19f46c74d3786d6170c282850704f209ec63886790702476a616ccf70a0a33c2344cda10a0a410a0a7cd890cfa36120a5c149042a064461681b1029646a40a786d708b2164c89c836b19f21ba43444cf999f6114467846e980a2458236bc1b1029206440288d2119de1ba407786d6829f052c61681b1029208540c88051014e1abc3cf86c90dce1ba422c8593029e054400180ef04f606e684c8cfa829f30b40a586b10f1e1b04356879d0daa14840c8814f06d606e468e46e999de358c0779172829730b40d88cf91422052c344d1551a55052e0a480a5029605340b385d90322030405c805102d205ac6ca844b08a244146788cd9196e35fc87a90471a6e09f401781d504ea1ba43c786890d8200248f2839709620f5a6cad0431abb11146cd4cf9985a06c467c8d5d055f0ab41574d5d985a06c467c814d02ce05242ec8191015a02cc02880a70d5a1abc358879d0f3e1e3c36a86c90dce1cb43608d3d08b2357469591b71a46426c2e1841104f2108403f827d012a32926aec14b029a059c0d885d9032205a40b58d5d23ca12c429a8d878a8206ea6aeccc5194243d48f34d3d82ce34840b4816b19ae32d487a9047235e34d267cc1670292176410a81910b2634846778d6302d60ab465a90f522ae424c69a4c2d842a0524699819100a212e41b582ad014e33e4357879f0d921b9c5088151000609ec6168d851b4211646a24c2d829230b2699cd1f214236148d290c89a3f164c6c284491b0133e60b3814909720ab41b5819100a2029c357879f0dce284467c8d851b42349c22c816902d6363c66e8cbd0b86411c13e827899f312e4616c5050cfa410a508c149042a1ade2c085931b0e0ff46c044b99ac635b422c82778a0a35920a4c4b90d6e430c3348c2d029209dc5d28d71142233562e18d6484ef30b40a48cd50d6e0644028827719f246dc8b08cea99f330b467c4277985a052c13b4c2d99aa1adc86183cb0c3618940da81ab1aba35c45088ceb09ae12ec6b285c30a0a30b20a4c1490d6e46f4861819100a2347c6998cd50d6e0644357879f0d92054c0778cea9a3f052435b91bd21860644028814f1a3e34ce05382af855e35c268fc6b703221ab4358879d0f1e1b543608cf90a4246dc0dcd1cd0372479267cccd5042606ca66ac6b7237a430c0c88051025a47346b882af014e1abc3cf872d142242fc6b24a118d6e0304059841f07be0e846b041498d6e430c1e580510c3618940a6814904ee06d40d481ab1aba33ac26b8d7109760abc61685c3142132ce25d813084ef059c35b91bd218617640c880511ae23474157816902d6029c6698cb10d5e43d4823879f1a6209f434386e704ed1ade8de90c30bb208540c880b900a20ab405386af0f3e1b2437384b90d6e06a40d58cf919660dac0a8800301da03bc13a8cc504fa33543838ce5050e328267cc36b02ae03bc8a94cb382ce46f40c8805121860ab405384b90d6e06ac0d486af0f3e1b9c36485d9029a32cc67c8d3d1a3e34fc13e8d329a7f030405680b30ce219bc04780950026012420f84369a7b43d468fd1dd0cfa330a67cc07b02de477433e8cde996702e40c882150bb246f486182ad00a2029c25c86b7035206ac1ef86af0f3e1b9c06080b30ce219bc66a8cf91a3e4784699827d208e32cc8ef843c9a6709d413c81d51a7e170c6994cf9817202fc10a85d9218612e435b81a919aa02b4337807b053a33e40df82e905de095c2fd4cf9879612e435b81a903560f7c312861b09ae0fa41f28d951aee128c27c4cd58c4e186c1278349208112e68618213018202cc8e984b9083d1ade66a8215237a064402882ad014e1abc3cf86e70d921ab43ce869b0bb202b405f867106d60f7c0a8800301de09d413e83eb07d20f9435b8d991b2a33cc6bb82ed036216dc2ac8cf901da336a67cc4a30a01335610991bd0322014415680a70d5e1e7c37386c9015a02cc0b38cf91a7a44841b583df02ae000c076827519aa09f4024808e9a7b33e40b391bd0322014415680a70d661de438986af0f3e1b9c36485d9015a02cc1b58d3d02ae478c0018d1f04ea)))) (q (q (ReplayFast.packedGroup 6 0x29c357879f0d921cb48e0800507360e740ab815306f6412a6b9c44307ca021c028819d1ae6465c05386af0f3e1cb40a784591afa417c8e7d1c11b29417e1f28051010e35cc221819d232e029c8d986b10f1e1b84003905e9afb1abc3cf86e70d920674821909b1af946ce6a6867d1aa135f6357879f0e5a1b240ce8443016202dc0439043081e0dac2108423084a05546be8cc302ce01240484d73833a110c22e84611afe351c15880a70d5e1e7c36486e70e5a32d484d840e996b0ac405880b70842108c2128d73196a01248d98092a1f719c42ac80870cd236846958545239d077e313861b028b0d1c0a2408783be021c6b450a39ac643a467580ef03362e8605390a30261021e5d08087029243ec29f81df1ac613141fd8d6aa34f0ae42f185f707fa35ba8cac5e30bee469a882d105072e0e640a5916f80f2107a882c455029214fc258916ea1f7077c043845f1ac62e865d081df810e05240ef80c701a6032406a8d5906d632e403a9195235e46f488290faa3a70cf48e6c5c3167943ee8d785210c4e186c3348d811b1643ec8d28d4b00be0d3c19e9157167a170c6cd51af88be36028cac1df0192035465c807501a635640638149232a46bc8dec05d056e03128cac08708b646528d7c3cb0c46186c2d0919f8c46186c8cf519583be0354043846322e6362c1b585c3231a034c06a8d590cd2018c1f58a0104ae36620eec6c90dce1cb40ee518d879635e26c1c66f089617548214d798c46186c2d0427787d20f7c6bc41df810e077c22d807904ed1ae603c841f0742006420d866f056e031407081ce88230fec6c141df86d60674043814900a2077c221853f0962104435c8d7f00be43a467880ef02621b0c3bc86eb231a164c6c9844b1b1546366788443055a0524313861b0cd235241a781d7067a09ec40c905d0bb608cc6c991571aad1ae60ef836b08161ae28abc6230c360ae42f1915523291046226814a83bf0ab40ce80870292014405386af0d621e7c3c786c90dce1cb436081df082207746bf90e908be455c678441183be0ab40ce8051014e1ac43c786c1010e052413c853f096235ec35b9161082234d46bf90e919e135ee0a482790a7e12c4028918d1af51046043814904f214fc25882ad033a014405386b10f1e1b04357879f0dce0dac8b081d704f6102469a8d7b0822464a8d2d0fb19e5464e02891bb046608ec8ec4411857210426bdcd8921d233ea69ac19d1af5104613c8051014e1ab43ce87350292189c30d86690822319c6c4805f21d245541a78cfb067a2062633c0510bc617dc69a8d988823052413c853b0a8214fc23a85e507f6178c6ce84c51b1109e622f84631b11077e156819d00a2029c357879f0d921b9c3969193029607761b582ad033a19a4283909b0b86104413d883104f2108400181d503be077413e867902a2059c1c0807f1f82318c6338047012d175615d85d4a327464c0a5519f8572178c8cac5f70b39464e156819d00a2029c358878f0e3e1abc3cf86e70d92021c84d83e522f7052402891730a7e12c41e6517388c6366a8b7c051079945860a480511a8e43a422f8ce722af464c29f51558ce2117c29f853b018a1314073855ca2a708cc8a8c33d20b9430e2228d80a09f0a9c1588d409af703bc19e910e810f35ec0438d3788b236141f28d96810f35ec04380d51b2d021e6bd8d8f1ada021c6bd8da108a201440ce82b5014e1abc3cf86c90dce170c1b58d3704f6000c0a84d7b810e35ec856867d209d42fe33e8d9aa15b35a422c91c6a0b70e840708440a09f11646c483e51b35411e31185a09af7021c2828d930cfa35926bbc67d1b2534f619a8d48810f021c69e807908b211746bd4d3d810e365c69e819d1ad934f60438d8f088a035402883e51b0a164c2bf8d4d1b3e0aac69cc1d71a6b08ec8dd4a1181a60324657421585023f02043c08705760ae415080c3016a14140cf821504ef116420f83a104ee0f94415c3f11ae509de4158d80842b01446c58d571a92035422481d7046646ea043c087042a09dc03c841f074212e41f2882b87be35da13bc08704ed1a7e2a2882a842b021c282845d1ac9021e0a486710cde0ab410a807908b2117420d841f0bc6009400c8013074217940628441018e021c07091510c0616041048a111a6a1a7c6aa4215855a0854282819f00a230b46c580d50892029c358878f0dc20f946bf85931a920cf488f4ced996e0a6c66ac28319d9085602d819f02920144338866f055a085403c845908ba106c20f80c50bc6009400983a1018e1794220808701c2180c8a88581041228446c08d471aaa1124119904e9423067c028845307ca34e46a58d59045a413a10ac505033e01446c580d50892029c358878f0dc20f946bf85930afe35246c8823b21a5084e82d80a682970f946c541498426052406a8d0d0292035410a8669029606ac50891051a7a44ac66a8d6d1b1e36841b5919c99ab34f40a480d5142244143349047174a42b433e8cd4a15b08540a480d5142244ac6cd5049896204c2823c14901aa0dac6b44d3d829203545089105029606ac10a84b922561a246ca8a11029606ac10a814901aa44ac34484b906d619a42e188ec9a67368425d8cfa9423430c0a581ab029203546b486e99b3619f46cb45d99b2a364a0a5d1950293085410981490296342422c859323a5) (ReplayFast.packedGroup 6 0x83c688408784ae165a003c00701aa021c3348d6906d6239a415cd690c4e186c3348d4b068e0cd459d46b99aae113c6ad4215a2ce0e3c38d4007800e085404386691ad20dac1c78b8c842b001c04381490c4e186c33482150886111c222839b1b0620ac22c90e91aca1ae46a4482b888e11142218d7f00f2107c1d0882a8d730d3c67886b786d60cf459d4215800e19bc10a85ff07ca021c33486b70d722e9c10a82af00a2021c1f280070cde17fc35b86b9033a029c357879f0e5a1b9c36481470cd2312235ccd711ac617a422c86b8974f17a41b58ba69893410c8bf909b174e11b420746b7800e19bc10a85ff010e1ada10ac3e5000e021c0288669189234dc2ea91ad08c6117423086d718da35fc6c28d63014e0dac3578ba50f3e171433d86c90dce055c00180f301e2085413a4d3787ca31240a48d371af606740cd86d71ac643146754d7b87ca31240038d7b1a860a944264d7b87ca3124003808700a219bc15380a70d5e1e7c3648d7b0c060dac0ab80030afe464c6a34d7b80a20f9462482a7014e1abc3cf872d0d92001c043866906d6055c5d38005000611b48c9840f222134de028846308c21b5c6a38d63056208cc05386b10f1e1b846a3805121a531260038d531aaa06742c98d41209e21360eb91928bab19bc2ea46b99aca170c62446b78cd245d46af8ba50ba62e9a003c149000e017415b86b70886213469b912b214235ec6b884510d7135ee8508087029219a46ce836b1b02209c8aa4d37909a110c22684530d73365c6c586b90a7521362218447089611141cd90430a76164c35c8d7e8d6f1adc426819d1ad1213642686b7000e021c0288c6f225646a405386b10f1e1b046b490bf1af531be8d78c6f1a6e35a433e8d9c9a6f366c637c4611b01213635b8007056e021c0a48051109a465415780a70d5e1ac43cf878f0e5a1c7c6b48c6f1a6e14ec35c814b073233e48bd4c6f800e0adc35b884d232a42fa426c6b700a2213463382af014e1abc3cf872d0d6e319c0438d3708b645cc67c8d8a98cf118c6cb484d8d6e021c028884d1ad21adc85f484d8cd211746c58d6918de213235bc14918ce1adc0ce819b0dae33ac29f84cf238d1ade6338007056e0174043814900a20f948d480a70d621e3c3608d7d0d6e35ec6b88d6d1ac611648aa81531ac935ee15b805d010e05243348d9d0a7635ec35c836b174a209c2e191551afd36763348d851b4211641b5919d1b1d35f6028800707ca46a405386af0f3e1cb404386691b3a35f46358d711ac611648e18d649b3b1adc0034d37810e368469b8cf91b1d35f66338007056e01740438147029219a46be80e7018a46fc4134d7d8a4219f487d483b884a20ea6b9d09d037533e61cc91c0998319a45d18527173d319e1f28c67033a1b5c22f8d6298cf0f9463382af010e014433480a70d5e1e7c3968cc118d6358c6b8845908be35948e18d6c9983001c63382af00a2029c1f280870cde19a46be867d06d62e942e185d3174e17ec2c38d8508b635fa633c08700a219a4231845d08c21b5c1f28d6318da36146bf884d86d60ab45d280a70b8a19ec357879f0d921b9c0aa8157000603cc078910704e91b5e0ce819f1ad909ce33881b50a8a15643348ba304e6310210dc21b014d053e1559056800f001c0a78d6882a7170c426414f800e021c0a486270c36054c221814f0dae319c6c0845921d20d3c67c8d9b22260cf42ed8b7098cf11546cd414f98ce42846d0845508a243240a74c678886467c22c91d11b2d054e0ce8007010e0524028815318ce1b5c8cb80a70d621e3c38f86c11b3644148b08153000e319c0ce80510292021c36b9197014e1ac43c7871f1b36441429f84b10a4234d48d24c678c46186c22f84630b41054e0ce800702a61ba415c8d4b0562075c6334153800e054c374471d8b8a19ec07980f1220d054e05e819d000e052402886270c3611742308d8b1b2e352c6c083990562029c358878f0e3e432c1e68cf3028b12c40a2400782a6001c2218447089611148d39042800f054c003814900a21c7429f91a70962465c1f290a28e3b117c8e344118e3a1e7c3964153800e021c0a481530886111c22584450dae410a0a9c19d000e021c0a4805102a614fc25886d7232e029c35786b10f3e1e3c36486e70e5a1b041f284111af6458422c90e91a6a4262208c1490a7e12c41f28d471a6a33bc2638410996b01e420d46d78cd2467c15c805f22aa104e1b5882682a7001c22f8463232e054c1f28d4682a7067402880a70d5e1e7c39686e708b6117c04383e504f235fc65a85c30825001e043805107ca054c1cd80071ada358c0cf805f08b235948d391971ae2029c35786b10f3e1e3c39686c123820e5c00283fb07ae35ac25884cb026233aa1cdc449088a42ea003c15307ca0e6c8cb814f236611640ce8051014e1abc3cf872d010e0fec00391cf033a021c357879f0d920dac0ab80e900be052436b8d9d09960502003c19d00a2029c358878f0dc2001c19a821c8737467c15c85e300be11642fb839b1ae60674043814900a219a415880a70d5e1e7c39683fd1b22103c212836b1982209c07080c487370e6c6b9c3fd1a9d0e7607381c88737001c0ce80510562029c8dd86af04761e7c6c886c90dce426a0a9c3e5010e01442218d731ada31ac6b1819f08b211846b291971ae2)) (q (ReplayFast.packedGroup 6 0x12ec5d0441b9aae170c6af42e587ca1a2a16fc13305be175420d82df0266001c0a48cdb041e0b940d081a5174e284429f84c519ea0fec8d242e582660b7c20d8cdb00ee083c0a486870cd2059407b80e9209e0144342853f09621a8c6738d4902621af4361879d0ef21a6c35982e5014d1a8e16f81490d0a14fc25881330836336c03b820f0d0e19a40b280f701d2413c02886b90466434c0eb86e523261d5435186c505ca33c419e813685cb04cc22282e48d7304cc8c58ce923b208ec82e468582660b7c20d8cdb0d0e413c02886b91a82351c6678d4d224a15fc0538d4f0d5a092c34246b982660b7c20d8cdb041e1a1c82786b9046634dc8a88cf09a6f075c028919321a6113c3728cf70eaa0cf485946b982661ae2426d15319dd1ae635c884c99b7413c00381491a06342468080d30466336c29f84cf19c206848a84cdb800e075c68180d3174e344485a919299af140c7e0441b85be04cc2ea82df07960e6c1078a1102661a1c827841b1aae31b66a4915319e1284600381490c3618940d08197174e338c29f853b0e6b154426a46878292034406990c71421106e1cc844d209e19a403b814902ca03a41078051014e1abc358879f0f1e1a1c36086e10836339c8868130883719a403b814902ca03dc074820f00a2075c004802d19a23314119833d20ad0e6e00383e51a190b7e09980070292014433480b7017a030c221846308c234dc5d382df041e059401080e901ee46b41cd8d5519de335c01680a70d5a1ac43ce878f0d361b048438065025e351c113833104490e6e8228669016e052409982df02ca03dc0038463174e34dc2218051209e029c356879d0d360f94172cd371a96336c8438d5885bf001c23091651a1904ce0038cff05be04cc6b885c3215a3592099c2df029219c4337839b02660adc39a846500f2106c20f905b237904ce1cd8007029219a4636813300f2116420f8d0900460592099cc6d05be465c1cd800719fe0524028866908ca01dc107816501d20b9429f84b1173e170c6a48cf103ae0cf48c18132973f014467d8d5103420cf40eb9183173d0b961728d7d1a73001c2e18cfe85cb001c5d3866900ee05240b280e9041e01446d08b9f21421b0c3bc86b305ca029a636c39b000e052469c839b029231b429f853b07960b7c0038cff0c361894232820f09aa15446a285c3029535160a4820f00a233ec6a88d2b067a461a636c39b000e05246368d3980f2107c01183a1206a457a636c2df0796465c0038cff21b231b46a2866900ee05240b280e9041e001c5d38cfb1a66354419e910f05cb034406482e498db001c68a867d1a211cd6338866918d9119600391c487370e6c232868b800e33fc8b9845b0b86362a232c2df0dd20e6e22180bd016e0b7c003814900a2188c30d866901aa0f9469c8ba707360ab439a820f02ca0084074846508b233bc2cb8257014e452435883310d1511960038cff08ca161c6bd85c31afb19f485d4d7b87fa368a1cdc00707ca34e45d382df232e0e6a69cc0c3017a02dc0038cff029209e48aa845b0b8635fa1cdc0d5088602dc0a480510cd21cd4107816501d20e6c22c8d4719de0cf484f439b8886001c67f8051014e1ac43c786c1173e170c6a4839b19e12e7e0288cfb0736354239ac00719fe342468a8459226911d61a49148837306840dc439b867a04ba172cd2b2112330a16fc007029219c433482b90e6a0ae400381490ce219a45cf8d7d173e11d415c8007029231241f282df233e34e402f915507350b7e15c85e3000e052402e8593237a401c68480e705ca0b7c0b04d3985722e7c2f185f708ea34dc003814900a2189c30d919f00be45548038ba70e360d3c1078d011a260ac469c4c498ce219bc03b807500f2328c21e883b1a152e7e23a8d37000e052430d86690c4a02dc221846308c22e9c6bd83e51a1a319c107816519e6135c07484bb173e0e1c6244d7b800e118c5d38461088602f405b8d37029201443348d09055a083c0b280a719de03a435686b10f3a1e3c34d86c1025e35ec19e8d4698930e1488744758572001c0a486710cd211d439acd051ad201dc83a8165002a03dc39a8461238d11d669b82b9000e05243388669189211d46becd0d18db01dc83a8165002a03dc39acc6d018911d669b8c49000e0524338866907ca11d42c98d0900ee41d40b291bd01ee31b223ac2b91a6e31242f185f7055a001c67f80510ce219bc334919f08b211d403b80751a02342c689843d088a102411d88230712466a23acd371892467c22c805f07ca0ae42f185f7055a001c0a4805122ae03145d3839b01ce029c356879d0e6a11d41fe8d9088eb17dc2f28d370ba2001c67f840908ea0ff46cf85451a5134de003814901a2032406a8d25197242246864c49800e118c5d38461088602f405b82ad0292014433480a70d5a1ac43ce878f0d361b046248d7b07ca3434633820f02ca34dc6794d7b800e052402886691a12083c0b28cef004203a407b8cd7005a019409782270662452269bc0e919653126156800708c62e9c2218051014e1abc3cf868708c2117405b8d3707ca31246c54d37800e33fc0a480510cd234246a38d7f02ca075c20680e901ee00240168cd6941f0cf45074c6d81c2039c0c74c498886001c02880a70d621e3c38f83e51a1a319c10790cb19e52e9e0d081a519ee) (q (ReplayFast.packedGroup 6 0x359468e84b91ae2054c2e180c521be0b944df816b1961150e6b68d1d0ce215646b48545188111ce87483cb238a11cc6be836b21d2039402d866908a2170c4168ba5106214140ee80c51a4e1e7c35780a701960b9465e447386d643a41e580e500b619a46958689104e031486f82e5132e107e0b58cc28293368433881488373077c072805b0c4e186c1a3813f0036003c06282d1206d05262ac81b91b35051605880f10ce204cc0a481451af2117c26585551fb1104e19a8d508293186c0788623073635e41e581490ce2156422191c9082635b46a68da11a4e365c6ce805501b245e40ee44138a0a31bc0dc8d1d1ae215142e18c40837319a41b5867d1746151469541498bb23592099c0070c46186c3348c85191632641b585c3174a0e6c7e440f180b6001c15c814901ce03c48cf80c521d200340dc813318f106e607390ce8267001c3348fc908263212078c14900b6001c31386230c3611840788c79068e04fc00781b9206d03c6230846302924724313861b0cd204cc0788d6d1a9a0dac1a38335119104ce86a805b000e189c30d8c8b1aca352409983471a7a1c4409f878f001e1b8481b822720ad077e86f8eaa826734f48c740f188c24354221814901ce472428280f10f3e1abc3a880a702660514258841f0a5d051602d81de82671414221805b000e189c30d8c8d08e6051429740f18a0a118423184430e5a150c0788d691ac60e642078425196203ce01e8fd681e3110c23185430e5a1b9c364850501ce19a41b5909b105604cc5d2815702aa103c13e867b0b8a03cc0788167070210948708c631f81150e37386c90a0a001c6408c8518c2075c1b5827b0266055c38e815482930ae402d91c9000e19c433785430de6342c63c8d0d19fa039406c8149233e0314874807518921564688843d0812151441e4543a3921a748cf90e90afe150c6a68d8f1a4e365c6cf805503ae111434fc23901b246ea2a1c67121d215641e582b900b6001c33485431f9212e428280e506d6362c691869f0189150e33890e90ab20ae402d80070a860dac6428d691a3a03942a288490189150e15c805b000e19a44138ba31982031426580e51922150c646469da392118c0a486870d461a7469380d918cd1a8e6c580d91a451a761b586690a0a239a343cd6901b23472232c00718f60364646441f8a823f621cdd0e90b410b9601e80e500b6437c03682cd21c10b7e25890d080e7010c1308072837309842ce4149872205240dc91431a0906e6221846121aa029c358878f0dc2118c0dc822705be434c6a142df86621c6c69e8505066a35320dcc44308c2435405386af0f3e1b9c364846301620ae417882e90bee09f4099836b029735a46b183e31add0526221846121aa029c358878f0dc2052488f8d008293110c23090d5014e1ac43c786e10d5e1e7c37386c908c6189c30d83470292089c82b8d431a923534282871a8293118486a846301620ae4174827d02660dac88f8d42826709d400181d702ae35242828d4c8107118c8cf4007800e052402886690266052c682880700ee083c0b28687004603a40418d6508b2107c6b1844308ba116c1578d6d03460b92041c0070296201c682866900ee05240b280e9002a00840998687226e33fc0418d43235a170c6b882bb049606e40d18d6d04ef118c2ea41b980a206e4053424b889a45320dcc0510d5a1ac43ce878f0d361b0484680648107001c0a588071a0a19a403b814902ca03dc669907502ce04cc34391371aa6421c34e879f0d4e06e40ca8d1d1ad242246588425010506e6099814b1aa6001c4038d050cd201dc0a4816501ee334c34390870d361e7435e86ad054a03a402880a70262110c22784b10a7e35b20a5c133000e05240a58459037246b413b824b08b201e42028007029219a416f90431a120594011841f08b635f216fc0790292014433482df07360594343802301d2107c221845b05cb029c02886b10f1e1b041f28cf31966365a16fc20f073509de22e85d48373052c22c8007029206e4125cba708b614fc8b78a110742083c26382771a1106e6099904f029611642028007037243046848d4701a6083c42641b9829606e403c81490cd20e6c0b28023083e0f9422d86e883731164003814908ba45bc01183a1206a341c1ef8d088297001c67f82df08ca083c0dc82df05ca119433480770292059407b80e9004600840998687041e001c67f82ad0296014412590431afe33c466c802d2122017402886ad0d621e743c7869b0d820194098812f044e12c419886a284970b7c17284650cd201dc0a4816501ee04cc343800719fe106c156814b00a2092c34280a68497001c67f85c304951a8e11280c307ad092e356879d0d36014466f8d89005a019412585871b450b9616f8133029219c43378465041e0b940d0819719d233ec6788ce3211217fc679843d194217a485c42e582660b7c0a5919708ca1a1c10782e518da4302172c2df232e0b94232468588a23572172c66900ee05240b280e9041e34e45cf414b85be04cc0038cff08ca083c34381b908ca0ab41e590d90d0a052c334807702920594074820f055a001c67f80510d16029c358878f0d820b94824853e8d0b1194334807702920594074820f079643640038cff00a21a1405386b10f1e1b0434585c31a6604c2345c5c319f51a160288cf11b1e) (ReplayFast.packedGroup 6 0x32f410ac5050429107e334842514d62e6414185051ab5054e03e808500b243c40a9415581ba01540ce836b03ae19e4357879f0d921b9c13a827d21c2107c0b3815502a203bc6164679897235646928d9701ae464225cc445014e036c06c8d1a883f037487942e58a8a2f620a9c07d072619c4313861b0cde10f40c5815308c609e629d853f0aba131c0d9c34f0365054e334836b0e2214145c64085a09e06740038c81191a320c02a80db088a0dac0eb80a70d5e1acc3cf87790d921b9c389827504fa0a0c13f8c7318fa01d402380850e0e037c63a808f01da059c0a8408586d6067400386710dd2118c29d853f231e157419e84c718ed01f603e80851a0a47146858d0d088a0afc8eb8d01000e31e40c880ad0172054c06790631945054e15880550472466a042c08504f235c403e8d431aca001c6428679079602b405c86270c46186c2e18153069e33ac20f81ab236e0b943388cb1031605ac19c898c88e735a46b286710cde32c421e818b084a05ac4db441f99d612e419c8b7082a7001c64280ad0c46186c0d481b102a61af21b4c01100d909e68e4808500fa43346b78d691a8635940038c85015a02e413c9063196109e622281d700aa06440678239237504ce81e8d60810b01f4313861b010a465c0998d4904f20d3c678833d1a9201546c981910cd20dac0eb8b3d0cfa176c6c7821d03561b943aa86a3186509e604281331b2611cc03e413380fa09e40d586270c3604cc1a78085015a02e41b490630c4e186c1a786710cd2062c1b5841f0b860e445c9441f8cd235446958cc319f60cf40b5898684f3189c30d8133069e021433c83cb06d609e434f4133810a19e41e5807d015a06a40d8813321be1a2401e841e8d1302b405c806a883f19a41b586891b3a19f44cb841f1a551a2633485050d12349c65e85c302d6267234fc669167a2cec2e186888293141433e8148810b19e403e8191219a02146a48d9100aa0ac434f8cf101de0cf48c246b7867a03bc15880550cd20dac0eb8b3b043a14a435b86e48d3f362c06080b907de0fe46ba8d8d073e132c1eb40858c4e186c34f834f00fa02fc06085e3032202b405c8007239202140d581b306d61ae46738c811a96346402980ef007a111406c80a70d5e1e7c364815102ce34fc16c806c8d7306ac19a81d700aa064405680b90ce219bc33486b9167a2cec10e843708161b9402487550d6a029c0358464836719c43378669087a062c1b586b903660cf46a58d190dd632aa0d9c66919c633cc3758ca0810b189c30d869f069e01f400381b3010a1c7438d80f31f911c7606080bf0bc606f416e8d3e810b19c43378085087a0dac19b86b88d3f01f40d891c922ce1c746a681d70d3d1c760d4850507221c6a34fc055036206a4866819123aa349c6cb869f1b3d1c463348cbd1a4e365c375c16b084a264a374c6710ab2001c3348fc91926323463d86c38a8a2e8a35cc669167a2cec2048b368cf3186c03e80c1233e411a239c1b11b290e6e1b591cc86d30dac239413786d20d8c33c8fc08267001c64c80f18cfa324a042c66f0ce210f43348c2d19e632842128b99070a2d4a041d0e5010901f6311861b00fa020c8e2819d03361b5c1cd8cea810703c468281a1174e020c67040f1833a066c36b8ceb010743a4041407da392001c313861b01e20d3c09991c50d7201f46428d651a8635c467580e50b860ce409b46bd800e32141e5805f097201b401f803d21b644844df413781de01540038c850796017c3348b3d16e2053425c898d08be14fc86d84b1026e1b0c3bc86e320ae089c036407da39201f46a48cf11b2601540eb80ef067a19f46c7821d08be14fc37284b10d6f1d54362813680fb189c30d834f23920f2c1b5847301ca01f4209c3350d6d09e613c8d9d0cfa104a13cc505185a0cf46a6407d86d619a440b881916762cf420585050d16170c20680ef1aa2368413c81d70a7e12c469a81370d861b043bc878f0d1a1bac365800904ea0544014807d04fa059c0478cc28d7304cc6bc46b7866e339a34ec26100d911ce0038669190231dc8e98c9885cb00f4036815384c21662099c6270c3603c41a780070ce219bc15c81530de634146858c791a023384686805901ca0cf41728461018a01d40998c4885cb3404670833d0de61714632861b0cd218940418d0909ae344425d8b3916ce06e633d836106ce335a0a9c2b90c4e186c078834f0ce219bc0a9805f079611842bf81b922aa14fc03a84c5087a0b946b48d6f07f235aa172c66906d6206441388311046102469e41b98572189c30d834f0ce219bc0a280e5018a01d421e81b91aca12e46b4883b196106e6334836b1032209c4188823185a102419e8d4882a7189c30d834f2392189404184d7028a054c6b28d431ac635b467584bb0a0a0ce45b341538c4a186c04184d7233e19a41b5815305ca30b40dc8d491afe363c19e84bb16710b9633488e6837319c43378669185a14146a6833d167a102459b80f30879054e312861b09ae110c86a86710ab206e4616815301de35246bf8d8f0d46283a0dcc669167633046a6833d19ed054e2218505185a35346938c6701de0cf406c909e828b189c30d834f000e19a46408c77190a3f2435b4133887a102440d40f181e24714099814501ca06e407891c5028a35e487483cb0266039402d91c908e6))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc0a5807d056e021423185e30bee164c0998d8b1afe0f8c6c8413380fa0adc04284630bc617dc2c985d1026603941b5840f04e60b7c25c8d2485bf039412a805d20ee0b7a25ccd2107c634a2207c59308c619a402980570f7a33bc0d891bc84e70b2413942df81b2032c65c42c9889a430a139c2ad01ca09540ce805d014e1acc3bc8713231e0cc41b491488267001c6468c8901e70f8c64b408580fa017400386d7010a32146b28d1d1ada0954072844f0a0a03cc6b882af0b86212c35e8d6319f21cb43cf86af014e032c83b8cb081e735b42278007190a039412a8d1d00ba164c6b486871ac609cc02b8399014e1abc3cf872d081e108c099408580fa02141b580071916039412a8d8f1a46017433886690ab2362c2a28069007e00f486d912113310216042839106d61ada042c6d700fa0adc334808501ca164c0ef82c9055a09541c882e905e209f42fb839b05be03640798d26873719a46cb80f38a0a03ca16fc0a70d5e1e7c37386c905be367c1f18d8485bf14141b5916d0006055a164c44d1a3d077e33885590cd2015c6c28d811a420dac2a28828826f19a469d8d1706d61414361408586d61ba203ec6270c3619bc03e80851a0a342c09b82c903be34542ff8347071e0e6a0efcd031a1a06ac68080551a0a413c231853b0aa2343c0ef86b90342338487483e11a110b26042807d1a2234145d38d0100aa413c6818d0d0ea2077e358878f0dc23404682912f066a2b4209bc0851a1601f4682904f1a060e4c67e813703be34546818d050c4e188c30d866f0bfe34342f485070b420d3c13cc1b121d1077e6828d0103be111468641df81ae065c02a80a70d621e3c38f827903be343213cc0d7032e015405386ad0f3a1bc416582c9046a344c0038c7900b21bcc334827105062e5465180dd104d077e23185e50bd6178c68980bf0afe14fc16f8d08826f01f40428d0319fa035c68281971a0201548278d11216a44bc19a821a810b01f4042813703be0e3c0d5800704f232120efcd531a860e3c1188d6d0dae001c64282a500aa35a43a886b10f1e1b840ef8ceb0672415a0efc0e303bd04de0428d4300fa354c15280551aca34740c980d7026e35c489c80a70d5a1e743788231229e0b2a0a4c6471f8104de6a98d1d01ae064c1c98d43054a015411881491ada35a46a98d1d01ae12e435686b10f3a1e3c378871f026e0b2a0a4c669089e14148298b8d04e22f7209bc44508c617942f585e31ade02fc2bf853f05be358a042c07d000e052409b81ab010a322c1c7827981c6016486e81c6810b021403e866f029217fc313861b071e09e41a3839b8736141e3348b95070a2d321cdc5d3228105563348154857b19a466a8cb884f3413c0ce8d5f1aa2366c02a844501b6029c357879f0d921b9c0038c9901c606748bf81d704ea09f41418cc321c21c1c0b3867919bd08562838fc0826f02142ec8279010a01f4313861b057a08546a68c71068e0cd409b40f1800e03c213cc07d071d0526042807d0c4e186c334839304f205246a48d771b1e06c41a78cf1067a0dac59a414984f201f4042814903620e6a09bc71b0a0e19a409b91408737189c30d834f0726413c33482e50e2234646958ce3067a0e6a388c71b033a035c8a0840b0d16014c05386b30ef21c4c2e1819d1aa20cf48c746b78cd22e345c985050b86368213cc07d04f2001c64583930d3f1c4401e80dd0e3904de2e0813716690af610a8da084f301f41c980850c46186c15e81490836016413c807501ba031422f85a0883f17ac6d1427980fa02141c982e50cde19a414d882300fa02141c982e50ce20dac34f81490c4e186c13c81d700aa413c0ce844308be107c3cf86af097246346c0441f86d61b9c0ee82750506330a20dc0070cd232640aac5c306d62e4a0a4c07d010a0e4c3448153209e05540a48d4c85cb19a420d9175172506ce06d9052828b19c468d8d5b0a0a15641728d58810b067403e86270c3602140a28d49036606a40d5834f19e21adc6c741b383ae01546ab80071916030405f85e3015a02e41c98d2301ae1c448dc8827046a36420a2c085015a02e40d981a90356107c8318144883f01f420f41b3810a030405f85e3015a02e403e86270c360e4c40c81b1069e06cc1b59063000e19a46408c77067a2cd2413c03d102d06ce313861b010a02e405680c1017e178c40c81b10365208e66a8caa903301f41c9866f02a61a2401e8603102f16e4036408580fa189c30d8669010a0dac1a3838f1a7a2cd23a8c0db0892029a38ec0071faa322a388cd570cde19a467646eb8d66029a344c6710cde19a414d818b06d61a2434f850519aa32f234fc66917191a263348d1b195e356c0b58505132d054e00386691f9203ce1b58b8c810b01f4042868906d6054c0798d411a9619c43378669053610f46558425050629aa344c07d010a054c34480f30d3d1ae622291088d3f118c29f84b10a761544290904f0ce219bc334829b087a0dac34f8d5919720a0c5388a6d081229aa34fc4450d3e32bc65d80db1a6a32841f090f88d3f0dac07180590cd210945358283050e44a4697468980aa413c0ce841f06d6075c10a8d97088a038c6ad80db014e1abc3cf86c90dce09d413e90e10e0e059c66e867981da054220fc6710cde19a414d843d06d619e420f8d591b2e0a0c2828a6c8cf3) (ReplayFast.packedGroup 6 0x4be03786710cde05fc21e40a78e3619a46348d5b0b8a140c59a836106ce19ec7e04085841e338c67480d7080d01f61078147105e03c40aa80770ce2184c313866920ea059401080f7031e0cac046820c80db01bc034806b00de055402c807d015a01b203ec06f02aa016403b86710cd241d40b280f72072063a035c38f000e321464182a7010900e61c9820f010e189c30d834f025e089c0a3826d209e1c6c205840d081205840d08039015a01f468d8d191a2e0cf40eb90570dca1d5435a868f014e03348d880eb00d501f60d0904f041e021c0a9817f00fa035c05390530d5a09f43ce90e10daa46620a9c153036e32a482941b7995e34bc1438035010500e61078087209e058403b866902ca03a407b81b71a32345c665833d03a600e410b800922b21b920dbc66900ee059407b907502ce0684827820f010e01f406b907c80fb021c6a08cd11a5e462c0e9906f00f905861078ce319d233940cb80d7026504be0038c85190604bc1538393010904be0d3907502f6059c844820f000e320c63b911b18e631d41538053034200cc14180810d4e1e7c35786b9191903ce02b883719de164c3454085841e001c641910318ee31ec02981a1010a31d407580f3035e324c22780a70d5a1ac43ce878f0daa1b040dd812f02620cc4291871a81e7001c1078c7700a641d40b381b70db21b6c3c787790d821acc09880a70962110c227853f192502160038c8318c219bc334817f01ee31cc14d903505062a0453d81af14d217140dc8c9280fb03ac097406980de051c0348085044e299412a807c810b01a402e806f041e01dc313861b0cd202140d38165004211d2042c06900ba01bc10781470c4e186c337839106920584417904122920a7403e801101c201b203ec069000e322c079808480d700e4004406980de083c0a380070c26189c30d834f00fa069c844907502f601a40358807190a350c6588cd304b644f41958d3122ba0ce40ef406b841e051c41781a7211201dc334816503ba003c00a80e700d5077e1908a4280d319a4037807700fa069c0b2800f002a039c10786270c360d3c00381df00d232120efc66900ee069c0b2800f002a039c8448147105e083c03681dc828b051438d41dd800e19c43378c81191631dc19e88d3081210f4466407d80de083c043814700fa201c6b28d431a3a06540ee82270672350c8e490570dca1d5435a8d690d0e1b720eec00703ba3212078c0f10e3501f6037807d01ca05547ea41dd82aa03948404155807e01dc33886692289052e59a827114b103c620480f1066e2d020a2c409168104de0208fcc81e3339c19a8b40810f014c02a8ce680fb083c0038c81191631ec63b82b1032e0cf403e40858b86326203ec055000e32342328445231101be037807d238a164c68485811a1a0f8c689406f80fa001c337806f010e32146b280f11aa604dc12c8251071e34c414c827f14f614146b6814b1ae2170c0424137810e01f403780f11aa635940038c8500ba189c30d866f071e04dc1a481551ae2170c0a28d31053209fc11e89dc828b001c0a28c8482ab001c64280e300ba0aec1b4822481e3001c0788c84810f021c1b5838f0cd2237a0a5c2bb225904de75590db206d021e03e806f026e0abc04380f184aa039c02e8070810f0dac15b819d00ba001c311861b0cd2322c64c845101e2170c0d58ba5106207748aa879f0e1e021c0038c990b8619a4500805d0c26189c1c5833106a241041948adc826f01f403780f3029600f409b414b84aa160407382b700ba189c30d866f02960a741768137002200348a483490bc206a4062414b84aa051602e90b081e7164c0038c89191a1604079413784aa039c85240859ae2354c0038c850cde096412885fd1ade34c414c85e704fe2af2037c06f1aca01f404281371ae2170c6a983930cde17fc6b485e917d904de1258d1d0326354c06b91ad0b26358c02b80a70d661de43a98c6b0ce219a46b485d508c615646b685050a8a150c5d1852f0b8a0d941b684b480df02141c9800700de1a7c645409f83c20822037c13700fa02141c9809f00ba0dac0a2868521c60dac338866f0cd210f40378825105a1024410406f8cde01f40428393013e01bc128829904b2089c09b819d235a052c1728155083e0af2037c07d010a0e4c04f836b028a0174037414b8296054c68d80cd1949054e06b80cb195d052e05386ad0f3a1a940a58d1b1a5e32bc0b58035050e02020a5cca9058d0516338866f0cd200fc01e90db0086448421f8997133a10244c9413780fa02141c9809f235a175405884630d12051401e86710ab2164c0ef82c9033a0174036822704a20e6c09b80db026709fc829409f82a609dc20d4085810a359403e81331ae2170c0038c8501ca095468e805d20ee11ca042c085013e052c0038c8b00fa04cc6c9819d055e19bc1398d8b0d4617ec22582df014d052e029805719e209e46bf409f826601f40a5840f06d6027c157866904e6179425c85c3174a07743cf87770bbd12e68328d2a881f01f4099814b033a0abc337836b04e617ec16f85870cd243640538057105a170c6c442df8d661de438980e504aa067402e918f0662205c008914884e7039412a82b707220bc20a5c19d055e001c3348c9908a2170c1b58ba5105a07743cf86af08ca029a099c08500fa0adc23185930bc6)) (q (ReplayFast.packedGroup 6 0x19d23c6c4d90aa91e2e0e183908f0f1d642a4450d8a4a14323c1c47b0ef31d2c3bbc73b09291dce33084ae8edb07fc3854769876615ba3b3c11b07111d862748493076611023afc11d06591d5616e83928ea70c141b4475185ba17fa3a7c11d065d1cae16a838e80db1cac03683391e5d1d0e08e840a8e7f11ec2874733996a45bc1d081ce8e631ccc0cd87308e671ccc75681a31de11cce0d0819d034a3aba398c19f033a3b2a397c0d50192034c73c438b986602141c5472d8a2e063a01ec03d01211cae0368ec68e53173421f4727866e4182081c103060a0572039c0e500e51c7e07b81a702f6057238ec20704120c1c195421380aa0ac40ce82128b1316242c7862e8e37039c3838181008a0a4c14780910dca1c6628c902e8e2b146c33a471387560ea431746ad81ca1ab2388c1270a36062a387c48107351c363a585088d671acc032470b86063fe2382c6fd06491c0625286748df306c409f45f7857217dc17646f3844e4202374c5190ce91b9e195820a8dcb048c09580f91ff11b860728fd48dbb00b403246db8d760f1a354c39f06cd0206040810f0cf21aa236cd06d15a10d661ac814e8daf12e437146d3873e13141b343c3873e0f0a368c02507891b260f182088d8718e433a43598dc612e41ac46c1804203fc195820c8d7b0e7c1e346bb874a0e8c3174295808e0a5421a80928d73019483584648d6f197c2a446b580823f52359c69b21062b420aac04502a91ac632a8346869b089c81f4345868a18841a646af80aa46ea10dc05504351ab601f8fd48d57065484946a7854e0b2a227c44f21951a962d18ff68d47012c7fa469d80be1a7234fc3fb1fdd019602880648ae718cc2b9421780aa085a1e6c0570799087602a821c8433015410c413180a604c209ac05302691a3e237842a864b18dc19244998c6a126224bc635092d125631a8494892718d424945758c6615d22b7c6330add15c631985708d1b016c5c1468b8f2e1e2a344c7970e851a1e3cb87268d0b1e5c3b3467b8f4a1cba33cc78f0d7519b63ce91a08ccb1c6438546638e321c02330c7190da5197e3b0875e8c271d843a7460f8ec21cfa2f0c7610e65177e3b0872a8bb31d8436845d58f061dca2e2c7830e61150e3c187288a5f1e0c3b444a78f62129a283c7b10ed90e0e3aa838289731de438244b58ef21b6a257c7ad0cd912b63d5866c89571ea433644a98f1a183a253c7870c1d0e0e386838280131a3c00444758d1a00220bfc0d100a205fa239c36b033a0ab41c5414f80aa053a232c0ef00a6422a20fc0dd007a420220ec05d2291106e28d901a88271934331409780ea025a049c07501250cb631e832c844b0174112440f80f21072205c63b095104fe02d813e80e30164038409180ea0242047c075011d025603a80948287016c0a1414180b60502203c63b095d0f5e31d84aa873718ec25343898c7612b2195c63d06550cbe31e832e86e318e4330436d8c7219921b4c66906e1057e03b815e82bb01dc0ae416380ee058a1b3c05f07ad0ca6202803885cb001c88a42df8c96197a164c63d1fd10b1e1d38fde857b010c7eb42af800e326213cc007192509de0038c9084e7001c646426d800e322a12dc0071911092e0038c86841f001c63e41df800e31ea0eec00718f106e60038c84836f001c64b4155830205520bfd11900c905960d4816180b641c20aac0df00ea02440478fbb0391054e2e682988297035c161407d866a01f20a2d0af0dcd04be0208fd681e7173421b40f1835615440e440a7835614fa043c233236902163aa871480fb0ac402a819d235501be19c905c80db0cd419b8eba80d7001c63b8339190101a62938a9c8073001c313861b0cde19a40378147041e01a41c78349105e00e46458cf12346016459a806b04e2296414d8299007a0374842406b8c4e186c037820f069201a41c78669007233c48d18d571aca2cd402982a7028e20bc6a4913100da348c0d39089196e0334035406d807201a46ab91311a920e3c313861b00de083c1a48cf1234635943348b3500a60a9c0a3882f01ae01ae82b8271211d00e603781470c4e186c1078349105e01a403b80070cd200e40d3908920ea05940b3817b002a01ac4038c851aa632c4669805301c60334019806d0b860a0c6b880810576164c12586a9018a358c3c784630e3e432c6b6406d80de00e40d3908900d632c483a817b19a600cc0a3880700a601a46a981671a860ce411882a5019a415c14186aa80d701bc1078069071e00e40d3908920ea05ec0a386270c360d24417871b0816102403691ad00fa19c4337833700d501f6337829b0cd233a46628ca10066033414180f314d20e24041406d80de051c313861b041e0d244178069071e00e40d390890ce219bc209806b887a051201cc06f028e189c30d820f069220bc034838f00d601b41138039100e34746a98053032a01f46a18251235a34c42e1827f1ae2092c854407d828e201c0ca8053105e19a419c82a5168e2cd42058271215100e6036822700de01a403581470c4e186c1078349105e0e3c337871b081600e412891ad053201f43348337029501f610780f302c100e603781470c4e186c1078349105e01a41c7871b081601b4113806b010e104c82780f1007201f40c881af010a029c097815303221be468c41538cd2035c82982711669) (q (ReplayFast.packedGroup 6 0x28404d86b2813b00b411b86c51fd641643508ad1013a01926b8c62d069535be1279168842f074c11582168557075c1554d6d97120dec4d14d6986f626926b2c3bb1675358e1bf838114ad3586289840a9a7324441dd891e8d4b0f946a341db83b61a9234fc1db1c6a1a7c71d41db9a72076a6afc5b30b6228f26aed06d026903760e982b1042d00f606e803c9ab718bc35d8d598ace009a6abc63f1f6a19fa6aac4e92051354e15883350435354607180709a6b145c69a4d4f80863f52684c0e51a11353628c83889a970f647194d4988f6124a683c1d31a0d1e8e3d1854e9a8f351c1f883f71f35351e7c683fd1f21351628d87969a87140427f851909020e226a0c3d91b9134c61f18d308b3f167c2004d3f8c5a188426b4d3d9a7a3e3c1ff8f909a7b0fd41fb8f9e9a770f7c1f583e91f2d34e61f483e507d63ea2357c1d70d5d34de71483db1c3d34d62e586749a0f08a46834d338946349a421c0bd00b20064194d16f04db0ca4136483f9c56109c6d84839907e20e41db884283b7076c1fd83fd1f3d076e7cc83ff1f3507660ed81d9094d34c61ee8e189a5f18f47e3459f8bbe1e6a2cdc59f0c3a166a695c5190f2d349631f867e8f5b17343d64b9983362e62686c1f70ae915362a68d2b06e234346924d2b8a9a16dc6904d2980be34a41f283f11d2d34a602f80591b720f646db4d278032002c1e34d2580be01646928fa107fa389a692c3e507c638fa691c64d06e134863f684710ff1347e23c84929a3b193c6874d1b8c9a017c02d848109a9343605e80b90c9a14f23e9c05f00b6016471c8dcd0966389a2a6ccb30a9a136405e80b900ba01642dd85b70f863434209853d1c6608dc7a546b78d6e1a0a2a6c4d9017a02e468c87cf0fae0dc4310864d0fc614f43f6805d00b632641c287d306ea0e440a381b50a9a1d643f3874922d51ade35b87b89a33193c1b84d178016005c2e6820c9a2b0b741044d138f9e1f0c1a887ca9a2314740914d0f80ba016c181834a9a1b1fe43f687f30fbe342e66d87869a1309840384d07854a1aba682c30b06e9340e0e982b304313406021903e99ff065c83e4cfd83d2089267dc08f1f8e024a0abc50502ad33e606f817d011d33de07c8011060e0482155c2ab043933d631e8fd099e7062c39680f7206533c625585d50b8d1d362ea874c99df2304439810b123533b63df87df02161f2a675c6690ce933a62408ce78caa18ba672c3b919c715842b74ce18a2e156266fc3b70b5615ba426c525109a182430385c720aa19fa426c525109a332a66ec63f0cb9336e27385a719b30ee43de448f8c12123c2b94cd78ade10ac66ac5e10ed5334e25585c5085d334632a84d0904f174c2b088270b8d333e18481170659332e2928508998b1734046829a99871df41c782bf0bdd3306342877e997b01d416a8cbb83fe0a5a65cc3371e091f263e487d4996f3b3c19a8ec29967192c80c4cb19e760ce476a4caf9d6a0ce47834cab8b6e0dc2654c46d0bd932962fc838e9947328c73284231cc1328e21284271da93286325837099333b2c19c8f32992f11bc8134c9388d61522648c1c907213236279881898fb145463e4c8b877615ba644c3bb190f12a4642c60f0925320e28e843c8f931f2413887f699030b8c1c74c7d8b9231da63dc52f0dfd31e603a82dd18d131ce03a807718e5204628984ef0f2d200e257866102ed200640081ef03ee200a400c80103e2204263bc07900ea10f263ac5610ae131ce28b81c3031531c62d485708f9b11ec24a47418f821f3408587e08e23198c3a0418780ea006c00680770e22061a637c07500ee399c1418eec98db00ac03245778aee18ba635c4ab0d2a17b2634c5cb05351e063c084aa98cf12ac297856e98cb43fc3404ba183fe0a720b9c17317423a340b78e6a82e705cc7754c63826e0e52630c60f09293126292850a985b01d403b8673031605940c64bed803602cc09f46978d2e12525d3c68b0f692e9623d87778eee1e9a5d1c821092505ce74581731cd12e860b4816b1c9d288e127809e942b0124049441594460edc50a44119f62138c29187490eb2152a1ccc44d07320f342088414973f154429e4b9981de28425cac2b1034a435a5c1c0e7035603125a6c023132e175c0914b3d967a381411b8f2a967b092411882471bed1ebe3d787908e87145c27784810e852cee2b08572907f0ed41dc883e967310942118e50966f17bc34a8798957b43bc2854a6d87f60fc476b4a6b8096049a532c0eb01de3912508c0531741283e0278026932f1594329862e932702c405785e2828b0a8c161814504e9239e2f482ca909b184c3dc874d0baa174c2e386050cfd212e14982f381c2024a175c2f3015e0baa424c391030619d22edc30b06d114ae29585db0cfd20f628e808d031d20ee2d48b2c906f11c43bd4831866e3af2180c47909b60c0424a873b0f6920be310832a905b144c33a415d8a260e6a095c0f702b90496095800f024920ae2e986809053187c80c48278ade1a143b843c983d63fe21e0c3c100260f22412c4ab10471a542f848218c1e12b240cc64d2031205e292854a900f0c141ba47bd8e721d942b7860909251ec6182832c8f5b023422047ab860a0caa3d4c5d10cfd1e9632a84d68f3f19541a445fd85c617f23cec48107ad1e5e240840a8ddb141c376478f8c7a) (ReplayFast.packedGroup 6 0x2a9c3c18aaea1e72ab47da8ab4a1ab18d46288fc3188d432e0fb9088a12317ec2d18d638c6a432a3bacaa70ef22aba0b8c167080a1dd48788431212215848798d6302e24352879c635080a1e9c67886850ba2427a3bad091077216ac275909282e30e04526877502e2184c26c90f321f714542aa509182ce43c4218909107022942848d0f10c6a101484850f987764272879ca4d1f6a293a878c16721df32d420780c1004643a60af8372a1231e9c3d0873b0e8e059c58c847b1f6a2c8428a855509b233bc24a4cd18ac218cc5258af307024242550c37f0216334455050e5864a438e17a8368a137426c3b550e185c6180286fc64f068d43762768c1aa1b70c2c86cc653069543562e385d10b6e17ea5d1c6351745434e31a8e65895614bc73246ed8ac22cec2b883b30b4611042fd860300f6174415f85c70dda0a32868c35311b117fe17185fe9703405c5c0509fa13e3392867c64f2169433631a84eb2119432e2758e8aa193194c65550c781423392862c6350f4e1a14861c5ab19c943062168cd50ae517562b0852f0baa338c85085c6a17f176c6cf50bb8d0a02842b850b9808e025a848d0910f4d42be17b8148980718841b8497592ee25fc55b89751806168c2d6894f21330b8c3014c0392ee25fc1dd85610ade0a2484c4ab7877618d425687a70bc21a1421682871ac91c16085837f0c6a10642028aa1215e1c12550c635151a2adc55f83bb095a183c24c849709b211dc23c903b15412dfe382807f095a17841a9842d0776176c5bf47059806176c3824cd182160dfc31a8a8d156e0eec25683530c1e298c24c849709b2137c23b8cd1154142be03f90aea16b16f41b850b38c6a07dc84483250c1a42c632d8494a15f12b42f083b5085942b61be8a7696af1a146b24705951a2d5c0fb82f70e0935e63298d78a14b294c1c090a4a153041c84d50a58c6a294c5948afb077601fc25685e10859428e2b08cde98f731ec1924a1383d607cc14c82d91425282e1ab8a0a9aff35fc26850a18ba2427e2d185faa13b15bc7df8cdca137183c24c509999aa10b2849c7bd1cf142463428cdea11f16dc7e44821904212623bbc4790eed42362d58e8aa0df19a41858996a043149c81045d98bb212a2218d08708620a6c14e82d906d20dcc188906f0415404e809873ea117051c1b950898ac243da843c669210b19d430c836899e3158467850838c96168283ec0790bae0e6c20583a1022a009a83bc6450a5244026c4c079004e04846c4507589da24e2800c54b20021972733ce6715d941c6011916e9857149c615506f801e004c0af80c122dd1d9e28c83bf0ecd41b63188633165920563188637102941ae060813e99e7070c67950658e921e1a831cff518a9417e1ab8a08a0bb1d84574505b8ec22f8a82bc013041541562d58cdca07b006481e504f85aa0a7a825c487004d412624c84930642123a823c51d0cd21b0c4a450458a9612540da81071079410e1d987aca083181432e503d817a45ba3b0c47b0a3a3ed43a5873b0ec13a361dc8f0695bb3a3456e503b8c9a134281cc497206f183c3b54fd196063f44584503588f613a47da8ff70e9540be2d8865c8ee30d240d680fd02bd05c623d87710eea1cec3098170a05b16942f7501b88ba178a778cef119b940567f4873e9fef1cec18f84949feb3f0c62547799f6a11ec27487789fdf1e5466e41718e7e05c424a4fe9828e0dd23c1c4e70f063ed27efc4710f453f0e7e18fb49fbb0bd41ba4fd98efa17b27ebc4710bd93f46585884d160931c62b08c709f9b0ee42ba4fc98c96165a7ddc3710cce193427c4fb588f6332a7d0cae715c62ba45788f3388f6332c274901319b91226244862e8d3f071c2ac41db83b61a7a782c47b1e0a1cfa797c9ef06aa2b32783cb1b16462cc423d84e919963c1680a84929de30ee43de87929ddb013c1e34eeb8c22165a76bc5bd0c053b3e30c83749d9711742ff4ec786ae2242761c3b91ffd3af61b385a09d77136480c4eb58ba640ea757c6310c6a2c324d4c37f135126661bb837f13313ab61a98b769d5731541a98b789d2f13744924e8d86ee0dfc4ce4e8b8d2639e63c98cdc9cd7260c1bd8ade9cd31a147324e6786fe26b2732c3b9167522c61aa88b09c0b1e4c32e4dcd95ae0dec4ba4dc986a60d5c43f4db995c60dfc4d14db78b4e33926d8c4710be1368e23888249b430b741c74d9f86a62d826cec92109c624526cdc37706fe2642401c63506fe042c4014b4b86a62d2a6cbcadb06f625fa6cac4e909b62c5256ecadd06f626026c9c4e9118d33ce28b8cf299f719a467d46c181ea1b02037c23700dd239e06d88e6972b01545ca4087854a021a69ec37b205934c61f58d309a7734ec69e484d8ba621320abc19f02ad33a631d8ce8973f06ac5cf472783421c9a353c0d70d4d113e02b844e8f5b14743d64d918352050234ec0e50d39001e0038fdc9b1f19a40b1802320e603046c6d16f0071346e2788d1a9b17013c1e24d858b9617246c580b11b09362e2e48cb49b130e841c44d858126004c2074d8388b632d26c0c6210b411b4e22f86d29aff18841b44d7d85aa0e4a6bdc1c319c135e6185834698e307cc6384d778be206d415f83949aeb13d480c46c58b763282359c3b70ae902862d18370813b0edc2b7409b8c561672016c339046e03ac016809d20c2)))) (q (q (ReplayFast.packedGroup 6 0x11d43b082d91d8d11d665a845d0ea223fa218c9bf1af62f7218dc03b0636101418c843108ea0e5c62a447588ea14ae6278bd9156111d631f87a888633a3459443198c6a2aa458d8c45189631041be81f70c7e13a43bc84ad095610c4307852f0632412424785691f8110c65548b1b189631041be863f1aa90e5e31a8b77157e0df47fa431b80760c6c3b082dd072d0c6e65a845d0ea20c6a1cbc405007605c44d6808d17ba416c823431b880a2f745f18aed16ee2fba01dd017007504363ba810c84df19a47e3410f88b20432084c45919d60424086ccb5081e117488041098a3a10c201dc26f02e200ec0868775080a32d420780c108ba008c1cb85fb0212043c6bd89bb12de282c4e5410f8cd226c428b90848213168c087810905d335ec874410986be0422087c10f1af626cc4b28a0b1379043e2d18635134e145c2aa84d91d160df453d410d807609bc0b88405021a14542ac855509b20c6c06180b108ba3b2c2fd810f130a070c2dc82e8821f043c45e431ba2de1ccc00980df19f633e4767410f8cd217ec2d18cdd0f2619d43a486192029043601d826f02e2101465a840f0162117401180130bf6024c2d1810d021e05464c28ce103862bc2087c10f0a2e155409384d9031a33740a39012821f25d44ad410d92f635ec573403b84de05c401d8617080a32d420780c108ba008c1cb85fb0b461d440868bdf08f62fac5e089b10a56145c3c6410d86be043c084c10909b2155428b90e8821311ec31f86351d1633747fb87930e961ce4284873f092a14b40868109063605443c486cd0ac6158441a8474821f294c26c85550a2e269a01dc26f02e2185c2028cb5081e030422e80230bf6168c87485170aaa136401d8b2d163e2bfc23d852a80771c1423d835f19ba1e4c39c8749092a124c284873f01da00ec29681510d9619e40874705963225ec2b085170f1a1e0a30bc4310f5a02341d08eed053917f623d8ba284df05c431a8459080a1c1413786170bfa2e042b089c108f612a47da85090e7e43cc0a3837d1a0a33c43d08b7d0cee0bdc25344a98ac2184c256837d0bb6299c17b86470951270631a8aad13820df40fb8ab719e242245fe85d10b46185428e8eeb19d52e0655d837d21a917f631a84050c7e28bc2b08b8108f633fc6bc837d0baa33c47e085a30b5a174417b85fd0bb627da6bcc5db17c30d4c5304b8197022f661be90cc9703176c5b7c35314bd1ef61dd87bc945f18d45178b77155e0df43d087470e7e051c6828eac945f0d4c1ab8b6f145e2dfe1118d788c2f18d42028617165a2c7c593856108f63ed43a585db15aa191c5f0461788b210145bf8b81218a2f6467f897d149e185c28e8ceb0c2216ac5dc84d909be13445884cff88f6158431f86351f6a2f963a58be1a1c61a2a5eccb17149a13a42d58bb98ac233743c98765050a15c25c0c63f080a2c6459087a99f6a149479986130b461ee43d485fa96ff101465a845d1d9617ec17185a30bb6284c2b08aeb1e663cba575cb1715ea13a487c4a1393e20d5456745d586fa432a295c3bb0baa1cf4249426f8e0a05c431a840504de284c2958a8517ca29f61be8fc28a572bac5bb852b14f92dde31a8b7695d718d45bb8be0942729ec5ef8bdb0a570df4862426f95ce291c578880b15d218fc7da852509d2184c3a487b90eb214ac815854b0a9209bc06c8cfe94170df455b480395d63e842d58af08e0b1c1416e8ecb196a1d8666284308e0b200c382876117ca1014218808d053a07ac5f58bdf1f6a39a43a547618ec210c466282d914151d862028431011a33143b082d920bd1c162028cb508ba1c145f28beb17be3ed43a586851782284c6b2470596fe2f6423d8be1177213ac3824b7f8c6a13a45298b77a06a3f0a529cbdb0ac22edc1dd909d0b4616b430082d91411200e20288030862294c58f8b2708f63ed4292874b0e921cec3ac8d932089294e2028431011a4174573480388b2101465a840f08ba0eb44018b2d15fe2c7c593847b0e0a13646bf8d94900722fc2748aeb0ac21e0c23d870515c11e0e57a83bb213a168c2d6860105b227b2382c3bb09261cf429785c51aca10b40f5807b053905c640181710c6a1014529810b06fe2ddc32b85db0e0a1dd43c18b7f03ee1e9c3d0900b0e8e0c9417b8b791f6a2dc25bfc40517011e0e6278c45080a1e0a5bbca5306fe042c31a8459080a2ddc3ba8aa116fe1c125bbc63516ee418c3bcc6350ef207dc3d3900b0d0a1cec192860b0c1a42c42b84b7796ee316a529c635080a2c6c52990a507021dd43d08b230e8e3ed2747c63503ee1e9c7488e8f20161cec192860d07b612525c0caa90f062ac23bccaa90ef22ac2401c1670862103c0118cb508ba1d440b88e67002604a41d084051006042c5f38bbd07763a7c74e867d1d292dde6228779189d200e31a8b1b15f62ca423d83bb0f4e1e84255873b0e8e171424b873f02de10b2283c2e31dad05c60b8816721e210c43ba850706fe042c31a8b770f4e402c40181f721c9200e5bb863506fe1e9c805810b0bb62e0417b8325050e422c4014b7786fe042c31a840521fe33c42e8837f0c6a427c3d345078a0e1dd628a90868a0f0dfc0858635080a1dd43d387a120161cec2838353216642442e885c70c12176c24a84e916ed1dd61bf810b219a1dd284fc685213d44061d7908ea1ff) (q (ReplayFast.packedGroup 6 0x19fa67dc3b51ffd33864e28ae08f0f11ec1da846b19c23524204873917b21e1a67cc47b0812139c670c3b508d6124c21585c58b8a1cf2668c189031a037c0494c8988f63eda642c6071745312623d8c488d3f1a7c5784c4f88b21342620c37d186f0b04412453982ca14e2582c4ed09d62c12615c3571105307e49f84e71241307652988b497d72fac2738d9c97d730742758bea983b303c2728c1e982b0d9c2cd4c0180ee0dd25f5c4dd186d2f8e1a9889897c305041a24bd98a4a2c6a5dcd16b0a4641925c0c59d0b2e08842f14b7d860a2dde08e832a96df149c2928b0e96bb10242864b55917e138c45d4187815202cc0e6818696a7056c1ba4b4589ca2492575c3110626009a558c07700ea0632550c8cb06a2220a544c6430c822d12542c1cd031529f622c8cb520d6135a529c3331205143e3d0874722d6143c5da840917a928be0c4818d01be0732509c7a10e8e3eda505c5d31a4927661a988d4938b102442649c18b4632824dfc6072116142a4dec1c1072526ee2938bce93671204278839a936316742cc898588c20d9a286c7a10e8e422c28649818a5219fa4bdc5bb0ccd25d60fb837d1fc925be27685b11d1525a633480270622356a4b2c1f71fc91d462408750921316c42d58c58906b0aa48294803827e135a3d4c37d11551e0e1be8a808ef31724361450786fa07dc28347758a4a30aa01dd01700751d860fb81f313b11d46278903a8e7f402c382c60b06491b2e0bd83908d3f0df454246798ca6159c317452d808a05c6070808e82bf14a42928c36807714b420783af075a004c0118025196a1174061903d08b200ec0af86790bb643bc28d869f20f9057e296840f07420eb465a803b02e214b420783af075a004c0128cb508ba030c81e8459007618ec0af851b20fa41bc34fc10f0d13194427f415f881e0ebc1d68023004a32d422e80c1018611640af46798a2635ec6c4461786fe0df44b4433386a6232a0b8c5130ab20ccc1c4817b06e5057e0af906f02e115ce2d584ed0ae215a67df865c8ac707dc4eb43338182144c199452d807614ae31d85c90a3233aa1f3c3f907e60f9c7c645078f4e04268058685064a04242b944a9876e2cea23ac3b7218110c6328862e872f18c4846433381621a7a084c3b3020e0e2201dc3330b9200ec0848b09072e2f242ed850716c20d4451243978076042419985c9161218dc60a8405184a0e5c54b837d0eea307425686130a1a051c6828d9e872f00ec0848da117910cce01d8109081e0ebc65a845d08b20ccc8478c248667042401d90bf1611042680b83330076101408485c9072e18dc6d0843118462a6c1be85d5214233c2218cda10076116423a845d22de00941d785c90bb610c42ed860305c610741b486210b3910c62d1843088eb17246d0803b0bf6168c2ed843186a610c21cbc1090b920ccc01d8eaf161a2c1c1cb877514962c1427685ab17723a2a1cbc5c905ba1d82084c333007611642028cb5081e030c22e80250046004c1d783a10bb6042423a8c23072e2a6c31b85d50b4618042cd82e3044911d622e80c30bb6030423a8d7b02be05c60b8837488eb1014061845d0bb604240588397012608341a98b5f16a22d6c5ae8a5b03ee14947918f1d085239ca218c63716be175452d4109872e2c0c7578b0d160e18fc2b08cd112f235ec5638b05021e19440848b00872f172c3a84333807623d218cd00319b9042623e84e302110ba617b8c88851311e40a8c3b902533394086cc850ed504262918fb10e961a243458333097d00ee22c803b0b9232d4207845d075e423c01d85c90ce604242e5840f004a004c10683a10046361422c8405021a230c4a08151025221d4144837d1d1d0a26550896a82a3155426c89410c6a059c2188127031a051c782873f0776184c546837d095904360a8803b0ce6172c6c285c9021232d42aa84d9081e004c1d680230182116420282e9051218d48748127031a051c086837d141612b4309873f121104360868f05077629d2086c10d15110ba60a8803b0ce6172c6c285c9021232d420780130046030431a840511520df4256861305d243a4093818d028e1cfc5ed4151880a116401d85c9196a103c33981090aaa36141d6802301820544144cd7b0bb6057c09f83750c42135c27e41519182158400980230c6a43a4573816708f60544093863f031a0da40a382f5201a1cfa084c03b0b9232d420783af08ba11648478108821b282c53d4109807617242e5840502120c6408683970a563152086cb291e0e0eec57d4109880a00ec2e58d850b9232d422e840f0742004c012820d021218d408685db051211d423d84a921e63ed41be8ab7180111d65fe8a0b15590a262b086350c7e0a2423d8cff17c20df455b831b9f820bdc5aa428996de0df455b835316a505c6310810f8b2e16842dc8224821b28bc5c041099006176c084810d164e2bfc52b8b1f0a4a0eec55b82851e3904362b0810d021e33fc57b83bb156e0a141448e6c821f2bac2d185ad0c020b8c4f6410d949e33fc526410996422cb458c8f331426168c870403b80760c6c22c810c807700ec18d863902e21014084847504de043a23ac635138a26fc4c08a7d12d5042618d863902110c6e0b8803b063611d446188ff0eea35ec65a896b138e26dc22e837d03ee0eec2fd85a31fc911d601d89491186) (ReplayFast.packedGroup 6 0x11fc292866b152e35e4546466b86fa3a3c2b083c1150e274c7d081f3076e16dc78f41f58bb618e42e78ceb0a361b141be847f0a4a07d223fc37d13ad0456362811483db0bdc5d341158cd214743bc800906fa01a42ed81ed0a9a04540fac1f513ba0d4453141f586fa11fc0fa41158a3a18e4137864d090213c44d987670f2e0ef408a8969016630b4756447f86fa22b4206c4e71a1507d64e98a9914b607cc7e841ed86fa1494452400985be01a426d864d0bb607d41c18009051642d457d81ed11710a2e326851b090213c44d9840b009a0f1408a839f0ea21be426a41ed851611ec3c38f2f0b5e279a004c2df00d2136c0fa85db0c72059c1af85cf19d6146c6cf86c511860e0c0048383159610340f689f2881b27145ec8ac48707149445e42ff8bbe1daa0fac2df00d2136c334851d0ef22a9c2a681f5165e206420984d91a162c220fac6c509b619a428e8779154e176c0b3835f00122b2c0fa85d317b229744f041f58cd214743bc864d0c72204c4f981ed15d62c2a0f6c47b202900262b0866b149a20141c18a4314aa2734323884d19fe338420687b303da07d4004847f05fe1e225ecc64d0ba633fc3db869501420a02565cacb155627b432381f119c12a9e2928bd91556174c2099013160529760f885a918ea3304140406980d21b2c46089d586fa22a23d4cb1906fa2a9a034c2df0a6a01a43658fb10f5229741be89d5007635fc0f98c8110f535fe2928c81040e416c7904a5d94ba14946bf803b1902081c7908409116d3ec63658fb10f531ea44614fb180d21b2c7d84ba7974e33fa7d8c6690a3a1de44eac9d5063a2976142889693ab14942ed8d7f06fa22b43628fb113aa29747e8c64719c13ec63228ce110f535fe29285db0d8a2b2443e88c519c3174c2d4867f155343f463a40698d962aa4034901715552f9628e877895532c6c1be8aa880d301a42e989bb0f6e1a547eb49bb99fe26ea555cb1d06fa2aaa034c06906fa2dba365c2df09b70c1440386cb06550b7e47e84db19c21d4c7fb82df0c662f946bf8b5d11fd35fe5de90631fa22eca5f2c4db19c21d4c7fb82df1fea2f945778fe11afd2f9653a837d15c112a60fb84a88a1f02842ea42158f421d1c322916b20ca085216fc5250a1e2f9453c8a83150210247d8874905be1d6426c8c9297cb18cc5f28b5d0f422f546c2c7471b092f96319837d15da2b942b084090c8a11f45f28fb08a1f18cc5de8a75176a2b842b0864508fa0df42878fc120cb051c7ee4ff789b61d4c7fb50638c9a18cc28d84f113660db41d985a31fc53fde3198ae7176e2f7453d837d095614bc7fb505f88122ada82ec10703d60cb2670c4db0ea63382829c5a30ccd3616845916a99c336148298ce111fd36165ee8ae70b4e3612670cb6706fa338282dc409113d414e53a89c51501136e26d88fca09318d482944db8cd214743bc84db12012d9e31986930f421ecc3a389be95d7120427889b30f2e045408d83bd12d126fe29285d3137e19fa26dc89d11fe147426d8753030e4124292854d16ce2baa829c7a10e8e3c8e8458c4895d714745758aed17920df40fb89b30766169c7f24aeb8a3a3c8c27889b30f2e046c1de8aeb06d13c8e2d38f22a0932f742e9904920262f12824c9b30766169c7eb8cc119c50a0614085ee9faf169c7eb4b678ba6404a26dc6690a3a1de426d8be909b60dcc0a3877517a641245ed49bb9376176c5b349bb8c8a19fc2e985db16e1136e1b981470cd214743bc84db00d229e4541904914f5136e1b981470cd214743bc8901137618cc26d86930f421ecc3a3905b2092142c5ea860720a5416e5e78bdd0c8a414e2e9867e89b719a428e8779120226ec1be88f909b6412457244db860a26ec47c904909b60cac08e8bc2a09319148b586130f7219fc2e988fe96d719143238b6aa08f18cc7f140698a4a01a2564c6450c8e2b22822c5250a4e248a4ddc52513753f8e7f18ce2a07b07c443e503b8772352281accc10be117f61dc85fca02b16bc7974d0b88e2342a809c4710b4e336c7ec500d8772169c23d81289b0b18dc53d85d517b5136e23d850b0e961cec6c284db11ed361623d8d84a007125c81b8ce295f72c6c57d8d7916113ffe5838af91af22c62543c633150e0df40fb8af5a1761e9a145c3b909ce18cc5268af508d615243ac87650cf61a4c6b2828b085d3fde1db8b3b03ee29ea7fac37d11393f8627882de96af2d5c3d34fd19fa22bb427383b90f0617f27e8ccf911e53f0e3b585df08053ed60f582c89f4316bc4e94f0588120eec7f48f049e671aec1e24f2f89ce0542791cbc715c629dc78ec6330ba9282653d81f114113c1e31990889dd70eec6a48ed7a06e15d2767c3bb1aca1dac307849308f22f3a765c3bb02513abe08384d909293ab626984d508be14ea74fc46d08553a760c4818b008a049a74ac2bb19f93a461aa88ca94bf297c2a44e8f99f2227a746c4870c5d39ce23d830509d239cc3a58c49028e201a739c73b1b0939a620283b3086d36166c284949b3f2bcc5818b0908123f426cec107204936562948d938e8e142a6c4c4e112293616083832a9aff2b8c3c3c4e70f0d35e61da846b09ce3f846a44d7796ce0d445144b5b96b60d445104a5f8cbe1e124ebca5f06a2275a3d1c6930efa35dc3d14d5b99a201240c64d25876a2e8a67fc5d30c8e))) (q (ReplayFast.packedGroup 6 0x1a44dd84a9028e028448e877988f60ee424987370e8e142c2908d7a8143002403485170cd21de405044a98012070c28b88071d3904562b0863303ee0bdc08a40a18c9602841ba81470952247a4ddc06913762f241ba814713ab11ec1dc84930e6e36545ea49bb8c9601a44dd80a188f60ee40508128937f0ee42d38128937719a400485170ef226ec5e548ad9fd222b24ddc375028e12a62e988ad09522a42456c6450a5211f455e867e80d319a400485170ef2192c2ed806912650a06058853e80d322942b08633115a0a045b98c2f08f226ec5558069163926ee1958371020e168c1dc90028503174c0508280915b305c2ee86c5144120de2e984a98b4e0a020fac5610c661a140fa8a5b09522d4218dc63317662f245a18bc31f6e158418d473b8a161d2c39d903a8e9b11ec23e8c108ac7146c20542158e9a3eda004c009127200242b1821506160c142b945638bb6158c10a80090ae5158e5bb85db042a00242b1857391ae0d4c4604563801208544988e7312350da603d818e842b158c004c00906d20c141858573042a3aac5914215842a15cc1b48305117d085610a88370ae70da42b988ad13760c2c86849bb8ae600244a448ad86d215cc18288c28ea307dc1be8c7b167515ce2b9821509da22b410a8369060a0e0c3a849b3a00a295249acd8314f922b61b4830b0012294c18288b48ae70da410a830b0ae62f8a283c5d308e2169c3bd4215801222bc004863306d20bd41828561042a18b4463851b0a0d1dd62948774906f176c4ec48138ca218bc402c5651ab11dd623e84ad0c261dd210fc567043e16723dcc35511a91ed61de83888f53013c1e28745804a082225fc745097d1836306850a8a13041c28445738ac218fc2b9450d8ba614323c3c7930e921dd67f4850a8ea341543cd865f22b6152a0d9c2a703651c362d586ed99ba1e4c3b290c28ae707dc2b946cf94a6231a284c3b3080d0bee0fd8203004d085600489450012142455a8215164e07dc1be8c5521a60bea284c21500120bec319850914ae2afc2b086cf0c320c2c5338aad08f61b2c3a587b521e626fc2048ac103da2a3a367c009155a11ec1ba814718921d2c36585db14cd1b2e17b86470d15142617d821506d20c2c30c82f50012142436589488a1300243198b3115aa15843238b1f08f61494345874b0f6a14244df8409166607b457f46cb83ee18cc1be8e64842b08542ed80091292002417d83050c7a1b2c29282c903d60dd40a38c490e96184c34287b91aca237467f891303da252a365c009126d19ae1dd909b1ac917762e985a90501170624389968ac700244a2450d8b4a0a02142cfb505150a0631982810d2642243be827f0bdd0a06140877d0eca0a1463a44db886e1014376431b83ea1d2a17dc00912410b7e3198b56851719747df8c7484df1d9439c8c7520ba125210ac009127d07b62e4826e821b40dc59d403b976e2f3c50483bb08f204346b240098076002449c403b8076002449d403b801200ec10a88a703da22fc0fb864d0ac218cc57a41ed86fa22fa084c4f106d900ee2b086330012176c01d821503da0a2c16f8a9f16d22c445fc81f70c8e0bdc20487a71f822adc23b8c0f0a36042216fc5610c66191423e85291f8a0c6c57b428b85162a7c1be8b108517176c2b086330a5222fc23e837d1516298420481f50e1907b62b08633162e2a946148b6d051607dc32282f709b6146c16f8fc0807700242ed851d0cd21de410a81ed0a1a0d7c0b385610c661e847d9803b16d22c4461a864705ee174c67f8fc10a0633c201dc7a10e8e3ecc322847d0a5241dc7e0803b0cfe142c17d82f70bba1b3a286c561162e2a946148b6d03ee191426dc2f70c661e9c7e0856305bf11e460941ed8ac218cc14581ed149e0a1416f41ed86fa2a7c53081ed15650b7e5888b25159214a467086c513dd0a2e58b837d1549085626d821483db191423e852903d9085600488fa822b129c3b18c7480d307d43d3403b959a33fc592400980d2250403482df0076136c00485db0cd2104c08a86370d261ecc33489310a4a2d748248b5f17e633fc28e87791841045658c8525022901a601d80090bb601a410a86330f421d1c4998f230826247210ac5610c66193433490630f421e9c3a3821516ce2d74286847b1892051c14588db17ca2332286c561150e14743bc891e842b08540fb88a4842b158485d406985be136c461863305be00ec26d80090cd2418c255852f00d22d9c5ae8d230b463f8c1dc82148517191c7ee8fc0842b2c2c5f28af280d319348638b028077002401d86cb118218dc0348c45051630e2034c5db001200ec36588c10c6e2dac3ba89310cd214343498b5d0f6619fc2e985c1042a2fec5f28c3a8077002416f80690a6a00ea2b1c2f70c6607d423b8108807700ec49989290c660a2a01dc6330cd2158401d8b6716ba143410a892b17ca241a01dc9230c661a4c3d983150c8a149c33f89bb126a00ec640820708fe170c790447f83e6158a145cd850f4107d617b86490d1501a600486cb16de405c2ed8ac90c661a4c3d087b30e8e19fc46186330ac2174c58e8b1308fa0854665400985be176c334806909b600243d4852513aa04565948acf022a2cac5f2828b1ffd0456323864d0ba60dc42d1883680130b7c03484db0c9a176c004811503ea0a2c85a837d040e) (q (ReplayFast.packedGroup 6 0x145c04485c903da15742aa861906ea05f421e83738e66105c7ed408981120dcc5be811a8a1f13ac4504373913a022401d837309a313ac48e437389d620dc48f431389ca13ac48a431180360dca0acc4e5178502263a986cf0076136400480891d76145c30f862108161cec2ae408981121d4c01d88ab001232342b0863309a2292c5488a5b152642b423e90ae8113002428b803b09b2022464681590a1e00220acc62d06220c4c3b3839b077a3f9c2aa81590a7d143e3a5873b0a1d02260048c8d0ea600ec04485030112136431985fd20a617522fec4dd117502260448bc88a07137449444db8ca21662050c0a11241134626e88a281431374496403b814200ea249ced51b8a0f94768433391ba0d4444a431b89aa1be4268411b866622d201dc5db0076195c18d8c1c80770c6c26d803b0c420c2c249403b807618ec004870d03da136c28b86690a062044240811b073617f432a8f328bfb0c6c334803b0c761c3400481ed0a06204408d851709b612041cd86cf0c9a3cca281c03b0c76002438681ed09b60c6c31987510bfa1a7c367873b1ac20dd40a385028ea31d2c004474d8a2e19d2386c70d12921c344a58837115d1d2e28b855c8e7705ec1ba470d89b611fc2fec0090076145c26d83750aba05ec287c8291ac1140e185850308ee24dc509891289b7176c26d450398961dd461e44db8076002427a831b0d9d124e80c86ce88ff188480c43c98ac2171a1b4c2690d6a099218dcb7d00750ba631f828a80d311e4514403b814201a401d831b123a0da42ed82e886d318f40f68bbd07762f746a4860f0f36415218dc03b0e1a23d2174cb4b15d90526320902880d300ec0a4806883eb0bec7fc414992021694778406980d22472087c5d3166e3372034ca770a1a247a01dc00900d20bd430c8305061600ec08781ed0292070c0fa82e906362e141a891cb147d0c6e0e186330ac20c6c23d83b9021a321c0fb864714cd0c6e5ba8351239628ca174c63315fe2cc456a8b1f0776158423d8647190d07d600481c30a2e2a6c6128bf5161a07dc2b08c1908120edc3a890c1020e0da20a4c61903da0c2c18286330d3e2f340a48bef0ac20ba423d81f5215e299a174caad0e9a2ff20a4c69f029107d60fb810d07762f02087c0690076043a0a4caff1662295c82f8b1e821f0c2c18282f5021e05240fa831b157e0ba4625431b801207d426d847b077226fc08681f7158107d65988b33201a2c7a0a4c633153630945868b65184e30641be85610292174c319869319e21ecc2818cfe821f0c1434f8bcd0bfa2f7a01dc009191a0c6c00485170cd21b0c2e7830b060a0c4c01d81c323963a740a3810f0ef207d201dc31b0012145c33486c30b9e00ec185862106e216f4550403b8636002428b86690d86173c185830506260bd4319803b0386472c74e8147021e07d4461847b1af615842908ac9201d00ee1828aed06360c1418582f50c6615841e4803b08f62b241dc8c8687931884182847e86e700340938ab08637002464680090f160c6c1828bc917ba11ec1b9431b80121e2c30c81ed060a0c6c47c849307921884319850e892711ec4df8aee863718640f6830b060a0c6a23fca770c66143c571431b94ee02265e288b917862f2c5a1847d0b4e0c6a034c06901122524249806908fe022439d8f05151e0ee408681eb03ee3fe457f473b80d211fc04480090926213c3a581c31802145c3348d7b0e7614c40ac878f2012173a3a6c1f705bd1d2e5ef8f05178118562e78674892701a4044892088ff01a4044861508fe309455f8c4b05d22cc223fc615092611fc39dc00903862d4c28b8d7b0a423a740a3893708f61cea23fc8450012070c6008d7b0a620564804847e8c2b124c3a58c250c2a312a3a5c4930c7a07b423f80090bb618f40f684db0c2b11ec0048d7b0a420dd40a3873a89b7313426d8b748c231d947ec44db9af6148467f87b30eca36da23fc47f1535124e5f78921092617243348d2f17be1a7c2fe410d821a3522249c92117be40345f8447f906e309a1e4ca7b201a2a0a1b9c3b915da1e0c5d14089991a0022034c069011202845e68bdf17823c145f742e986fa17f20fac1f5144a2c241a88b6083eb07d450f8b0106a22d620fac52908fa0ba4285874b0d0a07d459d8a4b03e227a218dc64902290ba623e85290a161d2c0fa8129876e2bca087c10f025228c45b88351163504a60948d77161d04a61dc8479092604a439e852f167611fc2d789ec821f2d6c5814089811202863c58008811302241ba814717ba275448e4089811200ec0878375028e11f4294873b0bb611f418d8ae2807700ec6068a9d17ee2c3c0fb8ece8077158400485170cd21b0c2e78bc50142433c01d40a188f219143198bb7168e0ba4573408986ea051c04480a1021f24547828bb4814314a423e873b11e9022648b8bb707923b3a034c0090a2e01a405081c309b617242ac81590a7e030c22d846308be10dc21e85c903da184430a8089078e00942ed810e82b305641b944db9292136c3a688ad187e26fc60847a19b261e82456c8ad1377174c4a544db983230c462684a988f226fa050c9490012028433485c91a5e1a7c5ef874d0a2e136c58a8c11154607dc25444db8d3e2f7c3198774895317243198ba309560ecc29784da81432f7c5f885d3115a2f5a034c00916a6) (ReplayFast.packedGroup 6 0x353a61dc3e507b2387a61cc3ef1f3130d6240843098630b8c1354c2f823a30ba614c0b50152099c6148268985f146c5584ba180ea2e824e0c9c10b561fd2616c0db02891dce3b98d3c985705041a44c2983fe0bba60ec63319e130662e68fc6982f303465e87c8982b188431585969827088c1344c118b460fac6a34c0f816e02cc27a84f10a6d026e310809a905f20bc1b8456d9c9215b472847218b8637e2227c48109de1352098c19b01de12ec22787211fd604c2606c077100d27064e087fc9807088c16c85b904c930062e586c297fb16ac3208bfb8ad2338a5fcc5ab16c9209e220843d076610144134bf781c202425f9c1ff05312fc62d3868297df0e043494be38a8a06640dd4ba98ba62ea25efcc790f912abe2d5888e946b27bc59081f1149d1d863b08aaf03de28d25eec42f19aa15d25ecc41f026e0a6a5ebc4eb11712f561ab888c979f0d5c4474bcd89da24625e2d0670add2f0e61184e718a12f0627590dc976f25142d3894a976b231c0fb894483ab036c0ea44db8b7e136a5d4c647070a0dec6324aa9955220aa5d3c1a70739104615f84108e2b18ec38a41e7844a079c7fc4b9983e231d25cbc4c5058d2e361d6916e8da300443684b7793b222fa55acab5004d2dd6120824716e740d42ba4b71876a16ac8494b6d8ce6062a5a2cb3d047e2d125b5c67305352da66c68b67874200e25b2d0c309d615a25afc8110a2613bc5aec04d07352d6e28d838895a30ac4568421f8ca2087c40a802696b32d64124824304723c0a5accb59045608f47954b599e3208c47864b57844609925a9c5bd0ccd2d4631a869286db13d41b64a4196a228f42d38a4096a316cc2d78c5c969b031400e8224967b00bc59e4b4b8c7620b25a3c01f07892d168c082c2967b08fc0324b3b9b1e077259bc9451296252431985a71fc52cc603f88ae9653003c5944b2f86a623120eac2a920a2239a0a2c1d504fe0512594c02307892c9e0ca8d7320c104ce151813296470cd47584b1f8b863cda58bc339162d2c6e5b788be963303d45d4813e945f039415b82f0831328bc0d48188835b03f40d64b11840e027c586c30300960caa2a4c45708961522584c5cb05312bee07a8142841b013c1064a9398063fe240ac56507a616723f3c5a50fa718cc814860521ed1d5e08e90248dd318b431084d28daf18f454946bf8ba6184463a468388da0edc2f68cc10add0d6e19a80dd0dae0d6a2cfc6211ff1152e2d283b909d615d47df902e8a7b088c1a241b3889206940d944bf8b3e1972208c5610a5e2bec2b841d99fb6313a0bfc1e10449044635f9069022105ee2e486e882cf05ec0b3865709fd05ee0bf87ec82cf02f405c853d0fda059c0bd817f96221fea0bdc7e300b6017c02e84e316121f4c7a78ee7005a3a220b3c7e3161a153405e80b90a7a1fec00a800b02ce1f2c2a68815002a002c09086450fda138c02e8f4f00b63b9c02f8f9d096e12fc3e9817b032a0d5c8a5800102fd05ee32287ed09c601747a7805b1dce017c7ce84b7097e1f4c780817b03023bec74380c90fce138c32284110a9611343ab8fb303b21a0c1ab821282cf059c0904b038a4e1fb225fcb0320560ce425f4b17866e3cb258ac7ed16232c242a64b0f87be3e52586c7ed1613149c3f14b0380ba016c580c337066a3afa57fc6551a1d129e17a84a68d2f1a5c32e4afb83d60a6257ac2bf071d2bce812820a91cf0aa447340878672021a279c64d09e51c36046870c95df18dc836443b804a2d3221cc43b0ce610e206ec33501b92bb616c81ff04d52bae319869295c70b6c16780c495ab01347fe812289e713cc1b64acf83fe3fe2285c14d0a152b2e184832a959307fc16447af8f5e3372562c8b906ae221a55fc52520392af605f80c10bc52a1603b807515092ade03a8079087d28a669d8e1b145238ea55ac92f13c12ab6329822313612aae0e191ca954f13b43f74aa58c5618741a445918b2218ba396c1c30e592a8e23d84969543194c2ce4a9f834e40ca535c18f031603dc53548ad809a049a0afc15f115a310a54ec48707612a6632a8e8c845b3c9471d822d1ea1295e52b8902952f149c8134a8f831e062c0898a8e95270c0c4cb4a9189da27ba244c65109112a3e03b8026850739bc1418f12950b02a40598a8494fb01e453e4287951e39ec1438f14951f09fc1418e70951b136c60a4a8b8cea458c0c541ad835a0502543c0bf22e12a0e0d680fd027d29f61d0802694f703ac0984a6785ba0a7a531c38914bb18b41954281815a0a0252bcc2b1169295625d8b9894a70c0c6734a319bfe3d741ef8f5e94530f747124a258ca624bc3174a13873e275a504c4ed1689278632a848893bb044c01349d7860e0c24013492f861a24ba266c4cd0987130c31749d58a1e307a497c30f004d24965cb8385169d22b62938c30909f0234641484589ca22ea41bc8bd0a5222ea414d045125e14a4492478389ce36223bdcb89070a2d0a3bccb8d0a522e2a3bacb3d049a092411c8de68ecf2a8443e47518c9e1ca23a5c5170d851cee07c80fb0c5d1ca618783468e1b147439446cf81ee062a2eac46b0ba91a7e2928d788bab0ed42738f9289bb23d426e88f682b3056426f88f68a07145c26c901086e7174c3bd40898012145c01d84d92022176c04441ed8a0624720bec3731d45022601d84d90012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c488540ef81ba0e7c15e402f805e157206ec45f06ce131472c80dd1c96161c72e83f91cad037622f8367099e390c2588e57026a018c06e8e5d0afe091472f40dd81b6391c06e845f06ce12c42678e43032a03bc72741359cae036c723845f06ce133c7218195096202942258e5f0afe397406e833906c103be19e8d5d15a1037611782351c9204dc7264005832200147258e5700c603746d280db1c8e03bc72d81b1035e390c7278a6505620cf485b8467164d03be06e8da51cae018c0028e4b032202b422486b51faa39240218e5107de341c09a40dd9cae018c0778e53000a392c06083fb07e20ff472c8e511cba1aa4369857f0962132c72d8e5f1c860374122c2b31aee393a031c0d501b2018a077ce571932395c0568cf081bb115c2298e5f01a315fc729402f8ce6180a002c02f048a42540028e4d04ae095472e8da501de03747278e5b0d4212d40688e4717c6395a068c1a9058a0342002c0050297035c06980639c8e036c6d24005848a42540c880050dea1bdc88b84b501ba369406d8e470376036c7238e4f00c6396c2a28e5680c706c40d78e4314ca1c9a002c2bf005e00140a580631ca609fc2c3826a84ff094c2c98e5d034e397a031c14b1b4a00bc727806304a634f2031cda500c639220a5c02f000a036c1288e4702963922122c69b0de203741228da482970a8c13f814a848b001401782591cba095472680db1c8e09143538e4e848b17ac72b41a78552371206ec02f01ba397412b82531c9a39240698b3c81bb00bc06083f71ca20ffc1f58e591ca6164c3548e5f0996119472140d18352069c6418e4280c7034c153827f168900be01780631b4900be01780dd0352391c06880510362396c72780050322019488b82ad0273112472b402f81ba02fc05c80b3193e327401780311c9239440f082250ca60d0409c8a0e81bb018c7218da501ba091472c83ff07d20f365c68e5c81bb391c72781ab1cb600142b680dc848b0014122856d1cbd09166d28451079a00bc1228e48879b0144002819101a23654826413599823972002c227000a089c031c0ad00e100164f08e5d0b02397c0028e43036207a2002c9e11cba160472f85871ca611546d28135000a396c0d58062826b369405f822503c235ea031caf31c8d001672984bb1cbe064419881350d8e1c5c1e68063000a365485b49e1849a36922b6c5811cba164c72980ad0ada3612077c1b10356390c0778e468adb39748408d01008215b444746ab8b02397233ec5130711114622a845708a2394c72d8b971ca911961138e4f056a1aac06d825904aa391c72e8e4d0bce035c19b82cb0dea42ac2328e450cfa2782355ce4f0d56391c0d587348d57393c15a822701de397412986ab1c91367e19b8e4e8d57369407786ab1cba11545c6c5871ca52bce1138da51af609160778e5d1b4a07846cf85871ca60f7c728804f15e503be07782451cbd27860d78e5a848b36942c983eb1ca503be6d280d101de39140d781e98e6a393a077ce4f1b2a07a4729845501dd07a66ca80c11b4a327c64e89e103c2392412285950d5607a42288b8d1ca927867278d951b4a03bc2288e5513c239240178245066e1ae26e2c5e7059527861d380c1017227046d28c9f193a367c1fb8e51009e29f4497858d13c20d9a6cfc1b51c9e35bc1c68337119503be0778191066e42da6cac2b51c9d364e3548e509b1342046d24d8587d636926bfc0e504aa420472e8043008215b472482550486223a6bdc2411c912f8e06a8be29af30f947294ce784b232f61f18e5c858b0cdc72142bd858a394206ec67d1cbd036e15e8e5101b60b1472e40db81ba394c06d8e4e81bb037464dc5871c95037606e857f1cbd03760718fcb1c9235441138e4f01ba447437a82611c9a239c72b40db99ce392c06d8d5098cb32f472b46d987de39421b0c6d902690b161f78e568587164c72f42758026261206dc0e31f96392411380dd223a1bd436f90ed04c2393415881d318ca038c7e58e490b46326c13f8275058a0b0c1b080db18d535de0d08053067a435c8878003a23a000c10e4d7388aa114472984591ca935961fd8da49ab3065c7274d478b26351a6a7c3e51cad351e72985811a7b0fac72e406f80de392a687c05901ca0312156c2ad21ad283e35d8a0e9a171b1427f44c7832206540c98e431c8a131c07e8140990f3404643407387c639741ec8e5100e639346658cbd1c8e03642238057033230cc82c8d0a99970a941548ccb1c95342e1ec8e5107c63974021903f1ff6089c12c8e491c9603747274cf187b2353c7284ce798ca332e2c08e5e998334247264c659a12393472b83e31cba31946a84cbd87ca0f646d282bd1ca131966328c9987ca3692643c3d91ca1320e2328e44845308a47248e5718f70f8c72e83e51ff6369263cd1511c85319615485e9044e036c12c825f1c9639247f98d028e6b19f472d457d8e6a135a2bbc57d0aed317662e8e1b07ca3e4a62ec3d907be38c260fcc1f179b13ac5e64c4f9ff240945f9c04b02452d262e582d917e52b5e625837915ad13265a483851721130626484c10c5d04f609e865509a5313645088610216225a625c37d06ee29a259ccb391d35109e6258ea5084e395a625c42908463952622c87d110e042c42f4c4398863c341268dd6988709041218df696032c0464c4c3d81ca) (ReplayFast.packedGroup 6 0x18741a340579ff20cbc07c8045030a024428c8122800b232c1c288de8007116421c400180c6390c6cf8e4f000a395c0398e4b00de018c72180571b4a000c05280c7056a000472f822f00c901ce122800280df015c6d281570006015c6d28e4f056a03a472f40038006028c0318e43000a031c02b8da51cae01bc0ce8e5308960b0a001c0631c86001406380571b4a014472781a101b6392c19e90d7000642da031ce57010a035a002c073000a0344729806301fa117c72d81a31c8603bc0a040fd81de395c0688e5300ae36941f88d9281df018c72b80d11ca6015c6d280ef1c86068c08040ef9cae02160688e5300ae369426581b080c7021403180db1c960a9402b8da50466052c357408580c6036c72582a50296015c6d2823301de021472740ef81a2394c03980050282133c09c8e5a81b7015c6d282131cad018e0318e5d01b6326c72b8e4d01b6017c02b8da5000a03f40778e5500f2031415c8e5f1c9e112c0a740ef9cae015c6d2844501dd03f672b80571b4a110c077c14f1c9d03765888d6e81b7394c068c05701dd018e02b827f1b49015e72b80d100ae397406d8e5f026a393472b89c100b201cc2c98e4b054a08d403186f5223a08640e881d31c920104013839f0db1018e06d8e5f026a393402b8e5d0b26392c11a82a51cae17ac03140db9cae034406e81e881a3394c02b8cbc80c7052c165405781b6391c02b8e4300a6065472b806301a2089c130825904be39347258e4919960ce410b86e3223a416425a86f502660b2c2348c3281a303f472f80d1190e395a07ec19b1c9a069c7298e5701fa392c1148104834f395c225819b1c9a332c03180db1c8e015c721819500a6037472d854520f604ca0cdc0e500e1015e02b8e568267052c0dd405781b6391c6ac80571981035e03980050281015e06b8ccb01b6015c7298e4700c601cc00281410996133c72d855b08921fac83c405787b23944223805700c63fec6808e49044e04ca06bc0db1c8e01cc2a2854701ad041672980fd1c9631ec7248d03223a1bd447340fd99ce321a074c24d0d55035e72c87231cb5021672181a118f101ce07e8e53033a0a8c07e8e53010a390c039819518ca391a039c0851c86035c725833901ae392c07e8e53010a390c029807321ae086c88e8229043a39340e98e491cae0f9415040d781ae396c0828073056e39340a580851c86014c72781a10cda1b5406180e9000a066c7238a11034212c46c38536833704140428e430186035c72d80fd1ca6066c25884b3173e39620cdc105056e39340a580851c86393c0d081a6820b395c0ea8da50336391408280fd1ca6008c00780150036008464f8c9d19ce0894512857b1979075607e8d4f1ca5035e1518e4f01fa394c07480851c86035c0d184bb00e6443a0d3c07301d228420cdce4f01fa394c0cd819d888e395a0cdc0850546390c0cd805300e603a43758feb01ae418207ec0fd01ae393a0abc2371c9503f607e845f1cb6021472184430346395c03180e900e642da07ece5700460d9c07e8e5b098a396406e8d648203396c26281b081fb018c011836709620214721807301d2068c224910e81af0b14042c08501ae397c15d8e4b057239340a58e4f018603f4722810101fe327c64e85890aee394c72e82350559035e04280d71c9a0adc7278e4b02ae1b7c19a82aa82af03f4722808501ae3934727836b056e392c0eb80c300e6008c876827b0b860aa206bc10101fe327c64e81571c96069c06b819d1b4a014422a824703aa395a0cec0fd1c8a02140ab8e4b1c9e0dac07f8375015e003c37980db02960afc0a28e4904a20e344fc4157810a02bc0078157044e08cc6c441579ae6052c7278d5301af03f4722819d1c9d021672780fd1c8a03a406b82a70d9a0214231845d1cb639541b58156810b035c15180fd1c8a0214725810101fe006c64f8c9d0b1215dc7298e5d04760ab60ce807300461abc22682a9a2de395211dc005046a08ec7268d0f1b490a9e06b82a301fa39140ce80851c96015408080ff00e6327c64e86eb1cae111c2c48e5281af0a8c06b42a1826e369206bce5f01fa39140ce80851c960154039802303ae0dac06b827b0b8639547ed873481af01cc8768d7322ed021607e8e45020203fc0398c9f193a035c1988e4f033a0a847298057054e397c22a82a31866021423942a380c6395a150c0d701fe040464f8c9d0686163431740d7820203fc64f8c9d01ae069e72981938b1a165431740d7993a327c08080ff00420a9c11280fd1c8a01cc06b80ef9a9e369206bce5f08aa015c1e5822701b603bc12c8e471c9a39740c980d718661a440d3427f87fa395a039c0731b2a397a039c27f08c2118c72b8e531cb60f94039427f84fe0a8400d8005054639346878d471b490a9e2c5859084ff392c122c2b11c9d01ce0398da4845f068402980630d3619b415882a71c9639341178da50b2635e2117c5811afd084e1f283fd079900060d0805300c6000483090ab07ca394c2c98e5f08960ad486b414f80aa075c0318237066a084c0a78e45223a2e541568e5b0342390c07e872303630fec72c413588c2001415c8d0f001a270434e8e5c81df098412a859a81bb03740778e5d00261a7472683a71caa0e7c7288e57088a04d41f68e58826b332c06d8e4701ae131c2bf85871cbe392c2f480550cda)) (q (ReplayFast.packedGroup 6 0x1fb61b887c784ba0e3a3dfc7950fae0054005862106561e2c09147958962059c3c0c78100b21f5c421800b0e96145c0e190eb14d6345c42547819a4e002c00a812719da1f3237bc3df1e751a9e02c8b030a990d8602c84d919650a563538b231d6501663eb8361108602ac02c863b0a361e040e186750dee04743938295065d1e063f687fb10461f5c3c082e3057e1fe469085b109da17c47f7877e80b31e54280805f00b220523cac3610f161f5a1b0c7fb0f021f5c37b836115fe1f3c321882305aa1f1c3df838105c61fe402f80590f2a07ac12e87f30a961f7c3f387ed09de076a3f3c4ed0fcd1e563c087d70dee0d8457f87cf0c86208c17187f900be016c00a800b065e3fe409186210f12113c29090050fd91bde41087fa86c3017402d83450ff61efc473884f0dee1e5441187d70f020b543e3863106c1239e41187d70f020b8c3fc85a50fe51e063c087c2909f13943f14823871e1f5a410c82100ba016c1a287ce90430d4c3e5481d8a420fa240acd27018d1fae28080c68f9b017c02c8d291d423a6c1ef8dba8ee71dcc02e80591e5208dc6ff47818ff6017402d83450f010a9e23c82a68f6b04743af862d16b51e9608e875f0c5a102a37bc6f70cb91e86421800b0cea0a4438e478980be016c69f478386f6111a3c0c3550f9d1dde2e4878e8ee7017402c8711848e1c423b0c1830ea90da61b487c30b6e1f5c02e80590016005c3ba8d1503090da63eb80ab00ba0b8c2de836881271f5c42180ab00161cb469a814b01251d763168d608eb704745ad4735823a101a07cc08d01f10fa602f805d00b60fa43d24727823a29745ad47238c6a1dda38bc4f51a36059a388c2311be11c262e5878e8e0b0cdc19a8ec08df7144c2aa469d8d3a3cd230bc61714a20e044bf46f78c82190c40e46f5876e2f7226ac4d51c6a2c3c7cd46f3809e1c72378c62b0c42189c316859d1d2a3052377c2530b411a961db808489ab1a9426a8e28880f146c20346eb9f16170c7bd46e38ec228d236fc90918b6169c62f40e381c60e5236cca410b56357c2da8a3a87bb0f7461c46d79f2e3e7c1ec8fa884a3094489946d58776334a369ca9915691b361818348810313a44c44033806602021d6c3ad0dad00de65180371cc610a476f46cb8ba63e220d5c55d03561552363cae106fe2682360c3b71d3d1ade272892a8d5f07fc1974295852a063a355c4df123d1a9e19c8cb88d3b0ce4766469b86ee257a348c353117105be43b810b118903b60d48391150d0206076816f010119e63168483090a0bec3af466d8c4218ac2cc421588fa053410a45958b2a1e4a308c4e90f9918360f1820a88c316ac23045f5801a2d1a09ec533027917ae2d58a0c83f307e410080268bd3032463645c7922e042c45e45ad890205722cac7390f99164649088790216231a2c5c257052d15de38883248adb39ac1bb837f133d15a62768acc8a8f26644be899906f62b622a2c3770d2505ee31d817a8a7316c425f450b86a222d226ac3e31875133e31d8c34830f30bc0c341018ca20402263c27d15ad131628c87b484ab095451744c385ba2c2225dc6511029069e0c081a6896b12045af44b38c36188c2ce8459007110ee00f843a88a7114c52a44738c963af2237c6370d9511a600786c0862718f452940a186260282186c30d0cf10e261cf83a90711119e025901e87d3187c6b840c7818e31741f483e107b63862063c0c708ce0fd41f68e2288cf3e341fd8e14818f031c7c744658a2613d42aa44618c621e9c81486850c0a337a22bc4ed19261d643ad87650f2a410466f444d889a153a22ac5270d6d0426326810888a3172c38a444d90461d720cac5cb05ba0654533444b813a0edc7e144498c6a2e92223c14d0f4110962e68714882b118c2f143eb81ae0f121e6c5cd19d50efe23c8d2486d718c4745436187021e9a1a1c4eb16e1031e0638f988683194426a41978332065c3d7428d870201fc377828c867b174c3088ce285fb1e0c74b8918859714641cd42c58a72155a161c0e703990af626a80f506350ac602684a31ffa049a052c6690616029468242ad88fe3fe2155c4f50ccd085620482150b8d0aa6294850a854f0bf43c442a383ee1d9437d87050ae106566348206830b06540c242a18b5a0d5446b427f8bea19d213dc4e10a46409a122c7b30e121d24306836e847725841bc899081d3116c074423580be284a119c635104108a670c84251c2d00de6518ed2806b08641148a18805700ac01a80371bb108be389836680230044010812284530ed420a421d8232044c402421b809a1b6a10cc3b90829085e2dd8d188427037c04a41e999fe075e87e8ce283ab45bc21c41d39f523e5c0e8c3f11c7506ee07d904a83630dec3b941a781be068e0228090834316ac1db856119ad067631e89d71b1a18ba0cac2391885061662182370456378a042c0850b5615a20abc021001e08220a7c46f0bd9052e2e48fb8827312042418aac826b0efc6a64133961a1c2a082c3031ff21e7c102813b004d04062b283d30b2d03f6318878081f3173414f40ef86061c2c812838f068e012c51140e9874245ba06dc5130ab9035e0118013024103461ab88c4818f31741f88e24814b18e43278d192046437c1a4857b098606b2051cba7071d02162d5857480e7081408f832c80df173442740638c56) (q (ReplayFast.packedGroup 6 0x2da458787c10fa21f5434c87e8961f18f411a87bc8baf18f460685d6961b305c11a805e9613307c5794b03981a10c2074c45901d2135a57fcaeb15e70a841b54aeb89da229c49d850d12712016617811d10092b8e2bb82fb065d2b861e98aae95b70c1c2bb81350d4d2b661ac8f509027190c32e87990d2a0a2c75a85d3021e0e144094ad78ba6330a501c6310f4e1a1434987930cba18143218a03119e322c4664a038c86235a20bc41717011216316848513cb120c02f49cf93e60ddc501492f925e25441c089ce93a327941be89d08d9f070c28b86cf0e5929ce1bb889a935726ac5c8499f91520de447548038442105655e8415100525b6539899f06f225b2539c37b070229ca4b9c5cd12e526ae1bd89aa85e70a3c179497383fe256e16a82988d571aac49545c58b8a256c1bc8972959b2dec2748b62958f2b342748ac695a30dec34c45a58b4a15ca4c7c37f131d2afe316862119fa19b2378cd9b1b99186630c86f094cb0e3c1c881bd0821273653289aa929b27341bf837d129927364a78381139904ae095832a956b294410181fb15592abe3168309063529467fc832f02321a9a517ca2f15b60de45284aad8d4e00641954a47966a0de452c44c79896131c5234a9f91fe227413888de948b3fe4195815717e51b4e18386d28b8b0e041bd8a44885b17142164a9981860d9a06bc81101ae25fa1a0c3751506134c1a081af07aa14ea547c5cd0e312a1e59788da94ff14cc16244238c76108a53ecc111a6238541f78e2294df21fc1a9887c94d71a9c533c577065529961c08a7e82170dfc0854a5587020df44b9492f86f60de44a642a18b6224bc64082a094a744fc1354a41876a301251ac271175928be1bb837d14dd2896275891a8b331efc2cc42a18b6a0a84557473b8e76048a511c39f136128661f4839a94270b548754a11817e02b4176413d890213bc09e44df89be249a507c873121a01fc4544a0d94fe0de45c8423b84760dec1c08a6893af0094009820892c3120426b45b592c216c432985b51b42275c4fcc3030e162c441a349e184e60fbc12549dd837a0e424ebc5ab08772f3c460434f802610ea0d6c303069e06b4403499989ca22222bbc11f0aed0d86185836106e916d64b085b4932318a42c684d692ff12d44bf45eb96ba102a2dac5b50bd5262625a84ef12ff0f142d649618b62258449749698446239e32988e692c3168c1718b571826257e09791ca925f16ac47e49098bde0d1a473c303068d16c62d585b081ef03dc0b1484f88fa14a43c1477186161dc468245b18b62250a2bbc117004d137e26f891a888f11f42948446821711e40858577092910c63d583051ff207ec101863d0cd206ec21887bd043a045c4114431837610c2421c2fb090f121c3de483f838a20e6170839490470c147fc820310430dd43d580f7024520761f48058902b0ecc0838b5a902730b42f6414f8ba6053a402c679081509161bd8385157e14940a6824482eb204408381748ff7172430142c58902144c16247f989de16b2162c81109de0b120bad15b02e91fce1bc8aea8fc7172469740b98ba602e234cc14d0d32425a3efc51519e91f6e3198c6688a311440044429809e0fa2211c4810f79063616b80c4802b005441f8423085236ba02ec05d03191f5e17882968f9f0ef401347cd8712026a370c2670dc209923e5c267187a09920c4ca8303111f0e08e8a5c827318a409c46d380220cb2070c0e10129002e00586d288cf002c2334679801619e20fcc00b03f1041600581048377002c0dd47bf801620123dec00b10250876005821c833b002c0ce47a18016283a3cac00b1449087e005821e8f13002c5a6478180162b8a3b9c00b14f91c5e0058a8e8d4f002c4eb45ef801624ba17dc00b05f5175e00589688877002c21d454d80162e0a208c00b200d031600580c4804f002c01343e98016175a1b4d04319c50d860d683488453022c14e409381261a5a0fac3cd0111059e16385a082ab173436141418f7a381205ed0231d5e409205dc5cd011a0a7205cc695082217ba055c1ff05aa0cbc13590bd0729024e08387aa80bf002c0fa405d953e063a02dc5c9039d01661de82ca8033002c08c89dc802f03d40a04015845236b2005c00b0fae016400b8019002a0cbc15684f50f161b9200ac0190fae016431c8843017602ac00a800b0d4e13d40938d270f9a33b43a590eb01261cb414986c505d900663eb839100b2006400b8ff90a9a14843c482ad065e02e40558d3309f21c9c0e4401980b21534290801700ba016c00c80150016059c68d83e9024e0f1c3e687df0f961f3c3f983b9064232ba00bc05906d2005c64687e2802f1c5c1b4836103d6016402f805b0a9a14843c085a30ee61e5432684d70f1211dc1958107002e20e43ef84950e7a14bc2ba87f2802f1f5c38b801506d21dcc00580590a9a14843c08d270f2a1e2419581230c72210c05e80b90032005c60c820922de097421c815507291e5658a80588ee71dcc02c478180b23eec3b9cd1b0fc51c5e38b80590d8a344a38bc0592046347438b878100b234742a6881d02cd0da61b484b100b21a9c27a8b148d4f32cc02c43698d4e01641b487950f7e01643eb87fb2032002c00b82090f860e443eb80590c72210c00a800b0386154c091878f0f4217343b987f908da1f6a3fdc0590fae) (ReplayFast.packedGroup 6 0x1c521a0c04d0dc9095632882bd07a62c3211dcafb1596050a0d6c09d028e1d4c0ac415182a20e041bc899c82b305641c0837910cd0566430837b11350546538837b12d5051e04982d503fe051c07c865715e602aa0a3c2d50d5e07fc0a38ab301221b920a3c2d503fe25cc2eb409185aa2c8c0488a248127027432b809302b205440a384d904aa08ec14289d5035a0de42748b8e850b04746a2425589b22f341828c0d0cd2120426785650ace15dc3d883d71a562ca417d414782a2056404e82a104aa00240a38285035a0d043859025141a07ac0838c7505161dac3038c60868302740ac815104aa00245238643013a05640a8825500120a840a38285035a2d9450642858eae04743e18a4716b6190c1d98bfb141909560ac828482a3024c0a882550e86129a12ac15102b2024c04e823b0cd230341828a670a1e13ac415415182b2024c04e82a102a208ec0a38743035a09540f58a0d18ea0a2c3b586070c86183c24a8d9d148d095604e815902a2024c11d8743035a0a843858a470c8619743c98cd9141906b653b837917110546049863d0cd2303418281ad02a2056e164820306ea056c42141ad981a19a43e7870a82a302740ac834101263034334830514ce0a8416481eb139a0a2c303864302a2233a0acc65702b2095460f88fd04aa06b41508e7905421d9466c8bc921460da45d94255897e06b20acc09302b20954253c4eb11e90956049815903fe294c47e82a10eda39e41138cd905422f2438c8bca835b027456482cc82b31db40ff865110221204667811f09de0af42d683d307aa0f145b485cd17422c3a049c09d05420954049823b028e25a40d684d902b20a9e08e87c30ac50a1604e826f90d20e0444e41ad941a2a2432e87910f26291c11d863117f60a2c2b083b303d61ed41378379171206b45c5426f8c6229dc53c82a714d106b623c84a704dd051e54083791725024e54f81ad04aa0a840a3858b050a02245448bc717a611e4049458b828e0c1460682850f861d7c08e84c506ea056c17d428584aa02741508341139a06b45448284828f06b412a82a11026162c01d8be7151219743c98749060a2eec5e38375028e32245ed458b813a06b415089cd0b162a240a08a7710570e044d141ad8ca6088c0d6481396fa095404e858b139a027412a834105422a241db8bfa8b1726841c08a7486832a041c089ac84ab07fc5298254859b237c1bd886884ab2b243b682cd02b22c0c31f8227054219743c88fb30b160d0412a8bcb02822efa12ac7190282095238cc8131685162e150863f121e24740a08be686830d045f442cd859a12fe0ff874e8683132441542cd8c7e2b2404e82a1135623fc1668b651ad90b360ff8a530e32027456482cd09ca35a447242cd854218fc04e865d0f261d9456489af03fe26ac1668acf177a18ac31082a10cba1e6434a87930cf60edc654846d097e10bc2e883cb00f616842c58c14859b26bc4d5876d044e428c12ac8131681088611082cd04c502761a081ff05920272045c08b009a110204ec3410cae095404e82d516462bce0ff86af05aa2acc04883c10dca43ac2808af29567011401f858b04c5024616a86af03fe1d3c08f8b150b1641fc048409d868202745598b0295ff19443158aff0d4d2c0e2e681ff16052c8e0ff815295670d0404e87198b9a2b3c3138718813b2acc15086310f4e1a1404e836a95e72c542c38259018d2ace1a08acf0d5e1db408f8ab316462bcc5678309060e18843b684d9154e2abc1e98ae29647144c27783090c42189c316839b155e17d45874b1583fe098c89f8cba961324d401c46b78c56188431683b12036168212ac34104aa1abc16a89731976069c1ca425584aa0d040ff86b70b9a2c0e5d086af159e2c0c05d80130dc92c0e2e682290d4d1ade15083410eda09541e086b706d50b5e1dc83b7120909561a080ab068207fc529865705420b5c2e68ba10d5e2b3c08f862d0d4e1b840a983bd04aa0b2c58184ff07a61352581c51909de10dc16384d494a7172c16c829885af0d040ff8a530f6a1abc567811f0c5a289416b8091053a19cc1cd84d915e5294e1a08b4906821b442fa81ff199e1abc3e58ae309460e7c512825503b528960ff8a5319751a6631e80731e65175e135803d19750d064b4834089a319e42628ab48683175c64087530681027615084d1144a13ac2b0809d12090d061a086988d6f28942758005120a0edc7b7434186821adc3348c0d060a299c559c2a106d62a7e27288f694cf18f42408811096a045c3de46b78682175c591863d0ca2120440884ef057a11641e98039029625fa1a0c65706822c22355c56714cd0d065818af30902194426c8a9f060a0d02341c4ed11a9175e4b486830bae1adc3558af28d6f175c3418901182e10c434c45d78d0618fc15085d70d6e40a22ebcb15182e1a0c218863f054218c481485d709da2acc629827117552c56480868392d21a0a57fc3d30b411f3e181865304460d2c31e813b0b820bea341caff162a2c8c5798305181a0a8432b84d9014213942898927125215842e98683120e12147fc832b02ba17ac0fd81170f9d2c8e31f82a12052139447288a304e224a258acaff160728245794aff95fe18c42eb8b030d330a841b584eb0a1e134413888e28baf19443a184ef0902204425a815d022e0af41e983d50bae)))) (q (q (ReplayFast.packedGroup 6 0x17441508a3d145a256451f8a05143a28cc2b082148b1f0b1c4c2858f04da1c4a34bc359067229b477045518aa237ca320c04b0d91154679e83f11e910d6611b83588197032c83c4473963e0cdc2e18cb683db07b419c83351d9107b64188f3082a337cc7a283e51e91052619c83351d8a370c11b8034815730941da8c08808b0114239864103da02ac41181510aa21b7c49481491291035637b80d48c8301144fa89490aa31b14239423f9c763c94116823f083a3d92239c04503da11cc2a886670dbe199c4a48929123a224423c864106aa1a5c6ce88d88d9b25244a3891d128218fc2a545518b7e32cc239c4730e16241402284f907220e3c2a8896f11b22c044948529126511ce27e86cd08e60dc4399c621148911ce27e86cd0e66289427c8a450c560c1c104801307220e3c0e282ed0bee030c2394733a04a04cc00882088d9b13f427c863d07220e3c2a990f5052219d439986cd08ba00e252fc91d128224cc775890e8e8b1d141e34a27888232d2512cd6f071d011631e80450cae0a8427e80a1144a289c4828a5f1ff20cbc31386210c5600fc39d4a5f844e0c54128825f1399289e4c88a25808a195c05082a109fa2894513834103a5295601180130245294e372832e944f2894022865709fa289c0278a47878e28ee1cf81da944f011432b84fd054202840e98a25808a27d632b80930b7d27367748f5106722b624d4c66d01360f442f149a781860ae454644a9825e318a022c0450951241611d8303108512a605084a891c315942cd901b07611676117859c8e630824176802503ca02c44c98a8c8e43194c1a344a9929612a4490444381ce072405f82ec8567160c117c7131fce08ba144c8f104e222ba0b3c4fd014209da022c6c5132201146504131878e135203ec07d134e08e4390407d849a08dc7aa85c31e8d01566ee85c31bc901160b382ad065e0b2438585a30d8a0c5427c823b0dca00a4026804500aa16042bf8391071e154438f82b9203610e4512801502620354115807d13e903565138df080ab0cbc3728045009a00a4009870b04760ab427c84d91ff20c1c315862105921b1418a8391071e039c2a8871f083a1cc42d08473058e030c22182ed04fa0a2421c87211352005406a89cd00aa033c01a808304560acc6f242898e163fe4183838f083a189c164889f051104c66de8dd11bb637740988de0913f090411b8f0f0b863c220b3c38f0c96406427c86c502ce0ae41c880e70aa6406c2fb826d05221e3a436c8e104e2227a0b3d0f50c96406427c839101ce154c366878f05220bb452285cf056e18ac19386f302ce10e2366c64b0c46189c01c8843058e1b346b7908285130a244368904944f37ac1ec8dec8e67154c33a8733007128960328a0d846e1bde37b83f107ca3ce237bc6f71e85282e71e85c31c591c863908dee93ab37e415a8de889ab29f426a40d59c42170c70b407d80fa03541ec8b171b8d035624983371c0d01961ae84b90d4201942f480d51d060f7c73f49cd9b4e36a40a38daa80fb374c6f8807d1c1526be1f883df1db51b7636e86a109720d724d6c04d009e0cba4d5c9ab07e20ff474049ab9d0a0fdc73f49a99c6e170c71549a79c5e170c72049a388e2219a36ec72f0bd21b7400046a99a7634da2aac55503b6117c35441718b9e05c421c49a19f5a170c7d2425b84e6092c1ec825a933f1ad47ea811f065d1c1e3838839011d26762518773877a1dca4cbc93f09c224b24cac519090a0b2c20583bd022e017e2b1805e9323449c899832e92e7264c55e8c9092df35bc20e8ff919ee0cba24dc63d181a0c143d586ab093525b631583b08d5718ac2b286aa91cb28742048a32895324b4254894490db25b443688e506f62d4456b496d88f225b44df88d692db11e431a89bf10e62ea447549059236221c2e9856115ae2fc43b2890518ea145467a81f11141112e236844a92d72e6c1388a94920f0ee484d8ce4915711ac605486794be17c2144ca2714760a2451548439ff20cac0258fd28b1b16341a5482b87723b5c7614813812216fa24dc49b0c5d0d061a0832e8fcb18d4255852f077215bc3048ba28edf13943f243c98eca1dbc6718e69079105f60be90fa8f2b265c3df87948f871c1c2ae47b580ea02a405a82f1053504ae03a829c8207040c09547b195ce0dfc4d347ad93522ba23d2c56117890e161c28eb48ee7158c19544078766041c20345ad89ca241a04ec8cb013a16b238cc3d30a020c6a38ac6210ddb140455746799f6a0b3230ec7ad0ee601ba2ebc74f023a1bcc39345ad86aa220a0d9c5d3021e3ad450581b30bd905be0b7891e8b1711c45ff45678c7a1d322b1c62d15b511463348450898b18744c841f58a3a07d2151c37d0545115e2d5845681bb0b7406e413d827a29fa25fc37914a910c628d87a486eb30bc33c4369890613121adc303189d09561268b74835b18c44b740dd84ba03720acc4e517f9051e115835a813b046c049c969035a051c049809d182e056421882550a1e2f341c083790f1613ac4ca4255835a13640498159182e10c40a3809d050a32044b68aeb182e121440884b50b5a045c12a4159812606b40a3809d0ea605643c58a08835b1d4c0a381ad013a0a841b483750dda267a1bac8a106f2238a1b4c8ab06f223b20d6c1ad028e024c08e8c2f09a20cac3138c810b9e) (ReplayFast.packedGroup 6 0xb1c0d3826904ce0ff42c981d30dbe0fdc505426980ae067c15682a50e16031c015823b0b46084e2c38898834f16fc36c81d2833f011402b8ff9065e047c015870b0c4e08ec31e831509fe128432b8a930cea067c383838f04ae173c21c82c70a6a00c44148212833f015c7fc8045065e00ac31e8627094219d42e780571ff20114197811f005618f431384a10cea067c163843902e244ea0cfc05709fe3fe4183870b0c5625cc13a40cf9a82371a02bc0571902015c02280cf09fe0a9413b817b00561ea40d38057008a033c27f802b033e047c04f820913ae07944d8861f073619cc0e4ca2d0bf5069e02b8045019e13fc152827702f600ac4eb8d8b019e00ac022805709fe0a9413b819f023e08241c7863d0bf21e3c24e80f783c6160c06340cfa02e015a043c86d121d00c606a8a0d0061020e1ac817080af011402b8083040607ec0d38087182e28ec5354087834e011404181fb0406094c4738c1714d60e7c0158057132a025c11d85a3076632cc15280cf0126089c18a808706561b7417a892d128a25246478dcb1c4a12f425b87a4810f011402b8cb3054a020c0d381fb0406094c4738c1714d60e7c4ca802b012e08ec06780870ea603da043c535010d069e022802b00ae32cc1528083019e07ec10182770c7a067c08b8327034e09a460b84850d5629ac13981930761069e15980c6819f07ec101822704ee32cc31e831505a2093c12e88e7182e08ec242899514d627342e789a906561c0436f863d11c20b1c2c78a0b07ee0ff2041c05719660a940158083034e013c65983150db216fc04f88e70eea033a0d3c08300ae00ac022819f023e32cc18a86d90b7e027c3ba88e7044a033e11d89cc8107015c659802b008a02443558083009e16fc104809f004a269c3984091815202d4176408380ae01140158cb3033e047c2df8209013e13540128a990e61015e02b838e80cb03541188a0d1bfa28c41ec8dfa80af00ac27f86c500ab110c1c84053809e128c38e402b808a0194197811f1ff20c1c3138da10e16024401585130fbe014c27a881300aa0e540d3829680ab18ac31082cf083a26a44d8402b808a0194197811f1b423fe404880570ce61734029802b071d014e316870b055a0e6c2df85f5046a1862015c0651ff20c1c385804501221074167832f023e3684251802b00f20b1c35b8a6a805701946d08045065e128c02b811f0b9a2fdc7fc83070e16024420e82db047609f41c881c912e60a640c88055045609046f88da91b7e27546f78015088a00ac06780530105015614a88d9113e015214cc891111a221444989c51115015e14e82991ff20c1c197811f00ea29ac3138da10e16024416782db083a2fdc02b89a902aa16fa1acc2c709a908964cc889480cb011403282251b4208140fe807914d618f41d083e902ba13d404888130db206dc41682e585220e3a112c065008a07f4102807914d60e841c782dd044909ce1658cb51fe20e52112c2cf03fa081403c83e9058e024411290250656353420e86b7081d0896167829100f21aac16380910c7a406c1128fcf0b2e166c3298d6e844b101427f84a10d860b9412583d904e5054623584711221033625283bd18ee15da032c38f040a07f402280910c7a0b7414882cf00ca328436c81b7105a03340a8902506560894310862b144618620a8c2910c7a1c02066c045194213fc36c81b7019a08940a8819e854b28244cb415189fe1b640a881da833f29741eb41518c7a0c9c2c78535105226841c98890819b011431e90250606194c08b822f018d019614882dd008a02442df864b20320194251849f0cda0caa032d0f5008a0b7414880910b7e192c80c84f5059e07f4032822504da1b0c250823b0a6a20a40668151160221fc21c8b01046e005446641519bea0fc479f40cd9e963a9c719802d1dc501963259019204a128401c86c280630d7425c86a106b201942f48030810f05442ea80871baa38946d98e011b9638e406682a508a5021e1f28ef71dba3e747b0819f010d17567b18e311dc23e6477c8fa7054a1cbc229454b9f5e302c61385d518ad0e4e71f82371ea509d6841841d071d084e70e8d4b1c4d00c601883391cc1023e43b887310f2219443586430a95011602286f7011e084c8e5823fa17a0cba109c991011f011464086f705920e3c02286f70e161b4c3648a9304ea130c04780a109fa10743fd8213050e08fc49789df13a643344ed423f847e16bc1508aba84eb1bdc3648a93014213f41c9408f8dee1b24549804505ce028427e822d03b6023c1e0839f0b9226142fd408f83b60b1c1fe80350b9210e42fd8275011d0ff67cb8f9307fa386a116c22d0b5e0a844a243938da61c2c1c98a93062a24140c289cd05422252364c6f70d920ab40508a05120a0e3c156870b0b4625bc44c46c9940a0e440228ca50d910e4e20e8392809b013439d46f7808a1bdc4af91328def011464086f70722281450e8a330ce629141838209002625640ed4a338dee281450e80450bf629141838209002628b64c281da943b011427e83710c4232045224a059b4201124acc36720623fc2499c3c1018d1bde1c785a30722011417182dd0bf2037448283450d921bdc050889983da1cca418cff103aa147a399c8dd10ca22641c0836a8def1ccc80c46c989fa13e42a98a450cdb189c36142158cda)) (q (ReplayFast.packedGroup 6 0x26b411a40f781da0e442a684d680a70e3c17182dd05a60b9c0f080c501da25bc0158481023e045c1c8854d00a60a64250878f0bf203da14cc4810dd2134c7fc89d71fd9014e24084d70c42014a01bc037119a0d54489428582ca2b2c09f427f8db206da139c285183e09da11fc23f04d314040bd41a78b7e069a11fc4810eb5076622c831b0046076211dc9350046103a117c4a315a908b615b8cfc8187030c05882ec842b3df41f88f6a842715e426041d38ca2048c0dd873b01ea15e426b418383b60f0c0bdc18302f60ffc1f983f91c3107460e88045808a0f7c1f88f7083a33da470383e51ecd038e0718dce834f0f040bd41118912121c01340eb81d6044453d419d884e2ce474c418382f6060c1fa83ed1c69060e70f83fb1f2904be097846b08e2286a097ca3908da285a07bc65109761efc0ce4053890219445848422809304bc11f402b80560124254832e805701240158119217a449c41c8fd4809300ac3c5802b01ee012427c872700a61d3c3e3851b023a0cac313878f0e9e0b942eb40f7809200ac3c584fe809332cc07b81a7009e00ac0c18049039330bc08e8772834f03dc4d6802b086201260248a46830703dc015817d833e0f042fa86d1023a10c4214840a809305f4015878b054a01242df8c17132a060c0f581ff13ea002414486cc830716fc60b89950b460cbc08389f512922514483892082fb00ac07b8049033e16fc40283c081ef00ac39a80a102f600ac07b8735014201242d185bf13ea25a406382c70b0e10e42a8817d065e07ac4a488dd1296251419d8335155105f60c0839081ef00ac39a80a102f6012431e802b0e6a028413b80f70cea16fc3e380490b7e031c2c3826305aa173a0bdc3fd02f60fbc0e8417b9c620fdc7d440f7809200ac28b87350142020a024c0f7005605ec0248183033e30bc08e80530e9e267419585bd0f52189c6004049805613f427f8049185e2672024c1c3155601243aa87a880930474396804903861d7c3138755169605f450a417b81ee00ac0bd90190c3618845f2832b023a0f020bdc0f70056069c0e4811d086205ec20541c981ee02841e082770eed069e07b802b033f146c28e83c081ef03dc015872703071e2c27c417d909626f207bcda1030603dc4b4821481ef060c07b802b02fa199c39380a104ee1e3c2e48c8107fa289401a85510472074a0c1c0f7005605f43338727014209dc3c785c90e163fe41838a2907fa30c40508035030a060c20e86008307164c116417d81ee00ac393878b05fa09dc652878e81ef00ac28d851709f219cc07b909901ee36840be867313ae072207bcc810b4605f40f5802b0a36145c17e851d062a03dc8128a250476297c0638551058e15fc34b8a0a81ef05f4015851b0ce218f4089811903061d544eb8209091603da0bec02b0ce219cc31e8849065d05ee3128483009e05ec1e240e39dca0fc476c40459c120f64705402b808a00ac4cf899105c2038a0aec9ad00f20e8453541519fe20e42041c53500ae20a47d3405782a224f4236890a80a70dc4333862109460caa015c0450056015c28980531ff20cbc0f08627060e047c3c78a6b01060ef42e78c8100a61c2c1978045005607847fc808300ae144c313878f023e0c1c53583bd0b9e0e7c315862100da18642f985a08107015c022851300a63fe4313878f0106057413382630bf20b440be901b00a63fe4041817d058e18ac6c0417d82ba020c029826300ae01142898ff90c4e1e3c13385f900560cbc08f817082bb0e3c022805700a63fe428986270f1e1c2c31e815d05a609fc2fc8abe82bb00ac02b8053008a3fe4316815d09ea189c197851307221c6c134805700a601147fc862d02ba13d42df4083808a015c0298ff90a26189c3c7832f023e1c2c015806d071e0b8c12b808280db25bc1c74053833e3204015819f008a015c0368053009e144c3d4871d0f8605f2036c057045e28940cf80450a2601b40ae861f0c4a18a42418b4b136217cc2d089590ab901b60cf8057005601142898a63045e08ec31e821300da0e3a067c493135e033a036c9d700b6103c51284f500b6144c1368b4b04fe17e4139889110fe01b4472847305420cd4375417d8b9205f20cfc02b03c2011402b819f009e069c289829903f6265453585cf074200e43c74299834e144c31e8fcf0aa908be4b4802b042b2c4447341a78a26128c19581e10c4e26740d3419f808a015c0158215033d078660687c8833f0574241861f0c52406428986250f1e067c0f08a25136107862df85cf182e26520cfc15d0c3e4064312851314c60c9c08b811f0c7a0d1c0f083e9045e067c514876f0ff909ce03e88d906aa2522134c6d9036e1e3c2e783590871085610a804500ae144c531802b0426144c26a82c70872173c3c789e1036d0856022805709ea1f1c2df4213a1ea44ea0cfc5bf04a6239a02bc02b008a015c7fc82c9065e189c18387c9023e29ac0cf821309460e7c252878f194a076a109c0571ff2189c022819f02f61c2c16483070c5a08ec18a8269055a0e6c15286730426180c171841d030a08544e6421380ae1c2c015819f04d20ab411d80c70b460a941094269808a0cbc7fc862709fe12845498ca50d85067e02280571ff20c1c197811f00560b243e48a6b0c4e067c25283bd034f173c3c7419f80ae067c15682a5018e) (q (ReplayFast.packedGroup 6 0x4401582e305ba07841c881bf082214c41628285148a18b431083d50af90046001802b191a004401487df03fe28942df86d9009a0e543ba81bf050a01b41e080351e820b9476c406d89de03dc0ed404d8056000c6468011005207fc2df82050fbe18f4148882d07221e3c2a9818280530e3c0f08029009a0cac3158011000600ac6b7806c809b00ac001832b107e0b44008830905f618843168391037e031414283cf0af900a60148011064e0784001802b14ce2912014c01103c209741688003107e012c0158391037e031429882c50246008c1e383d509a900461c780031ff218841c8862d00560cbc0b2857d05921c7c07887df05b6068c31e8011045a18ac64685bf0db201f407b873b009a00d40148e811dea3b6470f8f6f1e820cd406486b881ef13bc3fc839f12fd03c61c78ff90c7a0044310862d045a18ac001802b00db32341c880e705da0ae426d4011871e0b441978ff9000620fc60b86210c5a00ac1c88165037e15f41ea80c4800700ac0018627002201b420980ed90861e7a036c011000601b46d080eb9902186c4fc406d800601b401640cd8ce219bc01c8b69144d01b600880030c4e3fe41c780378c46093c136825d08b22a82008c0030c4e0cac7fc804b005609b4008841302a241c4091402d8b7e09fa008c0030c4e0cac30d8625005600e40ec84590a02128c12d4003805618f4001864d08260044812813306061cec4218aa48023000c80b802b000619341b88413103200b431e80cd00da0cac7fc821b00220814076811103a615947ed80f7072a00dc078406d805a000c06685cd00da0814114406d80561b1403680cd082603ac00f83c701d903ae184862d0c9a1a9c57f83d3082a0b3c1c740cd8d8a01541c74003800600ac32a8303019a03aa076c075025d0336001870b01da07f401685cd00560c0c812851919d2033455b86aa825f01e421c40ed8006037e015865501dd024e1818a44806f037c21c4003871e000c16e81e105a60b8c0498037005619441ea841101da04bc195862d072214042a684d2825f000c17182dd012600dc016852d025e00ac1e983d505ba07847fc829903a9000e001838e826309ac2c382628007024c01b802d0262000c197832b21ea0c2414c8439074e0bec0a34003805a00dc04980030263003403a80790d7a10e2001c093006e00b4015863d0ca204c40f190f500960c9c36d800283c73fe414c81478b7e09a2098c02b0ca200dc31e82d50a5a04c47fc821b04ba09a2098c02d01260a64001412f864e291207bd0f50871024e01b8093001a007c60b8c0d17be16fc0984093805600dc07b832b1ff2012c008809281ef1c5401540938ca206ec28082bc806f00b40158519006e03dc1e9809281ef303407b87c881271aac2b184ce806f00b401b85190eee00ac240863d0ca2024c0f185bf0c320cac267811f0d56082407bc5cd18ed024e07b8ff8806f00b460b8995133a350c08b811f0a321ddc01584810c7a1ef41938037071e095c26a40378ca2305c240826300a60b4420a402d805618f4016902502660c0c32a80370826346439d88430af60d2a01bc02b006e00b43859025026604bc04981470caa064e181863d0e76210c2c641478606195431e87130902045c23385f50b7e064c86c84cb02f504be097802d204a00dc2df822e825f00b401b80938e1607ac01587cf1382024c42e885b10b23ebc35f402d806e00b411a812f028e00ac20983d307820e441c790f500aa0a4441886c2828f00dc0168235058e04be015864d06e21b142c3802b08260d0418a80e3825e015c0718241046e3c2a097c657006a04bc7b48f1b028e3cea11ac02d056e0b8411a838e85cb0ce443f42358056104c11a82910a3e1b0a11ac02b144a19341b88413148a18ac11a85a085c30adc01682c7805619343f642b7805a00ac01b86c51ff218ac20986d304ea0e3c7fc83090c5a193415c8414856719341b882358bee039c1c8422f89aa08bc0ed402d805a305c01b802b046a0f4c15982b7078209a215bc02b182e0f4c159857f0782140460f80930832152c7d58f931f46170c05542b38d56133c184830715c508d6016838f046a0acc1e084d4856700ac328825d0dda3fe211ac02d182e0e3c01586ab099e0c241838ae3002608d46b7825d043d08d60168c1700561aac2678309060e2b8c3288aaf071e0b4401b832f0946135412b86b681c7377c1158df0805b00b4159407d9ff20614183841c805b0e3c4b78037005601f419585bf0c320cac36c802d135a17d411a402d8f3a132c07180571d523d340168e3480fb0e3c4b7802b090200dc31e811f022e0adc193842300f217d42df84d50b121fdc03e87c4856f25bc0158ff9060e16fc0c881850f8a15da159c037034f140460f81a683230f4c30c40f78b7e1862075c843069100de80b803680cb0354067833900ca21fa01bc02b071e0b8c16e80370e1640941818a450caa18f42408640806f0e3c173803701823242029c6510f7e168201bc38f05c60b7416982e703c20314076803700560e44280854d0dd2291201bc151071e0b8c015848105ce0b740f082d3018a064407680530656188407b841905320b743d5832f062a00ac258848d05c61e7426c80e10e3a00a401b82a1128a021e2d78894806f1ccc32382b3006e03ac0ce8086856724bc81488948533) (ReplayFast.packedGroup 6 0x1f0412287e880ef01d403b800502e61f02041c0970d5e07fc04186e5159e0c14088812f16060d0400181330b462acc15f8005059a015c6b388251201020e04b8acf03fe1884088812f060e1abc2bb80df203218b404180e38c422b8206fc0970d5e2b3c183857703fe0c1408880030946037c2788535105200147bf8f6d07e2383a06fcacf060a03a204bc0971046037c001809d12f6013206fc13d012f000c04e80df012e038c5a98902812f000c06f809716a6031204bc00301be025c1958621216a031604e804c812f058410180df0006128c25081712246025c2e4843708b203120bdc64b216905c60b0832703f6080c535802307d218f40b8801104be094405880cd0d56058c25d859c82e3128c19380030c7a03141d383ab0072058c31741618006037c04e8ff90c4242d40abc003120503a600184ff013a24941e981d081bf1d4c06f40e38cd2058c24d40df8006037c4bd815081bf037c00880e303f6080c535825104be264c0b180230b31037e07181fb040629ac06f81fb04060fa4001800502ae05443268161077a03a20b0c2cb01d314d407440df81c607ec1018a6b0046000c06f816102c7192c344416181c60c9c00181fb04060fa404e80030c7a1aac31781b90d8a2492071c0031ff218840718157a032054604e890281c73fe41838ccf15c60cbc08f80e30022264c685814995fe096408040e39ff20c1c6678ae3065e128c071852d0291038e19784a301c6052600181310189038e001811f01c6128425180c5074e0f441e98171087e14ec00280e9905203a20a3c2151c1904f636285008267001402b8f691f020fdc705412f8b722bb2088c011227e039414b40f789f2140432690b481e316f47dd40ef88fe0caa075c63321ed03063d580050181020e15284ff00b2020a074c0571efd038e05f80ad05dd037e1b48097000a072c0b180dd82e621a206ac53510523e12062c00503a103062808c1f00ae3df2032c13f0a762582026c289129100c60dd821f0ca2200c080402b88f23b2a00acac118be09c45d840118d6a3f5401f832e80070044001813700920e52008c003065e42f41ca80030d5a0cba001c0030f1600ac008865500061d5c18181330e1600c400a88191a320e3c12e804d05ba03743a2834b0996096a026c0110e1600ac00187570062005468c9025071e044c099825d009a07f40328fe71b1901961e98b6704b5013606189d7065100c60018011204a013401887610e110136008802b0caa000c3ab8303026618f4018876d0db601340778d1906061ac42bd831308ee27043f787e10fea3cbc3fb404d80220c0c01580030c7a00c42e080ce8063037c008c0030f1600ac00180110c4e0cac338861b0cde18941c881bd050a060401c80e9088208ea00ac50104e500460088da10022000c015863d0182106c40c8d2318320f040758075015202cc05a80b7182e2fb43c4801516d60a5c0328ab1064e084a00ac02b0182000c008863d1832106c1e080eb17da0e440da8c17015202cc05b80b50f12348c2d1881909b2195c18a82bf01c607ac06280150796013440f885310ae11c46584015815202cc05b80b50f1201e403a83c101aa00c40a480151035038e1e080e281d7000c01580c10836004431e8c190782033c39580250046004c3df83d304ea2a7422e8391037a1e041c740c1800600ac060800d003e305c61785bf078e08fa060c0030022033c39580c0819f29440fe82051559030600180110056009401180130c3a16fc0d3811d03220caa049c0230ca21c62036ca4702f500de31e80370b7d017635f891c809b0b5c2ba82ff01d500461c780030056013402e801105c6024c19581190e8a01b4691823e80db00440018093065618f40364093809a004417181570006078453280c1027e00ac316862100ba3ab480b850080230784026805d1ade000c015863d00220cac0898119012608243a281e501de206426684c100a6174406780d50672235446d88d72026233a077c5bf047d024e001832b0232044c015863d006f121c55a4011809a03bc0f0805d00220c9c37983070412011c21c8d6f0c4218ac1828093079607ac15f802b034e20641b884d90b460e440da80c501d61c942ef87650f0a15d449c8db1006d03be0268d6f0c560c9c0f0805d00221bcc22c8092806f00dc55c40eb80ae1002062c2d7018a03ac238844c81d7290461040c598360ed45ff4093800613542df90830bee01f60e0839080230c24310800300562ad412e837100210176001851b023a1c9c5be832b135a072418482f300b901b62fc8848809b000c7fc86210c5a0cbc08c811303c229443a7802b0c7a0044026822d05662bfa026c0031ff200ac0f0874f14a20cbc08986c5002100de51a8c58802318843168718800700ac0018c8d0022013401b876d00d900de02680110c4e3fe4001802b191a03ac1c780370059013600886271ff200ac0018c8d009a07fc036cda10059013600180110c4e0cac1c7802b0c3600e422c804d002211643138ff90656012c0158003191a01b4640874504b501b622c86230c3600b4168825d2036165a026c13d02c2113a014c4ef0ff21aec4bf4011871e00ac00886550606000c1c881bf005203bc3fc87df0d3100a632a830302664094385863d06b61cec421801b0696093c26280930a621e02008c38f0006))))) (q (q (q (ReplayFast.packedGroup 6 0x14e04e80d4806f00dc04e89250371008e01780150ca2008c646800300a62ad404980a9002230a42c9809d0091014e328862d00460c2408083d309760aec20a402380060054646802f0046031455a402380ee000c00a8c8d005e1d0c2d183090c560bd43168651003e004c1e980e300a6052437784d904220cbc03280bb013a249401184d70a4223744a4894b128a01140f44023813a249409686f9004603a433b892501ba019c5a78cd90e060cfa032c107191a0f0403240778ca20054017857f0126004c00f83090c4e18b43288743010602c42be84d70a6634bc8198b6d086a10cc03b40b186122af409f4093860e18b428b8ab5001a01d45f6857d0e2d020e1e0814702bd019605881d0802b00bc00a8305159e0022024c9c100f2216c49286ea802b00bc0018015156a2a1404e851d030e1b1442d88511082215467c8846802b00545a48003005e005407b806501260274492804907420e7c1d281010b2e058c4cb813312910126001809d0e4e03c4492808302022fac27b80491ed5024e2dc801480930ee403340239eee3e0c1f28e12802b01940118101018200bc001809d0d8a249402480cd073e1c343938beb09ee005404185a71f0d01262cd8c151ff20cac127899709fe041c08e8f591f123e1c2f3804880470304017800300ca02742dd8925004603341cf83d30e1a1c9c5f584f7010604cc7b583b91849008e001802f00ca030404e85bb124a18f401181c907420e8c01c8c19002a024c5f584f702663df42388c54812716ec04940238e4e16ec0098023003e036c0e8825900a50306060839f005e1c9c00183d3013a1b145f584f7124a152c7be40c1805e058401c80c10c7a05aa060c10300ca00bc3938565027a03020b5c19f07820474357861482bf18b44b64103805e01942dd856502060f040af82530e9d058603283af027a00bc1d083af00ca040a0afc0130046007c081805309fe05f209ec5bb1f91040e3938103018303042cb41038e4e03042d082590fd5030631086511ff213dc0814065800600bc03280c10a3a2a1455a839f0e4e000c04e83d30d8a249406d40c1805e000c0608ab5150a19cc5d0809d0d8a035642d880904e220ca060c02f00ca0e7c39380c102f6000c04e892507a6036a060c6c501aa00bc032839f0e4e164c1d480130006033401c863d0dc20304193858881ab15fc03240cd80f20e9c55a4065805e019406680390fc60352088c4ab04662e8c297848e81ab1b1400180cd007200bc032851d1a5e02744c98abd124a035421a802f00ca14740018a85039a2ad40c5802320650356017872700062a1455a8565153a13ec5f580d4819b019401780cd02222f9430d90b4822300bc001806500f22ad404e83a10e4e249406685c90a02307c6b58d2e819b00bc0018079156a0274011845d0bc6264c55e82bb027a04442dd864b019904460018925022234ba09ed033086607345b641118c4e12cc0dc825f1ff103de5a990b50c420cac08e80f680cb01940178111027a0f0408e882e827b1c9c7dd41118b760192047c7270762023c55a89c11edd040e0be810280cb04f40ff8065005e04441538932827b00bc03282a7183e0f04063810300220cbc0568113027e04f2032c003005e031455a806503fe1d3c28040658006008c017850102c613fc08e87270a360dd46ad818909ae118c0d78064828f117465a4103818e097c081413d8006031c081913f04c2096412f81ed050e2962097cbc11785040e09783e702063e541f08f90825f1b5c1ee8f9307c63e3a081c3ed07b63e6a074ce0f1eea0f947bf40db89ee2fac29a815f1f0902c626489250ef6036c2d583b909321cf4307852f0f361974302856e811f023c0588c2281bb027404140db924a13ac3bd40cd8aca116420b40838106316a055cf6b0156023c4b580b1876a0ee4603408f876e0ee45fa4083975e09c455d4067825e2a6a02fc469028501266138c57060230fa017c0030106017c008913f00920394056806701620334529825f005e04f43338a53020607ac002808e819b020c02f804901b602c602f801100ce03a452981ff00be0044056800300ce03a4529825f016244fc066804901061b1409e810314a607ac26c863d000a023c0a588fd01ba02744a48107124219ac489408f811e04c477f8e7d02d63bca09ec305104104c62d88bb681d3017c0088083009213bc28982810ab101de3df83b080bf1d4c041800300be003400d80a9016602dc0e380770246144c07484f5191a14fc2ab40e980be000c062c09d0ff9017e001808300be031404b8acf03fe18b4310830906820ab40748005028e028437485330636117c110818d026103a607486f90ab504ce7bc85c31f1104be61282711739031602f80970d8a2b3c313812f0006020c3ef84d9059a04cc0628944826704cc2d58bb682670b3406287e5124103a60d4828481bb42e406e40978d8a025a06fc7e5122a238c48b844710d503162d88a0280bf017c0ff80c5055a000c041805f16920314567862d0a260e6c16683b3013a2cda062c083000613d4277809d059a251443c88f1125a18cc223893680bf020c06f805f0eba0caa02fc0df0106144c0018117023e03a41cd805f078a0e8401c80c50d862d4c2e740e98c5a279202fc3bd00bd037e04184f5012f000c0624083810630343e887ef0faa) (ReplayFast.packedGroup 6 0x56c1ab80e90e16000445f415b819a0004074870b035206e40ad81ad143506e60dc81bb89da11820dcc001019a22320d4cda101d216d400080cd0e16051c371815f9e0e28da0adcaf706ae285a074c0030542033400080e8828f13b41b540e981d20daa062c0cd018a0622080cac306f625c206dc011117d033606d85b5019a00442b940db819a004406d814702022be41bf89b4828f000400880cd09da270c1bf8b208203033400880db0c2e09f4113800119ba1e643c886951f6604040a38b2b101e06e20a3c37f02b50406066801101b6368430b40db8002051c066c0cd0cb61cac06680110002036c06684ed0002242c31887a70d0a0004080815f114d04066408001019a004406d84ed0022000431884ad0bc22bdc4388a4f164a01fc57b83b70201057e1db8d0c819b0a841cb8227000233743cc87910d2a3ecc066837f06fa21c4640815f13721ffc0d989b682bf33743cd865f0f32150c3c9867b0eca052a066ccdd0f223ecc3cc8695072e004411381a902be03344068afd04fa06e60d988c282bf33743c9801102bd06a66d08397002203720c6c1f70fa5051e83a836a8003051c0c680010b6a18c40d4835710be224c1bf869315ae3b1a0d4c1470e1606342da8631118a230c56b86930bb605aa000c72b028e1c2c06e800101af144c2da80d706d5060e42788a481af13640c180958c3e18b48a340018002051c2da870b01ba025426f836a812b051c38585b501ba06a2000c1470e16035c09281b919de283c000883f012906e60a3870b01ba051c38580d70b6a06a60d482d706d6259428741a997ae0daa0c6c1471b421c2c640818d0bb604b20c6c18d035106be3b28768835310ec32b81a906ae22141128460835316d4461904706d60edc2d6418d8b6a035c06e8d631589035e27780d6828f000c0a3818d0b4a2a1a0a3c147034f000c0c44147828e00440d34147831a06ac0a3863106a606a446c4147828e00441b584d901ae21120d5c011150d06a63498ad6828f00440a381a78e5603720a3c011034e0d4c4668147033d069e395801117ae06420b0c1611b2d068e1a988cc833f1a44467419181ba0daa0c6c0c5031732040c4418799ba061c3c941899b9222c4537410b85f2042a0c3c0e306d5060e20585eb07d60e6a0c0c01113210166241805882fb18d436a417b8c8a11520b9c075062219cc14e417199e60a4c3a6416b90c60dec459416386fe0ddc4a8416186fe0ddc4cd415f8eca428c461415b938627240a789c6829713b4649846b076e428c292852708560e6420040e399b2038a0a4c9f106fa276a0a3c4eb076a18c43498793190a197209ec4991a92171c437408396aa0d5c04141339d8e230a07ec5d301f904b62e284bf06fe1a6a08fcac509d22f5458240d181a2224a086c4ed117d040e461837714010406236842e81ef0dfc1bb898681e30dfc1be895c81db039414f40e981da0d5c1a980e881db2a441aa856881d313b44fb40e381c60dfc1be896281c7292c1c08978819b03344bb40dd81ba0dfc1be886081bb225c1c0886281b713b406d896706fa25f206dc38106fe293a06ad0d1118503361c0837f1491031e33d868e818b000c04b401982260c0c31e81fd00321e841d6870c81832a1433987b4816301d405480b50fad02ae49b84091225011e02382f28137235c1aa888e812f3a44008888280d311ec034407380e63fe40fe8a6a81271ee4446408f89da229a041c88d09c6222203bc5a70fc900464b4801080cf13d4811406588da162a02fc30301d9008e28980230df5009e01381bb01ea134a024c00d0091014e08f881d0aed012600f83c7156d005608b811f0c7a009c35d801480470a0401140458b6a0daa01bc3bb2072322a018c9bb129100be26c870f0549008e0d581c70ab9005608f8a1880231d4c00881ff012d0046001802f002a18f4008809d1ff21d3c31386211a6a052c85a892500460f0427e80a10155008e017801500223fe4313874f0c4242d4001863d013a24940a58d350c5a08ec06e80671ff218b431090b50c561d3c001809d07820ee42dc808f1ede0f4c4e08ab4802300bc00180230d8a00441828b7d159e0274050803b1289004600186c5005e0044018832b023a008c01b4031805e0044195811d00462b3c7fc805f00061b1412980a109fa00c2008c0110d8a00bc0018045156a02dc05a809d0bc60122022c02300220054362802f0a2e000c0298045071200da022c053065e00443628023182a026c128804480a70044017811d0046000c3628037814213f400281311f0d0046011802f0b7600dc55a800d015202dc617801106ce13f41e380c6806f16ec1848003004600bc0a18037073e161c2bf8727014213f40f6809d124a2e143658b86806f008c2dd862b0c4200dc197825f0dde011655e8003005e0274492832f03d61abc1848013003e005428b903319a2134402280a10d9a24844a2810d126d00de01180030b76168c3158621005e047405084fd006e168412c809d124a3dcc70683e507be252447e833d129500de2dd8023005e047427e80a10612050c0018581006307b404e88dc804700bc31e80230cd23034182815a804700540178c8d0006008c5678ff9065607ec1018113006e00c40298ab48063007c1e98030806f00bc011832b02263fe41018acf002a3234001825f006e)) (q (ReplayFast.packedGroup 6 0x12ec37085ef020207e2011c0850a36195c52b8017027218ec47d85b5044613b402d865500be240423887d911e60edc6cc8fa91f2a0c3459487cb0562008a042c65714ae005c09c8223010a026413386e1007e04d204cc5b5002e23ec32b8a57044613b402d805f120212ec3ec81eb03f203dc09d90da80b7195c52b80170b6a088c54f805b11ea13f41dc8f970f96080477686bd0aca2a8202dc5b5002e2a7c32b8a570446026409c805b0f96099c370803f0cf9026632b8a57002e16d447d8bd10446017c48084ff08e23ea202fc65714ae0b64132805b91fe07ac17440238c7607e43e687a0802f026400180990606005c01180fb0b96016c00f807918fa1e7c01c89890ace210a02dc0170132008c07d870b03fa081431f81eb204a16d402d805f0a2e044c556821d07a618741e088f3153a05046c1878c80b7172c38581fd0ff22d2c0ae80388047026432b863d002e03ec2e5818100461d5c0b3874c8047026432b870b204a008c27e80a101e1008e04c8653023603ec00b85cb0c7e1c2c0fe820503d60c0c5358b4b068e160401183bd0f760a3c02d402391e61a9426c802282370c0c00d80b318550126063812a802f026400180170caa02641818ff903d6409432b80fb0b9616d431f811b183e14040c0814101e209dc479851d009200620a0c28b028224720a3c3031ff207f48128a550209046e1818ff903d616d43ab88690302046c674857b00c5046e0e58b3b03be23fc0b68f06802f026400186570132005c08d84fb17d60c0c7fc81eb204a18fc32980f1030209dc00c86a511e50516089861c802f0c0c81280b3002e0d142c2834882370264001809906063fe4812804b03fa29ac3ab863d0cae2f441a784ff030209da04cc0fb0132195c6d08a5681f7026432b85be81e30c0c31e865310860d6c86c80fb0af6094413b862e818f0074006820a813316e43958223018e03c42da890101fa046c04c88f482371f6432a84ef096a016448441018276436207ec5b511e611b41db8144818f1cac2dc80c70b9a23ec27685b5120233743cc80b911fd03de37887e6818f23ec47985b90b6a03c42588901076e115c23584ed0c7e3374292833d0a721e4c1cc80c6810b00040f588fb010a23ca078c0f101fa284c2dc8a9f0b6a03c408d85cd19ba1e4c28e890101ee23fa07ec0fd141203c408d81010cae13fc13b88fb084a23d42dc85b51202336c3c9865d11fe181c4df411b81e2046c50988f30b720edc2da890108da051619e88fe8237046c07ec2d501f9046e47988fb1052115a080c26104be03e207ec2230ca60e3429e87291b2103c63958011044603c207bc5d3079103c63298a9f0b6a0d1c18586f106d5038e001809d8b56027206ac7a70e7e03aa04ec08103161e2c54380d502b213b45bb4097915a1102012c02520ad02062d58081012e046c040c0030102038c1a980f10219020607183531186020404e836b01fa03dc2958a8681ef15b46d0812c81c7038c34180f1800603dc1a988c306aa027404085190c7618cc45e886315a203c445940f7813a020428c863b0c66062411388d901ee0d7c078c52b079a2a1c06e80f081ef03dc46984af0cc22194464884f029a05d446840fd870a03f2071c09d0102146431d8101079a0642040c081034d032e2568613095e199433086930f6605343c181b106de14440bb81a5070e032a051c95706f627f204cc4eb1de102060408011028902060088cdd0f261e6c39c87490cbe051c071808106a6230c04c83850145038e66e879300220dac6d080e2828f33743cc8011013a051c0c385cd150e02e406a4147813a145466e8793002217242ff85d1079203520a2c4eb033d040631f80f7205103f666e87990d2a18fc14585d3021e17b411e8c2c81e3174c3198f0701fa30b463540998022230c113863f19ba0a2c3cc87910d2a3ecc078850d021e06cc04c814481e30044461863f17f22c2a040c011028e2b3456380f102020dfc040898a81e318fc078814b14b635545304147802218fc04e863319ba053c81487990b9a051c05c88c306fe26320accaf5021d053e008863f19ba40a43c980f112e22fbc5214101813a173431f863306d612ac56680b90201052e31f850d02032de46aa8b6081ef03dc0804147931e2b4a051c983163a2c2c59284e90c2231240b48816813b027400180a281d31d9456b40a381d2028c0d140e9916e028e2d580a2819b1b4410640a38236028c00081eb019a230c00081eb18ea3c1c3b28ad7031203746d081aa819b0dfc87340a390c60d4c43240858c7e0edc2768084805325047e289308003000447e800101460334014870b0d8d00a6051870b0002033401480e9000203341db81591ccd03a6572837f134900a600080cd00521eb4733846b034210243d840298002033405186f10caa0c2c33483431b7218ec01440cd8002033447940d78b2a3372066c001019a06ec47d40cd819a1c2c05140cd8002195c52b80cd01ae028a066c001014616d4253836a818b053459d40a3813a00060668001018a1c2c21d4001819a03a4062870b0002028c1ab88b68147279c1bf8952800303142ed80e9018a1c2c2da80010146051c0a7877d0efe1e143b2867b0d0e197c0a5414f8ada053c56e41478e16176c2a340a3818a1c2c07480011b4204b468280a3072103a607485b5028e) (q (ReplayFast.packedGroup 6 0x26405088fb01722f2c2d7809f077215d43b590a9204902e623885a9113a23d416083b916e5028602a804f110502660278055011e220c04c893d114e177449d4099809e220c3ab86331202227413785b308e230da047c64f19560154042809911f6027c0478ff51169027e27388f4811f18cc04788f481330154209890111f622d444e837d08e218cc47b827b11f102160f5870b0109023e1dc811080bf18cc7ef4055a02e0e4404789dd009e3464811864f00aa017c1c740638dc607c411e824103e629342928e0280bf070406191bd00c6017a02cc05907210256449888d002a2242047c38f009e020c1c8405787820b5c02b4085809e00ba041c39d202e284203ecf17048e3782036cf11048e376202cc9dd03820e3c02c80c32379017e0e083450bee45f202ac05513ba016402a89dd009e0e3c061807d237900be017805e80ab0e3c027805480bf21ec0f9889680b706743ee40158b4e0052027c04f0e561b1400085db0099015e02b8f1a80b31d445f040178022005a029c8ff11f623dc2d3852708e219141b9404f842e013a028c5d30d02169c0eb404f8002240a00cc3b90031012e238817a809311c454b40458c6608cc19081108033169c238840d19b6404c27387250eb21df42a484030a9e17c402880d3033220d200ac4710d7d002e7d788ab18ad00060058003009e00645eb80150016013c3c580190002037432c85b50c6612b43d3860f0092229462688a108f6011424b83170ad61a2a024c5b503ee3c7443a80448033002c00a80010b6a00643c5804b01ba00bc78381328033002c00a8001009e13643c580170bb604b428985b50c660064024889b1146060c430404f802a002c00085b506d61e2c06e402f83ee40f200cc8b31176218c42788bc802b002c0018019179a005445f8019002a00042da88b9117a013c66e847b0a4a00ba027c89711660de41b54015803200042da8015114222941b5831f01ad01260fb89750a12011200cc049021a012400c800101ba023c26c85b503ee25d402283b3020e0f5c3ce861f0c5a0d1c11180828093006400085b50321006600c80490002023a024c019021a13642da837d03ee25d42038044803300042da8019009633743c9800900920df41b54019801600042da80190c7e33743cd865f009e293c52688170a4a06d48e589b2809f0dac0048a7280332dfc00c85b519ba01243c940198b6a33743c980950031012e44b835710f501263f988b2808b18cc06a402f86161e1a013c4e50089008e04f83468017002c008830300023fe4812804b013e1c8200bc655096a2044090830f0276088c1a5400b800216d4319889d001623d400b88b506fa07dc3d380eb1fca402c30584910649002e0118001113a002c2da87f9076625d445a4023953e005a00cc765054620546864017800222742da80151169002e47d84ed11f2000444e88fb0b6a0cc4005401586fa0632005c63f19ba0dac292879b06f20df46ab87af0632400432f880b0a920ad406c819707150006000800300160054000801100320004005870b002216d400b9025009602a4840863f03d623cc011814109b201b2011c001002a002c329811b003e262200cc5cd18fa1ed2005c0010046002c00c870b03fa40940258145028d0066000800b00461c2c812804b060618f400b85b50cae060427e80a1036e38ec32980190db6064c69d400b8002000c01180010e1607f40f5902500960c0c31e80170b6a23cc31f8181036e009c005855f0ae214bc3cc84a719b9009e32b80a10d49008e000870b03fa409402583030c7a005c2da811707d206040db8794802b000400180010e1607ac31f80230b9a23cc024800100461734339866f0e1607f40f59025060600bc01384d917a2195400a402380021c2c812804b0046006c03a8079009e10f428c8d10809f008c000870b0c7e07ac4798049954e1a92011c0010e16004400b85b500461d5c0178d2f17b206da017c0010c7e1c2c0f585b5009223ca011c0010c7e1c2c0fe81eb204a16d4017804f14aa041432b8beb0045013e38581fd03d640942da805309b2008a017c0010c7e1c2c0f585b511e600bc024cbcd028100be000870b03fa07ac812804b060618f400b85b514d6045c01384d917a219540c081b70e261e8435440278c7e16d4011c28b11fd000601180270f16016c0008ac50046368406885b5026613ac0ac4001802e008c6d0805b01a2009c2da8133005e173400081eb007f03a463a402f8c7620b40db8391038a01c2013c023007e0b54013811f1b42034415f85b500bd009e011803f05aa009c28d8da101a20afc2da8657026615842e9810f205a00bc0d7877c804f008c01f82d50092009c08f8ac50b6a3bc2024c5cd05220002013c023007e0b54024863b002e008c6d0803f05aa034416d86530b6a18fc0428481009e000428c8071036e0c3409981590172174c26c87b70cfe34ac02c85eb0a42009a027c2bf0ca616d4351804f09b2017a042c0231b4200fc16a80d1057e16d4041805f821e04ca02dc72b0045013e31d87970f3a1204338804f0c1900fe1c78023802e195c52b87d900b6008c11180850402300c3e58267120244fc07e85cd039d008e02d86570fb2295c00b85b511f613b4111805f120211c4042820104ce099401f82bf0be21df466d88f5027204d401140858446) (ReplayFast.packedGroup 6 0x5c02780350f16000431f848d0c62150430b8cef004e249c32a88c10fe221cc498877108f623ac17c80ca802f013c01a800112361e2c0008027002e249a013c0010c2e009a027c0350002013c6468944809f00fc0008945006a1e2c01a800100ce246c0528a2f204613646778723124d011e89180e1217209aa022c523192d00d601a8047007e32040228001128500d601a8001128901160278045044e011a027c0350002314402285b3006a00042388aef165a310455d4045808a000449c4047800210ea022c001008a011c2da84ed02920daa023c045006a000451e4045806a00045bf8a2f035a251201fc00111f900d600088fd000200d40069017014a28bc49c902309b234642d1808f128500d601a902309e2405c3628058806b1b141c88083071d00664608873124e23ac4988637109d003631a8637160d000600680011206000c00c40238ca61dc200cc019001a00044634019809e00340008087009e003452b80191b420034000801d115d007e29287828033000400688c70002003400c894b0b52013c52b80551291007678e89488037194c1b04019801a013c0008894801b0064059801b0c9e013c00f8303001a3234615400d8046006c006801d0e16082481281231a32000c2db80c08047104c327811a803f0064027800d003e193c011803520320dc427a83c70fc200fc1dc85b7018e02a40069081016a02c4178889d100201b201fc0350c9e406400c8c73004613d402e87e0806b405c00c8079006a003400f83c700ea10e4027801b024e031c01f81730e82016a01fc01900f200d4006801f078e01d405480b70872013c01180c7210202cc048853b00c6015a01ac413009e006401a88f9004602dc059864f0a6e32ac06380b5015201e403a80b112020bc444e880118de0b0414185051e2d00d668c85b70826006481180a9181e008c02780c7001a420401f8091105200bc03e40238032013c3e240198c9e0dc42db864f00320dc42d1901909ea13640278035004601141819025020e449c38581eb068e1604023805f07721262023c003123a158448f85d317e20abc3ef8bb2808b006401a80230c9e406427a84d906e2323431c804700ee2404052804513ba43ac67981711a1202341e08d3904950116034816f092a1cdc3a38045012a2c72022c1f3008902565898adf0552260a03bc019191a00d4011804700d2193c80c84d900ee26fc47f4077803200d401180470c9e406427a83710c72029402e89dd21d633cc0b88d09011a0f041dc824a80d311ec23c892280bb193c1b885a3203213643f280a50c9e0dc42d1901909ea13641dc813d0e7a14bc2ba81f302d5011e00c864f203213d41b88c8d0c7218cc47a80a500ba27748758cf302e234240468047041e0f040f981290495008e3279019009e13d40348303004501a632783710b46406427a84d90c7201a43c5889d11f207c447a8eeb11e607d426387e480d3193c80c83710b4613d426c8c8d014a04b431980de80bb245c471886b109e245201ac0190c9e40641b8804f0b4613d4646803500061c2c0f5805d00d202f402fc73d0a5e3f3202ec04f140d008e0118a44806b0064327901909ea1364027805f00ba00d448088f9110e11ec4df8890806b193c80c84f506e218e405289dd21d633cc0b88d09011a00d41e0824a80bb006432783710b46406427a84d9191a013c052863300ba18cc3f28163014627ac4a7884f13c5017e32783710b46406427a84d9009e017c3c5888713a21f9202fc04f0c9e0dc42d1901909ea13644a687e5110d01765108955143e213c4fd405595ae1d94638405383e620aa00cd0c90c720064812805300aa193c1b88919020e013c2d18fcf09b2241c49d4055a192006402980550c9e0dc431c870b204a013c0f581070b463f3c26c805d00be241c4a3405f8b4601da02ec91f08e2017202ad0c90032013c38581eb0129011649588ef021621da00cd0c900a6013c00c88fb1202220c2d7809f00ee23d200cc05300aa408c26c80a5003222fc06889190772011200cc04f1a32168c81184d9014a006402f88c51a32168c81184d900ee22e2039c3b919b601ca042cba30c121f6a02fc1f300be247c47783b906ee3f9202fc05f06ee238c03bc3b919b611c4039c72504aa100a00cc88d04fa01cc4f4801913e501ce443888111260ddc03b405380a61d5c0018055030218e418180730906193c812870b03d60d3c8378b3b06e2104c47f85a30a6a3c1c1b2877904f1014e3278cab00aa00fc2098053120100fe01f893d007e013c68c85a320461364327841306c2021446281f301320ddc477403f809e34642d1902309b2193c2098361010a028405c80c301a200fc46140d186ee23a2061cf07127502e631981eb03e6090405c85471186158422580bb15ed02e63498ad711850286327841306c2013c68c85a32046136404280b90132030c57a80a081870ddc00a88ec8133104c3198f07013224a205cc1f3047a02865b789a2810b104c3198085147228ac4e78098810b021405089ef13fe0ddc0af40a18c66023c00a81028133456c81040858c6602144f789ff0a8a2b5c51b408588260212047c4710f45021602f831d13d6278c4f6847102f60d8c5dc405f8c66017c0da8395057e368a011c30300450156864805480471c2c812811900450156047808500aa)))) (q (q (ReplayFast.packedGroup 6 0x240c1af88790076055c01c8937029a012c33a8945199a331c0f99073112a06fc6be404b9b1e332201ac5cd005221e401d8a8f1b1e24dc0a68cc903ba012c01a402990f200ec4a48157020e1644014804504e222bc2e68fbd151e04d449b8035018900a64a4810702ae16444a28561102224b431d8515079a14ac003894b026215c43b18fb3005224da01dc03b1206055c395805c80ef1bf40324075880a0ecc079403b82ae00ec4a582071902240a01dc157007222bc1be8949128a07ac2a085e50076004603286ff0a5e010c008403b82ae22bc4a28903129200e4083803b0b222044496800111ba1924098811508fa24da01dc03b00db09c4022403b8a0600ea034c78b1205019e4818c8100bf055c02e404b8a32022a01ad13f01da3f52013c4e10095006e00d8035004d01260248231046e3702024cdbf048e3ae2022c0490032237c001803900020112024c6c5005d004663a8b99003200440fb8038805f23c4000802f119101161a888c8805f0d4c1aa80390022006600c84d900d232cc02e401980ea192c03a805f111e18cc00c88850f4e1a14022806900720c840178370808b006444780450432221c02f8232808b01240228888809301a4209805c808b01a402e864b202e35d400c88851126223c02f8633111a0114445402f911e168c359401980d2019c0368895003201a401c805f111e18cc03b802f095e198c000887f05ee0c9462284131112405c659889309b213d4024888c80ef006442f805f111e18cc44588910ac21e9c03b800110fd01de0348039111e18cc568846f110211ec3348a8f110d00664478891003221ec044827111010066447889100d2017c04681951126169c00c4075912a01b6447801b8002006a02fc05f00d3000c441405f80720dfc1bb885f110201b402f888d111e18e40fa8885112201a4228807480d301a4447407591161a7c443406d80720dfc42f851706ee2204334837d10f6223c02f8155180222144488069912615848538bf080cf00043b3401b8cae006a01fc03f1665007e00f8e11046e3cd2021c5a300850196192800105ee237200dc0e30035016e32b805c8073019402e80670826016c4628069007211c445f403980b6231403488bb0c8a019c28984f508ca157423688b7014e230402d88c500ca21f4290806708b6230c6708039151e00ba034c8c11186016c462806510fa16a445d8645106e0dca032c05b118a01a445f806511762c6c32288c10a0e230a032c0650b760424033406980ca019c32585bb06d9019e03388bb117217f446083b900d21dac3078d1e80d3016c46288c1117236dc461406780ca22e4460806700b623141c1840c80cf323445f40278cae009a032c8c7004f009c00d40638156252202fc01b0006017202ac913166221e2017c02f00a9013e28e85cd009d011e00088dc808700746508001127e024c4ec80da804f00040718572803b0004013801d1942237200ec02700c600746508878803b328400d80030036017439580270036010c489805d00ca231c457894502620072021c0431942009c00d8da1129611b44a28131076e0cf44a44043804e010c65088ae80871084013806300be011c650801b00ce252c034894505c601fc21083b700da20fc7ea86b5008639b2036c01104d603344d58dac80d30044013800680cf017c00880271942001c2f2807f004e11b44a281310de9017e1c0802700d2017c44a80670556183c44386350959017e0f5835100da13cc33382ab06e2017c26c859f077e22e2036c0270036000c463406980fe1084034802700c618d403688950556221a036c00100da01d40708cbf194e08e41268d6f026e31fa03accad217234b2036c249048e32fc01e8c9480d301fc1c08421004e018c14684ad057e183c0338249048e08c4034806d007a42e46f1406d9cea09446da40698eea107c73b4067912a13cc155888919f6221a013c6570036000c03180010102009a032c2e30ff5018e3c58ca10035017e01280111175017600081890666231a01fcb2b007e240202dc8b5202e0004463809d118100d6008803480b30a3c38e40579966006a02ac8a9118207bc447404f811a209a01fc001013900d6000809a805319142e98980804b00044688025000623da013c0010ae5009644483511175008e382869c803f08e41268de8803700040a840199e0e07ac05d4017817e02b4178400d858602fc07382f0800f2ed44574001800e00043fa4007800223f40018007004e00040068c8d003500360138001001a346400d400d804e000400d8653000e005c000863900ce00fc80c891b124e029426c800d0cde006487589dd02e1003600080671236249c23c84d9007e02940068639126214a4011874b21d6070c4ee8cf31a12007c147890d041e00a418e88c08047246c00cccef02c21c8a003c00111fa006401380170002006c00089391a32408c2d184d9202e250c003806500461494498402395ea219a003cd19000214740aa80bb126200e40128ffb0a4a001a00fc5cd011a14745454019800223f401a8001004e24e400c80230002013c36c812f000200340b0836b188e2ebc4e58c2308f6007a027c001004605848118cef1236136422489308033006401380010826006e21d89448033000400d8018806b368400b4027800223f43958017800223f4000804f0876) (q (ReplayFast.packedGroup 5 0xce411582390016089c000801f030a3adc58c832f0071007e0088023066a08c411c801f026e3d6a011c011001600040168061049a310c3ba8023006a3bf40b28e93006209f41478e77019200cc5418eee806300b403082271886081c0018030806b06d41c88031805a0184005801f006200e2016c00b007200bc0168df7044e000401a8b190f56001479a4035805a008c008402f80060072016c02900220d54005802f194200b41218011044e00d45ac80e5052a1a34197403580820d32017cca1005d00c60008753000900be00f801106aa002c000802f15e21d4c492402f800600a40088355001600b641d803e805300441aa9017000d002e1ab800a803b089c00e4011844e0044001801d80b6002c01c40158c9619a424d805680230004465400b8016405c00883510002236c46b81f3002a2362008c3510002235465983510002323400e84f511a2168c467805311ad002e1a88046801311c42d984e700e5001e008893f00ce252c00389131292271449b40079292001c48180090a5601141388da1115d002600385191292055c01c8031128a04c4004887906fe3c748238c1d00ea22ba004c945129600444a4804f0011001e00381570072002c43c837f0b2218dc01680290b9a240c0ab8039001621e41bf85910c6e2514257866300ca07cc4ad8894805b07ac03b400b80162524008800980120a22005c02900161014037402980c6002e4818007124200440ab8039005a07ac261894503e6225416a8153052e244c005807b077605f41918028805b240c00389211292055c01c89450ac2017c16a802f06fe21e4662802d1226172c1dd829b00f64302017c9491242055c01c8637095e0b7c331891300ca33142c8402d92962524008893f109a24da003c157000e0134457815700720df400886370012164403b401182ae0044034802d00aa018c4898949128a001c2b08474805b00440318937122601a443c803b129200b44a28561005e172c4a58131076e1b0466a856e805f144c31d8b4b19d6363c022814d03ba00f414e402d928a24dc490847b00d2055c2c88011122615044a48561008600da014c913126e018c2168aa2802300ec481894902ae004401488af128a022403640298386145407c85cd011a20f416e82d503361b3c0168425012d004628a803b120625240ab80390c6e21e41bf8029006a00bc33489450ac200442e683cd151e24840928ccd03e62254827800100f6237417b8d7d126e06d4323847b0bb205e2008c949128a00a40ab803910f20dfc2a088af000e004201ac029006a22bc43c894502ae00e41bf863703ee01da01ac0290a2a055c2e68035024a) (ReplayFast.packedGroup 3 0x7b400a84f109ea0014012802711f5002601489010022142c11388f500120ee447d8c8d09ba009404286791055004e00f8227001e004401780210052142c3ec818100d600b417580cf002600ac3a7851b023a01640c7402b844e00a417580110a16007c2d188f5006232343ef84dd004a23fc47e802b11e500c6014890111f6002447e402d801e00440248339066e00b2007c01d0006008c00e800f044e00a40008901150604fc0a18807002e323400288fb015a089c03884710e223d5a016cde9048e3c9a011c01f004300a411385be801f002c07f80f5001e0cb401c400f81ea03fc0078021044e1b9a00fc0110046))) (q (ReplayFast.packedGroup 2 0x7441d9805111fd002e325858706e100260058039004600340778009044e2cfc01680e7005200bc00b8011001e01ac01181c7023a00aa006c023001200bc0078227005200446a8806b005a003427a802a8013007c01482270b7e007c2d1802f002623f4004864b1d760044113802f00520004480850b001e) (q (ReplayFast.packedGroup 1 0x1a000c019003a000c0088355000200140034001803a0024113800102fe079a002c001001200741138753005200440578901000a191c00588fd00e2) (ReplayFast.packedGroup 0 0x61b1400040038036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35585 : (runProg 6 (evenMask 217) (s35585,get4 s35585 0) p35585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [57] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h21 h28 h32 h36 h46 h54 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u85 := (R u21 Z1023 21)
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u5 := (R u21 (R u7 (R u1 Z206 1) 7) 21)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35585 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4128,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z902,(R Z5111 u117 117),Z902,Z902⟩,⟨(R u36 Z1839 36),Z5736,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6835,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R Z268 u5 5),(R (R Z4754 u12 12) u76 76),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u21 Z1078 21),(R (R Z5243 u32 32) u117 117),(R u21 Z1078 21),(R u21 Z1078 21)⟩,⟨(R u121 Z2112 121),Z5980,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7014,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4835 u12 12) u32 32) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1254 57),Z5373,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6244,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3570,Z7483,Z3570,Z3570⟩⟩,⟨⟨Z689,(R Z4948 u117 117),Z689,Z689⟩,⟨(R u62 Z1520 62),(R Z5497 u114 114),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u115 Z2646 115),(R Z6636 u104 104),(R u115 Z2646 115),(R u115 Z2646 115)⟩,⟨Z3829,(R (R Z7789 u95 95) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4377,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u115 Z950 115),(R Z5149 u109 109),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1924,(R Z5776 u114 114),Z1924,Z1924⟩,⟨(R u121 Z2957 121),Z6862,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4774 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5281 u117 117),Z1129,Z1129⟩,⟨Z2175,Z6036,Z2175,Z2175⟩,⟨Z3355,(R Z7153 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4866 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1302 28),(R Z5397 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2401,Z6324,Z2401,Z2401⟩,⟨Z3647,Z7554,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R Z4980 u32 32),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1692 65),Z5552,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u115 Z2665 115),Z6708,(R u115 Z2665 115),(R u115 Z2665 115)⟩,⟨Z3873,Z7830,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4548,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z984 28),Z5190,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R Z1976 u104 104),(R (R Z5819 u109 109) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3021 57),Z6883,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1195,Z5310,Z1195,Z1195⟩,⟨Z2217,Z6096,Z2217,Z2217⟩,⟨Z3425,Z7225,Z3425,Z3425⟩⟩,⟨⟨(R Z541 u76 76),(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1381,(R Z5432 u32 32),Z1381,Z1381⟩,⟨Z2454,Z6408,Z2454,Z2454⟩,⟨Z3715,Z7610,Z3715,Z3715⟩⟩,⟨⟨Z798,(R Z5034 u109 109),Z798,Z798⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5606 u32 32),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2731,Z6753,Z2731,Z2731⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4734 u12 12) u76 76),Z141,Z141⟩,⟨Z1015,Z5215,Z1015,Z1015⟩,⟨(R u71 Z2022 71),Z5874,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6909,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4815 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1225,(R Z5341 u32 32),Z1225,Z1225⟩,⟨(R u36 Z2247 36),Z6172,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3501,(R Z7283 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R Z649 u109 109),(R Z4924 u32 32),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u21 Z1449 21),(R Z5469 u117 117),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u57 Z2512 57),(R Z6572 u95 95),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3763,Z7714,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z840 65),Z5073,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1823 36),(R (R Z5632 u32 32) u114 114),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u115 Z2857 115),Z6803,(R u115 Z2857 115),(R u115 Z2857 115)⟩,(R (R Z4012 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4248,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z913 u114 114),(R (R Z5119 u32 32) u109 109),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1879,(R Z5748 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2945 57),(R Z6849 u95 95),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,(R (R Z4759 u12 12) u76 76),Z291,Z291⟩,⟨(R u21 Z1084 21),(R Z5260 u109 109),(R u21 Z1084 21),(R u21 Z1084 21)⟩,⟨(R u121 Z2125 121),Z6004,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3321,Z7050,Z3321,Z3321⟩⟩,⟨⟨Z450,(R (R (R Z4851 u12 12) u76 76) u109 109),Z450,Z450⟩,⟨(R u121 Z1271 121),(R Z5378 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6268,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3591,Z7495,Z3591,Z3591⟩⟩,⟨⟨(R Z701 u94 94),Z4956,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u63 Z1569 63),(R Z5511 u32 32),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u115 Z2651 115),Z6652,(R u115 Z2651 115),(R u115 Z2651 115)⟩,⟨Z3835,(R Z7793 u95 95),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z35,Z4393,Z35,Z35⟩,⟨Z971,(R Z5157 u109 109),Z971,Z971⟩,⟨Z1937,(R Z5789 u109 109),Z1937,Z1937⟩,⟨(R u121 Z2961 121),Z6867,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R (R Z5288 u109 109) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,Z6048,Z2185,Z2185⟩,⟨Z3375,(R Z7165 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z491,(R (R (R Z4872 u12 12) u76 76) u117 117),Z491,Z491⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5404 u114 114) u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u63 Z2413 63),Z6344,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3656,(R Z7583 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z736 71),(R Z4984 u32 32),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1700 65),(R Z5568 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2679,Z6718,Z2679,Z2679⟩,⟨Z3877,(R Z7844 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4624 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z988 28),Z5197,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1986 7),(R (R Z5832 u109 109) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6887,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4799 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u32 32),Z5318,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2223,Z6108,Z2223,Z2223⟩,⟨Z3443,(R Z7261 u95 95),Z3443,Z3443⟩⟩,⟨⟨Z605,(R (R (R Z4899 u12 12) u76 76) u117 117),Z605,Z605⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5437 u32 32) u114 114),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6428,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3735,(R Z7623 u104 104),Z3735,Z3735⟩⟩,⟨⟨(R Z806 u76 76),(R Z5044 u114 114),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R Z5613 u32 32) u117 117),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u126 Z2812 126),(R Z6759 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R Z4738 u12 12) u32 32) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1021 u92 92),(R Z5222 u32 32),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2038,Z5910,Z2038,Z2038⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6923 u95 95),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z387,(R (R Z4819 u12 12) u76 76),Z387,Z387⟩,⟨Z1229,(R Z5345 u32 32),Z1229,Z1229⟩,⟨Z2254,Z6192,Z2254,Z2254⟩,⟨Z3521,Z7288,Z3521,Z3521⟩⟩,⟨⟨Z653,(R Z4931 u114 114),Z653,Z653⟩,⟨Z1459,Z5474,Z1459,Z1459⟩,⟨Z2563,(R (R Z6584 u95 95) u104 104),Z2563,Z2563⟩,⟨Z3780,(R (R Z7771 u95 95) u104 104),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z853 65),Z5078,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1827 36),(R (R Z5640 u32 32) u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2888,(R Z6809 u95 95),Z2888,Z2888⟩,(R (R (R Z4020 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4292 u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R Z5124 u32 32),Z917,Z917⟩,⟨(R Z1894 u5 5),Z5759,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R u121 Z2949 121),(R Z6854 u95 95),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z295,(R (R (R Z4764 u12 12) u76 76) u117 117),Z295,Z295⟩,⟨Z1115,Z5268,Z1115,Z1115⟩,⟨Z2151,Z6016,Z2151,Z2151⟩,⟨Z3326,Z7088,Z3326,Z3326⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4856 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1279 121),Z5383,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2321 u61 61),Z6284,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3609,Z7514,Z3609,Z3609⟩⟩,⟨⟨Z705,(R Z4966 u32 32),Z705,Z705⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R Z5515 u32 32) u114 114),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2657 115),Z6668,(R u115 Z2657 115),(R u115 Z2657 115)⟩,⟨Z3858,Z7801,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4408 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z975 28),(R (R Z5168 u109 109) u117 117),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1959,(R Z5794 u109 109),Z1959,Z1959⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6874 u104 104),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4784 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5294 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,(R Z6068 u95 95),Z2189,Z2189⟩,⟨Z3385,Z7202,Z3385,Z3385⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1341,(R Z5413 u117 117),Z1341,Z1341⟩,⟨Z2432,(R Z6368 u95 95),Z2432,Z2432⟩,⟨Z3675,(R Z7601 u95 95),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z749 71),(R Z4989 u32 32),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1706,Z5584,Z1706,Z1706⟩,⟨(R u36 Z2683 36),(R Z6726 u104 104),(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4644 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z999,(R Z5202 u114 114),Z999,Z999⟩,⟨(R u7 Z1993 7),(R Z5841 u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 (R u115 Z3058 115) 121),Z6893,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4804 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1213,(R Z5323 u117 117),Z1213,Z1213⟩,⟨Z2236,Z6128,Z2236,Z2236⟩,⟨Z3456,Z7265,Z3456,Z3456⟩⟩,⟨⟨(R Z620 u5 5),Z4907,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u28 Z1396 28),Z5454,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2487,Z6448,Z2487,Z2487⟩,⟨Z3752,Z7628,Z3752,Z3752⟩⟩,⟨⟨Z811,(R Z5060 u32 32),Z811,Z811⟩,⟨(R u115 Z1803 115),(R Z5618 u32 32),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨Z2825,Z6765,Z2825,Z2825⟩,(R (R Z3992 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4744 u12 12) u76 76),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u21 Z1032 21),(R Z5231 u117 117),(R u21 Z1032 21),(R u21 Z1032 21)⟩,⟨(R u36 Z2047 36),Z5942,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z3198 126),Z6955,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4824 u12 12) u76 76),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1233,(R Z5350 u32 32),Z1233,Z1233⟩,⟨Z2271,Z6212,Z2271,Z2271⟩,⟨Z3545,(R Z7367 u95 95),Z3545,Z3545⟩⟩,⟨⟨Z658,Z4937,Z658,Z658⟩,⟨(R (R (R Z1495 u85 85) u94 94) u95 95),(R (R Z5484 u109 109) u117 117),(R (R (R Z1495 u85 85) u94 94) u95 95),(R (R (R Z1495 u85 85) u94 94) u95 95)⟩,⟨(R Z2582 u54 54),(R Z6600 u95 95),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3805,(R (R Z7777 u95 95) u104 104),Z3805,Z3805⟩⟩,⟨⟨Z877,(R Z5082 u114 114),Z877,Z877⟩,⟨(R u36 Z1831 36),(R Z5650 u32 32),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6813 u104 104),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R (R (R Z4025 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4316,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u51 51),(R Z5142 u114 114),(R Z940 u51 51),(R Z940 u51 51)⟩,⟨(R Z1919 u109 109),(R Z5766 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2953 121),(R Z6858 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4769 u12 12) u76 76),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R Z1124 u85 85) u94 94),Z5274,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R Z2162 u46 46),Z6028,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3341,Z7146,Z3341,Z3341⟩⟩,⟨⟨Z483,(R (R Z4861 u12 12) u76 76),Z483,Z483⟩,⟨(R u28 Z1291 28),(R (R Z5391 u109 109) u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 Z2391 126),Z6300,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3620,Z7520,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),Z4972,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5534 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u115 Z2661 115),(R Z6684 u104 104),(R u115 Z2661 115),(R u115 Z2661 115)⟩,⟨Z3862,(R Z7823 u104 104),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4514,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z979 28),Z5175,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z1972 u104 104),(R (R Z5803 u114 114) u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6878,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4789 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R Z5300 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2206,(R Z6084 u104 104),Z2206,Z2206⟩,⟨Z3413,Z7216,Z3413,Z3413⟩⟩,⟨⟨Z531,(R (R (R Z4883 u12 12) u76 76) u114 114),Z531,Z531⟩,⟨(R u28 Z1349 28),Z5422,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6384 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3708,Z7605,Z3708,Z3708⟩⟩,⟨⟨(R Z780 u12 12),Z5009,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1726 36),(R Z5601 u32 32),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u115 Z2699 115),Z6741,(R u115 Z2699 115),(R u115 Z2699 115)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4688 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1006,(R Z5209 u32 32),Z1006,Z1006⟩,⟨(R u71 Z2016 71),(R (R Z5857 u114 114) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u28 Z3081 28),Z6897,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4809 u12 12) u76 76) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1221,Z5333,Z1221,Z1221⟩,⟨Z2242,Z6148,Z2242,Z2242⟩,⟨Z3471,Z7270,Z3471,Z3471⟩⟩,⟨⟨Z628,Z4919,Z628,Z628⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z5464,(R (R u28 (R Z1415 u12 12) 28) u32 32),(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6516 u104 104),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3759,(R Z7701 u95 95),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z825 1),Z5066,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1819 36),(R (R Z5625 u32 32) u109 109),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2833 63),Z6798,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R (R (R Z4000 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4749 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u21 (R Z1047 u5 5) 21),(R Z5238 u32 32),(R u21 (R Z1047 u5 5) 21),(R u21 (R Z1047 u5 5) 21)⟩,⟨(R u57 Z2086 57),Z5968,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 Z3229 63),(R Z6987 u104 104),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z4830 u12 12) u32 32) u76 76) u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5367 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6228,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3550,(R Z7388 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R Z678 u46 46),Z4942,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u62 Z1509 62),(R Z5490 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u115 Z2642 115),Z6616,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3823,(R Z7783 u95 95),Z3823,Z3823⟩⟩,⟨⟨Z891,(R Z5102 u32 32),Z891,Z891⟩,⟨(R u36 Z1835 36),Z5718,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2917,Z6817,Z2917,Z2917⟩,(R (R Z4038 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4168 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z904,Z5112,Z904,Z904⟩,⟨(R u36 Z1844 36),(R (R Z5739 u114 114) u117 117),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6836,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R Z269 u5 5),(R (R (R Z4755 u12 12) u32 32) u76 76),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u21 Z1079 21),(R Z5244 u32 32),(R u21 Z1079 21),(R u21 Z1079 21)⟩,⟨(R u121 Z2117 121),Z5988,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7017 u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4836 u12 12) u32 32) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1265 121),(R Z5374 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2306,Z6252,Z2306,Z2306⟩,⟨Z3574,Z7490,Z3574,Z3574⟩⟩,⟨⟨Z691,Z4949,Z691,Z691⟩,⟨(R Z1521 u32 32),(R Z5503 u117 117),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u115 Z2647 115),Z6640,(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3830,(R (R Z7790 u95 95) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4380,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u115 Z952 115),(R Z5151 u114 114),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1925,(R Z5777 u114 114),Z1925,Z1925⟩,⟨(R u121 Z2958 121),(R Z6864 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4775 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u21 (R u7 Z1132 7) 21),Z5283,(R u21 (R u7 Z1132 7) 21),(R u21 (R u7 Z1132 7) 21)⟩,⟨Z2177,Z6040,Z2177,Z2177⟩,⟨Z3357,Z7155,Z3357,Z3357⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4868 u12 12) u76 76) u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1305,(R Z5399 u117 117),Z1305,Z1305⟩,⟨Z2402,Z6328,Z2402,Z2402⟩,⟨Z3651,(R Z7558 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z723 7),(R Z4981 u32 32),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1694 65),(R Z5559 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z6712,Z2666,Z2666⟩,⟨Z3874,(R Z7833 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4566 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z985 28),Z5193,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1977,(R Z5821 u109 109),Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6884,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u32 32),Z5313,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2219,Z6100,Z2219,Z2219⟩,⟨Z3427,Z7226,Z3427,Z3427⟩⟩,⟨⟨(R Z543 u76 76),(R (R (R Z4891 u12 12) u76 76) u114 114),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1387,(R Z5433 u32 32),Z1387,Z1387⟩,⟨Z2459,(R Z6416 u95 95),Z2459,Z2459⟩,⟨Z3719,(R Z7613 u104 104),Z3719,Z3719⟩⟩,⟨⟨Z800,(R Z5036 u114 114),Z800,Z800⟩,⟨(R Z1760 u100 100),(R Z5608 u32 32),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u21 Z2735 21),(R Z6755 u95 95),(R u21 Z2735 21),(R u21 Z2735 21)⟩,(R (R Z3978 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4735 u12 12) u76 76),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R Z1017 u92 92),(R Z5218 u117 117),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2023 71),Z5878,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6911,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4816 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1226,(R Z5342 u32 32),Z1226,Z1226⟩,⟨Z2248,Z6176,Z2248,Z2248⟩,⟨Z3503,(R Z7284 u104 104),Z3503,Z3503⟩⟩,⟨⟨(R Z650 u109 109),Z4927,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1450,Z5470,Z1450,Z1450⟩,⟨(R u57 Z2525 57),(R Z6576 u95 95),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3775,(R Z7723 u104 104),Z3775,Z3775⟩⟩,⟨⟨(R u65 Z845 65),Z5074,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1824 36),(R (R Z5634 u32 32) u117 117),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2875 u117 117) u127 127),Z6804,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z4014 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4261 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z914 u114 114),(R Z5120 u32 32),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1885,Z5750,Z1885,Z1885⟩,⟨(R u57 Z2946 57),(R (R Z6851 u95 95) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,(R (R (R Z4760 u12 12) u76 76) u109 109),Z292,Z292⟩,⟨Z1093,Z5261,Z1093,Z1093⟩,⟨(R Z2131 u109 109),Z6008,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3322,(R Z7059 u95 95),Z3322,Z3322⟩⟩,⟨⟨Z459,(R (R Z4852 u12 12) u76 76),Z459,Z459⟩,⟨(R u121 Z1274 121),Z5379,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6272,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3596,(R Z7496 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R Z702 u94 94),Z4959,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1574 u32 32),(R Z5512 u32 32),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u115 Z2652 115),(R Z6656 u104 104),(R u115 Z2652 115),(R u115 Z2652 115)⟩,⟨Z3837,(R Z7796 u95 95),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4396,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z972 28),Z5162,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5790 u109 109) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z6869 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u21 (R u7 Z1141 7) 21),(R Z5289 u109 109),(R u21 (R u7 Z1141 7) 21),(R u21 (R u7 Z1141 7) 21)⟩,⟨Z2186,Z6052,Z2186,Z2186⟩,⟨Z3378,Z7167,Z3378,Z3378⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4873 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5405 u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u63 Z2415 63),Z6348,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3658,Z7586,Z3658,Z3658⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4985 u32 32) u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z5569,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u36 Z2680 36),(R Z6722 u95 95),(R u36 Z2680 36),(R u36 Z2680 36)⟩,⟨Z3878,(R Z7845 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4633 u109 109) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,Z5198,Z989,Z989⟩,⟨(R u7 Z1987 7),(R (R Z5833 u109 109) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 (R u115 Z3046 115) 121),Z6888,(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4800 u12 12) u32 32) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1207 u32 32),(R Z5319 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2224,Z6112,Z2224,Z2224⟩,⟨Z3445,(R Z7262 u95 95),Z3445,Z3445⟩⟩,⟨⟨Z606,(R (R Z4901 u12 12) u76 76),Z606,Z606⟩,⟨(R Z1391 u92 92),(R (R Z5439 u32 32) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6432 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3737,(R Z7624 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R Z807 u76 76),(R Z5045 u114 114),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1765,(R Z5614 u32 32),Z1765,Z1765⟩,⟨(R u126 Z2813 126),Z6760,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4741 u12 12) u76 76),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1022 u92 92),Z5224,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u36 Z2041 36),(R Z5918 u95 95),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u62 Z3190 62),(R Z6937 u95 95),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4820 u12 12) u76 76) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1230,(R (R Z5346 u32 32) u114 114),Z1230,Z1230⟩,⟨(R u36 Z2256 36),(R Z6200 u95 95),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3522,(R Z7298 u95 95),Z3522,Z3522⟩⟩,⟨⟨Z654,(R Z4933 u117 117),Z654,Z654⟩,⟨(R u21 Z1461 21),(R Z5475 u114 114),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2570,(R Z6588 u95 95),Z2570,Z2570⟩,⟨Z3782,(R Z7772 u95 95),Z3782,Z3782⟩⟩,⟨⟨Z864,Z5079,Z864,Z864⟩,⟨(R u36 Z1828 36),(R (R Z5641 u32 32) u114 114),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2897,Z6810,Z2897,Z2897⟩,(R (R Z4021 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4304,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z919,(R Z5125 u32 32),Z919,Z919⟩,⟨(R Z1895 u5 5),(R Z5761 u109 109),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R u121 Z2950 121),(R Z6855 u95 95),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z296,(R (R Z4765 u12 12) u76 76),Z296,Z296⟩,⟨Z1118,(R Z5269 u109 109),Z1118,Z1118⟩,⟨(R Z2157 u46 46),Z6020,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3331,Z7105,Z3331,Z3331⟩⟩,⟨⟨Z472,(R (R Z4857 u12 12) u76 76),Z472,Z472⟩,⟨(R u121 Z1280 121),Z5387,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),Z6288,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3610,Z7516,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z707 7),Z4968,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z5517 u32 32) u117 117),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2658 115),Z6672,(R u115 Z2658 115),(R u115 Z2658 115)⟩,⟨Z3859,(R Z7808 u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4416,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5170 u109 109),Z976,Z976⟩,⟨Z1960,(R Z5798 u117 117),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6875 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4785 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5295,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2198,Z6072,Z2198,Z2198⟩,⟨Z3386,(R Z7206 u95 95),Z3386,Z3386⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1344 28),Z5415,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2434,Z6372,Z2434,Z2434⟩,⟨Z3677,(R Z7602 u95 95),Z3677,Z3677⟩⟩,⟨⟨(R Z754 u95 95),(R Z5004 u109 109),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1712,(R Z5598 u32 32),Z1712,Z1712⟩,⟨(R u36 Z2685 36),Z6727,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4652 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1000,(R Z5204 u117 117),Z1000,Z1000⟩,⟨(R u7 Z1995 7),(R Z5847 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 (R u115 Z3059 115) 121),Z6894,(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4805 u12 12) u76 76) u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1217,Z5324,Z1217,Z1217⟩,⟨Z2238,(R Z6136 u95 95),Z2238,Z2238⟩,⟨Z3458,Z7266,Z3458,Z3458⟩⟩,⟨⟨(R Z621 u5 5),Z4910,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u28 Z1398 28),(R Z5456 u109 109),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2493,(R Z6500 u95 95),Z2493,Z2493⟩,⟨Z3754,Z7630,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z814 1),Z5063,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u115 Z1805 115),(R (R Z5619 u32 32) u114 114),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u63 Z2827 63),(R Z6774 u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R (R Z4745 u12 12) u76 76) u114 114),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u21 Z1038 21),Z5232,(R u21 Z1038 21),(R u21 Z1038 21)⟩,⟨(R u36 Z2048 36),Z5956,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 Z3207 126),Z6956,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4827 u12 12) u32 32) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1234,Z5363,Z1234,Z1234⟩,⟨Z2274,(R Z6216 u104 104),Z2274,Z2274⟩,⟨Z3546,(R Z7368 u95 95),Z3546,Z3546⟩⟩,⟨⟨Z663,Z4938,Z663,Z663⟩,⟨(R (R (R Z1497 u85 85) u94 94) u95 95),(R Z5485 u109 109),(R (R (R Z1497 u85 85) u94 94) u95 95),(R (R (R Z1497 u85 85) u94 94) u95 95)⟩,⟨(R Z2585 u54 54),Z6604,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3806,(R Z7778 u95 95),Z3806,Z3806⟩⟩,⟨⟨Z879,Z5085,Z879,Z879⟩,⟨(R u36 Z1832 36),(R Z5711 u114 114),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2905,Z6814,Z2905,Z2905⟩,(R (R (R Z4026 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u51 51),Z5145,(R Z942 u51 51),(R Z942 u51 51)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5768 u114 114),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2954 121),Z6859,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4770 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1126 u85 85) u94 94),Z5275,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z2166,Z6029,Z2166,Z2166⟩,⟨Z3351,(R Z7147 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z484,(R (R (R Z4862 u12 12) u76 76) u114 114),Z484,Z484⟩,⟨Z1294,(R (R Z5393 u109 109) u117 117),Z1294,Z1294⟩,⟨(R u126 Z2393 126),Z6308,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3642,(R Z7541 u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z4973 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1677 1),(R Z5545 u114 114),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u115 Z2662 115),(R Z6688 u104 104),(R u115 Z2662 115),(R u115 Z2662 115)⟩,⟨Z3863,(R Z7825 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4524 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R Z5180 u114 114),Z980,Z980⟩,⟨(R Z1973 u104 104),(R Z5804 u114 114),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6879,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4790 u12 12) u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),(R Z5301 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,Z6088,Z2207,Z2207⟩,⟨Z3415,Z7221,Z3415,Z3415⟩⟩,⟨⟨Z535,(R (R (R Z4885 u12 12) u76 76) u117 117),Z535,Z535⟩,⟨(R u28 Z1350 28),(R Z5423 u109 109),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6392,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3710,(R Z7607 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R (R Z783 u12 12) u32 32),Z5010,(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1729,(R (R Z5602 u32 32) u114 114),Z1729,Z1729⟩,⟨(R u115 Z2701 115),(R Z6743 u104 104),(R u115 Z2701 115),(R u115 Z2701 115)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4716 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1008,Z5212,Z1008,Z1008⟩,⟨(R u71 Z2018 71),(R (R Z5858 u114 114) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u28 Z3091 28),Z6898,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4810 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,(R Z5334 u114 114),Z1222,Z1222⟩,⟨Z2243,(R Z6152 u104 104),Z2243,Z2243⟩,⟨Z3472,(R Z7273 u104 104),Z3472,Z3472⟩⟩,⟨⟨Z631,Z4921,Z631,Z631⟩,⟨(R (R u28 Z1416 28) u32 32),(R Z5465 u109 109),(R (R u28 Z1416 28) u32 32),(R (R u28 Z1416 28) u32 32)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6524,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3760,(R Z7703 u95 95),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z827 1),(R Z5067 u114 114),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1820 36),(R (R (R Z5626 u32 32) u109 109) u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2839 63),Z6799,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z4751 u12 12) u76 76),Z247,Z247⟩,⟨(R u21 (R Z1049 u5 5) 21),(R (R Z5239 u32 32) u109 109),(R u21 (R Z1049 u5 5) 21),(R u21 (R Z1049 u5 5) 21)⟩,⟨(R u57 Z2089 57),Z5972,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3230 63),Z6988,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4831 u12 12) u32 32) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1245 57),(R Z5369 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2291 u76 76),Z6232,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3564,Z7392,Z3564,Z3564⟩⟩,⟨⟨Z679,(R Z4944 u109 109),Z679,Z679⟩,⟨(R u62 Z1510 62),Z5491,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u115 Z2643 115),Z6620,(R u115 Z2643 115),(R u115 Z2643 115)⟩,⟨Z3826,(R Z7785 u95 95),Z3826,Z3826⟩⟩,⟨⟨Z892,Z5105,Z892,Z892⟩,⟨(R u36 Z1836 36),(R Z5719 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2925 u104 104) u128 128),Z6831,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4189,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z907,Z5113,Z907,Z907⟩,⟨Z1871,(R Z5740 u114 114),Z1871,Z1871⟩,⟨(R u57 Z2939 57),Z6837,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z270 u5 5),(R (R Z4757 u12 12) u76 76),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u21 Z1081 21),(R Z5245 u32 32),(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u121 Z2119 121),(R Z5996 u95 95),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7029 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4849 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1268 121),Z5375,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2310,(R Z6260 u95 95),Z2310,Z2310⟩,⟨Z3585,(R Z7492 u95 95),Z3585,Z3585⟩⟩,⟨⟨Z696,Z4950,Z696,Z696⟩,⟨(R u63 Z1566 63),(R Z5504 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u115 Z2648 115),Z6644,(R u115 Z2648 115),(R u115 Z2648 115)⟩,⟨Z3831,(R Z7791 u95 95),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4389 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z964,(R Z5153 u117 117),Z964,Z964⟩,⟨Z1928,(R Z5784 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2959 121),Z6865,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4776 u12 12) u76 76) u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R Z5285 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z6044,Z2180,Z2180⟩,⟨Z3372,(R Z7158 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4869 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1313,Z5400,Z1313,Z1313⟩,⟨(R u63 Z2404 63),(R Z6332 u104 104),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3653,Z7562,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z725 7),(R Z4982 u32 32),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1695 65),(R (R Z5562 u109 109) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2677,Z6713,Z2677,Z2677⟩,⟨Z3875,Z7840,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4582,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z986,Z5194,Z986,Z986⟩,⟨(R u7 Z1981 7),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6885,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4796 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1204 u32 32),Z5316,(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2220,Z6104,Z2220,Z2220⟩,⟨Z3428,(R Z7257 u95 95),Z3428,Z3428⟩⟩,⟨⟨(R Z544 u76 76),(R (R (R Z4892 u12 12) u76 76) u114 114),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5434 u32 32),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨Z2463,Z6420,Z2463,Z2463⟩,⟨Z3722,Z7614,Z3722,Z3722⟩⟩,⟨⟨Z804,(R Z5038 u117 117),Z804,Z804⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5609 u32 32) u109 109),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u21 Z2738 21),Z6756,(R u21 Z2738 21),(R u21 Z2738 21)⟩,(R (R Z3980 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4736 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1018 u92 92),Z5219,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R Z2024 u104 104),Z5890,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z3121 u92 92),(R Z6912 u104 104),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4817 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1227,(R Z5343 u32 32),Z1227,Z1227⟩,⟨(R u36 Z2250 36),Z6180,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3505,(R Z7285 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u109 109),(R Z4929 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u21 Z1455 21),Z5471,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u121 (R u115 Z2547 115) 121),(R Z6580 u95 95),(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3776,Z7728,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z847 65),(R Z5075 u32 32),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1825 36),(R Z5636 u32 32),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨Z2878,Z6805,Z2878,Z2878⟩,(R (R Z4016 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4269,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R (R Z5121 u32 32) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1888,(R Z5753 u109 109),Z1888,Z1888⟩,⟨(R u57 Z2947 57),(R Z6852 u95 95),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,(R (R Z4761 u12 12) u76 76),Z293,Z293⟩,⟨(R Z1102 u54 54),(R Z5264 u117 117),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2136,(R Z6012 u104 104),Z2136,Z2136⟩,⟨Z3323,(R Z7073 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z460,(R (R (R Z4853 u12 12) u76 76) u114 114),Z460,Z460⟩,⟨(R u121 Z1276 121),Z5380,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6276 u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3603,Z7499,Z3603,Z3603⟩⟩,⟨⟨(R Z703 u94 94),(R Z4962 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R Z5513 u32 32) u109 109),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u115 Z2655 115),Z6660,(R u115 Z2655 115),(R u115 Z2655 115)⟩,⟨Z3840,(R Z7798 u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4405 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z973,Z5163,Z973,Z973⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5792 u109 109) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6870,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4781 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u21 (R u7 Z1143 7) 21),(R Z5290 u109 109),(R u21 (R u7 Z1143 7) 21),(R u21 (R u7 Z1143 7) 21)⟩,⟨Z2187,Z6057,Z2187,Z2187⟩,⟨Z3382,(R Z7179 u95 95),Z3382,Z3382⟩⟩,⟨⟨Z493,(R (R Z4874 u12 12) u76 76),Z493,Z493⟩,⟨(R Z1339 u94 94),(R Z5406 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2417 63),Z6357,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3663,(R Z7598 u95 95),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4987 u32 32) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5574 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,Z6723,Z2681,Z2681⟩,⟨Z3879,Z7852,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4636 u109 109) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z990 28),(R Z5200 u109 109),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1990 7),(R Z5835 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3047 121),Z6890,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4802 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1209,Z5320,Z1209,Z1209⟩,⟨Z2225,Z6114,Z2225,Z2225⟩,⟨Z3446,(R Z7263 u95 95),Z3446,Z3446⟩⟩,⟨⟨Z609,Z4904,Z609,Z609⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5440 u32 32),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R Z2479 u64 64),Z6440,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3738,(R Z7625 u104 104),Z3738,Z3738⟩⟩,⟨⟨(R Z809 u76 76),Z5057,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1791 u51 51),(R Z5615 u32 32),(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u126 Z2818 126),Z6761,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4742 u12 12) u76 76),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u21 Z1025 21),(R Z5227 u109 109),(R u21 Z1025 21),(R u21 Z1025 21)⟩,⟨(R u36 Z2042 36),Z5926,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6951,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1231,(R (R Z5348 u32 32) u117 117),Z1231,Z1231⟩,⟨(R u36 Z2259 36),Z6204,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3527,Z7309,Z3527,Z3527⟩⟩,⟨⟨Z655,Z4934,Z655,Z655⟩,⟨(R u21 Z1464 21),(R Z5481 u109 109),(R u21 Z1464 21),(R u21 Z1464 21)⟩,⟨Z2576,(R Z6592 u95 95),Z2576,Z2576⟩,⟨Z3801,(R Z7773 u95 95),Z3801,Z3801⟩⟩,⟨⟨Z868,(R Z5080 u109 109),Z868,Z868⟩,⟨(R u36 Z1829 36),(R (R Z5647 u32 32) u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6811,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4306,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z922,Z5138,Z922,Z922⟩,⟨(R Z1897 u5 5),(R (R Z5764 u109 109) u117 117),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨(R u121 Z2951 121),Z6856,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z297,(R (R Z4766 u12 12) u76 76),Z297,Z297⟩,⟨Z1121,(R Z5271 u114 114),Z1121,Z1121⟩,⟨(R Z2159 u46 46),Z6021,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3335,(R Z7137 u95 95),Z3335,Z3335⟩⟩,⟨⟨Z473,(R (R Z4859 u12 12) u76 76),Z473,Z473⟩,⟨Z1288,Z5388,Z1288,Z1288⟩,⟨(R u126 Z2388 126),Z6292,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3611,Z7518,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z710 7),Z4969,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5518 u32 32),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u115 Z2659 115),(R Z6676 u104 104),(R u115 Z2659 115),(R u115 Z2659 115)⟩,⟨Z3860,(R Z7810 u104 104),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4445 u32 32) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z977,(R Z5172 u114 114),Z977,Z977⟩,⟨Z1969,Z5799,Z1969,Z1969⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6876 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4786 u12 12) u32 32) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),Z5296,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2200,Z6076,Z2200,Z2200⟩,⟨Z3388,Z7207,Z3388,Z3388⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z4880 u12 12) u76 76) u109 109),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u28 Z1346 28),(R Z5418 u32 32),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6376,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3689,(R Z7603 u95 95),Z3689,Z3689⟩⟩,⟨⟨Z758,(R Z5006 u114 114),Z758,Z758⟩,⟨(R u36 Z1723 36),(R Z5599 u32 32),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u36 Z2686 36),Z6729,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4668,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1002,Z5205,Z1002,Z1002⟩,⟨(R u7 Z1996 7),(R Z5848 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),Z6895,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4806 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1219,Z5325,Z1219,Z1219⟩,⟨Z2239,Z6140,Z2239,Z2239⟩,⟨Z3469,(R Z7267 u104 104),Z3469,Z3469⟩⟩,⟨⟨(R Z623 u5 5),Z4911,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u28 Z1403 28),Z5457,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6508,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3756,Z7632,Z3756,Z3756⟩⟩,⟨⟨(R u21 (R u1 Z817 1) 21),Z5064,(R u21 (R u1 Z817 1) 21),(R u21 (R u1 Z817 1) 21)⟩,⟨(R u115 Z1808 115),(R (R Z5621 u32 32) u117 117),(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2828,Z6775,Z2828,Z2828⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u21 (R Z1044 u5 5) 21),(R Z5236 u32 32),(R u21 (R Z1044 u5 5) 21),(R u21 (R Z1044 u5 5) 21)⟩,⟨Z2054,Z5960,Z2054,Z2054⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6957,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4828 u12 12) u32 32) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1235,(R Z5365 u109 109),Z1235,Z1235⟩,⟨Z2280,Z6220,Z2280,Z2280⟩,⟨Z3547,Z7375,Z3547,Z3547⟩⟩,⟨⟨(R Z675 u46 46),(R Z4939 u32 32),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1498 u85 85) u94 94),(R Z5486 u109 109),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R Z2586 u54 54),Z6608,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3808,(R Z7779 u95 95),Z3808,Z3808⟩⟩,⟨⟨Z880,Z5091,Z880,Z880⟩,⟨(R u36 Z1833 36),Z5715,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2908,Z6815,Z2908,Z2908⟩,(R (R (R Z4028 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4334,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z943 u51 51),Z5146,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5770 u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2955 121),Z6860,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4771 u12 12) u32 32) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5277 u109 109),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z2169,Z6030,Z2169,Z2169⟩,⟨Z3352,Z7149,Z3352,Z3352⟩⟩,⟨⟨Z485,(R (R (R Z4864 u12 12) u76 76) u117 117),Z485,Z485⟩,⟨(R u28 Z1299 28),(R Z5394 u109 109),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u126 Z2394 126),(R Z6316 u95 95),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3644,Z7543,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z4975 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1678 1),Z5549,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u115 Z2663 115),Z6700,(R u115 Z2663 115),(R u115 Z2663 115)⟩,⟨Z3866,Z7827,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4528,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z981 28),(R Z5181 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1974 u104 104),(R Z5812 u117 117),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6880,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4791 u12 12) u76 76) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1177 u85 85) u95 95),(R Z5307 u117 117),(R (R Z1177 u85 85) u95 95),(R (R Z1177 u85 85) u95 95)⟩,⟨Z2209,Z6092,Z2209,Z2209⟩,⟨Z3422,Z7223,Z3422,Z3422⟩⟩,⟨⟨Z538,(R (R Z4886 u12 12) u76 76),Z538,Z538⟩,⟨Z1358,(R Z5427 u117 117),Z1358,Z1358⟩,⟨(R Z2452 u127 127),Z6396,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3712,Z7608,Z3712,Z3712⟩⟩,⟨⟨Z787,(R (R Z5030 u109 109) u114 114),Z787,Z787⟩,⟨Z1743,(R (R Z5604 u32 32) u117 117),Z1743,Z1743⟩,⟨Z2710,Z6750,Z2710,Z2710⟩,Z3918⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4724,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1009,Z5213,Z1009,Z1009⟩,⟨(R u71 Z2019 71),(R Z5860 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3092 u64 64),Z6899,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4811 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1223,(R Z5336 u117 117),Z1223,Z1223⟩,⟨(R u36 Z2244 36),Z6160,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3498,Z7274,Z3498,Z3498⟩⟩,⟨⟨Z646,Z4922,Z646,Z646⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),Z5466,(R (R u28 (R Z1420 u12 12) 28) u32 32),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6528,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3761,(R Z7707 u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u21 (R u1 Z828 1) 21),(R Z5069 u117 117),(R u21 (R u1 Z828 1) 21),(R u21 (R u1 Z828 1) 21)⟩,⟨(R u36 Z1821 36),(R (R (R Z5628 u32 32) u109 109) u117 117),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2840 63),Z6800,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨⟨Z259,(R (R Z4752 u12 12) u76 76),Z259,Z259⟩,⟨Z1076,(R Z5240 u32 32),Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 Z3231 63),(R Z7007 u95 95),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R Z4832 u12 12) u32 32) u76 76) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1248 57),Z5370,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2292 u76 76) u100 100),Z6236,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3566,Z7421,Z3566,Z3566⟩⟩,⟨⟨Z680,Z4945,Z680,Z680⟩,⟨(R u62 Z1518 62),Z5492,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u115 Z2644 115),Z6628,(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3827,(R (R Z7787 u95 95) u104 104),Z3827,Z3827⟩⟩,⟨⟨Z895,(R Z5107 u109 109),Z895,Z895⟩,⟨(R u36 Z1837 36),(R Z5730 u109 109),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R Z2926 u128 128),Z6832,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4240 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z912 u114 114),(R Z5117 u32 32),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1877,(R Z5741 u114 114),Z1877,Z1877⟩,⟨(R u57 Z2940 57),(R Z6848 u95 95),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z289,(R (R Z4758 u12 12) u76 76),Z289,Z289⟩,⟨(R u21 Z1082 21),Z5258,(R u21 Z1082 21),(R u21 Z1082 21)⟩,⟨(R u121 Z2123 121),Z6000,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3319,Z7031,Z3319,Z3319⟩⟩,⟨⟨Z440,(R (R Z4850 u12 12) u76 76),Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z5376 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2313,Z6264,Z2313,Z2313⟩,⟨Z3589,Z7493,Z3589,Z3589⟩⟩,⟨⟨(R Z699 u94 94),Z4952,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 Z1568 63),Z5506,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u115 Z2649 115),Z6648,(R u115 Z2649 115),(R u115 Z2649 115)⟩,⟨Z3833,(R Z7792 u95 95),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4392 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,Z5154,Z970,Z970⟩,⟨Z1931,Z5786,Z1931,Z1931⟩,⟨(R u121 Z2960 121),Z6866,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4777 u12 12) u76 76),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5286 u109 109) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z6045,Z2183,Z2183⟩,⟨Z3373,(R Z7164 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4870 u12 12) u76 76) u114 114),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1322,Z5401,Z1322,Z1322⟩,⟨(R u63 Z2407 63),Z6340,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3654,(R Z7579 u95 95),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4983 u32 32) u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1698 65),(R Z5563 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u36 Z2678 36),Z6717,(R u36 Z2678 36),(R u36 Z2678 36)⟩,⟨Z3876,(R Z7843 u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4584,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z987 28),(R Z5195 u32 32),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1984 7),(R (R Z5826 u109 109) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6886,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z334,(R (R Z4797 u12 12) u76 76),Z334,Z334⟩,⟨Z1205,Z5317,Z1205,Z1205⟩,⟨Z2222,Z6106,Z2222,Z2222⟩,⟨Z3430,(R Z7259 u95 95),Z3430,Z3430⟩⟩,⟨⟨Z599,(R (R (R Z4898 u12 12) u76 76) u117 117),Z599,Z599⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5435 u32 32) u109 109),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2472,Z6424,Z2472,Z2472⟩,⟨Z3733,Z7621,Z3733,Z3733⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z5043 u114 114) u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5611 u32 32) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6757,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z4737 u12 12) u76 76),Z179,Z179⟩,⟨(R Z1020 u92 92),Z5220,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2035 36),Z5898,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6918,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4818 u12 12) u76 76) u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1228,(R (R Z5344 u32 32) u109 109),Z1228,Z1228⟩,⟨(R u36 Z2253 36),Z6184,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3519,Z7287,Z3519,Z3519⟩⟩,⟨⟨Z652,Z4930,Z652,Z652⟩,⟨(R u21 Z1458 21),(R Z5473 u109 109),(R u21 Z1458 21),(R u21 Z1458 21)⟩,⟨(R u121 (R u115 Z2548 115) 121),(R (R Z6581 u95 95) u104 104),(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3778,(R Z7769 u95 95),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z851 65),Z5077,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1826 36),(R (R (R Z5639 u32 32) u114 114) u117 117),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2885,Z6807,Z2885,Z2885⟩,(R (R (R Z4018 u12 12) u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4289 u114 114),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u114 114),(R (R Z5123 u32 32) u117 117),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R Z1893 u5 5),Z5754,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6853 u95 95),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z294,(R (R (R Z4762 u12 12) u76 76) u114 114),Z294,Z294⟩,⟨Z1114,Z5266,Z1114,Z1114⟩,⟨Z2145,Z6013,Z2145,Z2145⟩,⟨Z3325,Z7087,Z3325,Z3325⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4855 u12 12) u76 76) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),(R Z5382 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6280,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3608,Z7500,Z3608,Z3608⟩⟩,⟨⟨(R Z704 u94 94),Z4963,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R Z5514 u32 32),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u115 Z2656 115),Z6664,(R u115 Z2656 115),(R u115 Z2656 115)⟩,⟨Z3854,Z7799,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4406 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z974,(R (R Z5166 u109 109) u114 114),Z974,Z974⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5793 u109 109),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2964 121),Z6872,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4782 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u21 (R u7 Z1145 7) 21),(R Z5292 u114 114),(R u21 (R u7 Z1145 7) 21),(R u21 (R u7 Z1145 7) 21)⟩,⟨Z2188,Z6060,Z2188,Z2188⟩,⟨Z3384,Z7185,Z3384,Z3384⟩⟩,⟨⟨(R Z514 u12 12),(R (R (R Z4876 u12 12) u76 76) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5412 u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2423,Z6360,Z2423,Z2423⟩,⟨Z3672,(R Z7599 u95 95),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z746 71),(R Z4988 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5575 u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u36 Z2682 36),Z6725,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4642 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z997,Z5201,Z997,Z997⟩,⟨(R u7 Z1992 7),(R (R Z5839 u114 114) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z6892 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4803 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R Z5321 u114 114),Z1210,Z1210⟩,⟨Z2233,Z6120,Z2233,Z2233⟩,⟨Z3447,(R Z7264 u95 95),Z3447,Z3447⟩⟩,⟨⟨Z618,Z4905,Z618,Z618⟩,⟨(R Z1393 u95 95),(R Z5441 u32 32),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6444,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3739,Z7627,Z3739,Z3739⟩⟩,⟨⟨(R Z810 u76 76),Z5059,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1802,(R (R Z5617 u32 32) u109 109),Z1802,Z1802⟩,⟨(R (R Z2821 u114 114) u117 117),Z6762,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4743 u12 12) u76 76) u109 109),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u21 Z1027 21),(R Z5229 u114 114),(R u21 Z1027 21),(R u21 Z1027 21)⟩,⟨Z2044,(R Z5934 u104 104),Z2044,Z2044⟩,⟨(R u126 Z3197 126),Z6953,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4823 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1232,(R Z5349 u32 32),Z1232,Z1232⟩,⟨Z2269,Z6208,Z2269,Z2269⟩,⟨Z3531,Z7330,Z3531,Z3531⟩⟩,⟨⟨Z657,Z4935,Z657,Z657⟩,⟨(R Z1470 u61 61),(R (R Z5482 u109 109) u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2581 u54 54),(R Z6596 u95 95),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3803,(R Z7774 u95 95),Z3803,Z3803⟩⟩,⟨⟨Z875,Z5081,Z875,Z875⟩,⟨(R u36 Z1830 36),(R (R Z5648 u32 32) u117 117),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6812,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4313,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,Z5141,Z938,Z938⟩,⟨Z1898,(R Z5765 u109 109),Z1898,Z1898⟩,⟨(R u121 Z2952 121),Z6857,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z298,(R (R Z4768 u12 12) u76 76),Z298,Z298⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5273 u117 117),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R Z2161 u46 46),Z6024,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3337,Z7145,Z3337,Z3337⟩⟩,⟨⟨Z476,(R (R (R Z4860 u12 12) u76 76) u109 109),Z476,Z476⟩,⟨(R u28 Z1290 28),(R Z5390 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2390 126),Z6296,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3613,Z7519,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z713 7),(R Z4971 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,(R Z5519 u32 32),Z1659,Z1659⟩,⟨(R u115 Z2660 115),(R Z6680 u104 104),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3861,Z7813,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4453 u32 32) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u28 Z978 28),(R Z5174 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1971 u104 104),Z5800,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6877 u104 104),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4788 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),(R (R Z5299 u114 114) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2204,Z6080,Z2204,Z2204⟩,⟨Z3412,Z7213,Z3412,Z3412⟩⟩,⟨⟨Z519,(R (R (R Z4881 u12 12) u76 76) u109 109),Z519,Z519⟩,⟨(R u28 Z1347 28),Z5420,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2449 u109 109),Z6380,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3707,(R Z7604 u95 95),Z3707,Z3707⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5008 u117 117),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u36 Z1724 36),(R (R Z5600 u32 32) u109 109),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u115 Z2697 115),Z6740,(R u115 Z2697 115),(R u115 Z2697 115)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4684 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1003,Z5206,Z1003,Z1003⟩,⟨(R u7 Z1997 7),Z5850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R Z6896 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4807 u12 12) u76 76) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1220,(R Z5327 u32 32),Z1220,Z1220⟩,⟨Z2241,Z6144,Z2241,Z2241⟩,⟨Z3470,Z7268,Z3470,Z3470⟩⟩,⟨⟨(R Z625 u5 5),(R Z4913 u109 109),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u28 Z1409 28),(R Z5460 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2503 u128 128),Z6512,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3758,(R (R Z7700 u95 95) u104 104),Z3758,Z3758⟩⟩,⟨⟨(R u21 (R u1 Z823 1) 21),(R Z5065 u109 109),(R u21 (R u1 Z823 1) 21),(R u21 (R u1 Z823 1) 21)⟩,⟨(R Z1813 u100 100),(R Z5623 u32 32),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2829,Z6793,Z2829,Z2829⟩,(R (R (R Z3998 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4748 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u21 (R Z1046 u5 5) 21),(R Z5237 u32 32),(R u21 (R Z1046 u5 5) 21),(R u21 (R Z1046 u5 5) 21)⟩,⟨Z2083,Z5964,Z2083,Z2083⟩,⟨(R u63 Z3228 63),Z6969,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4829 u12 12) u32 32) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),Z5366,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2289 u100 100),Z6224,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3548,Z7379,Z3548,Z3548⟩⟩,⟨⟨(R Z677 u46 46),Z4941,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u62 Z1507 62),(R Z5488 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u115 Z2640 115),(R Z6612 u104 104),(R u115 Z2640 115),(R u115 Z2640 115)⟩,⟨Z3820,(R Z7781 u95 95),Z3820,Z3820⟩⟩,⟨⟨Z882,Z5095,Z882,Z882⟩,⟨(R u36 Z1834 36),(R Z5717 u109 109),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2911,Z6816,Z2911,Z2911⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4348 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u115 Z947 115),Z5148,(R u115 Z947 115),(R u115 Z947 115)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5772,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2956 121),Z6861,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4773 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1128 u94 94),Z5278,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2173,Z6032,Z2173,Z2173⟩,⟨Z3353,Z7151,Z3353,Z3353⟩⟩,⟨⟨Z486,(R (R Z4865 u12 12) u76 76),Z486,Z486⟩,⟨(R u28 Z1300 28),(R Z5395 u109 109),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2396 u109 109),Z6320,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3645,Z7544,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),Z4976,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1689 65),(R Z5551 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u115 Z2664 115),Z6704,(R u115 Z2664 115),(R u115 Z2664 115)⟩,⟨Z3868,Z7828,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4530 u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R Z5188 u117 117),Z982,Z982⟩,⟨Z1975,Z5814,Z1975,Z1975⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6881,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4792 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1182,(R Z5308 u117 117),Z1182,Z1182⟩,⟨Z2212,Z6093,Z2212,Z2212⟩,⟨Z3424,Z7224,Z3424,Z3424⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4887 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1367,Z5428,Z1367,Z1367⟩,⟨(R (R Z2453 u109 109) u127 127),Z6400,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3713,Z7609,Z3713,Z3713⟩⟩,⟨⟨Z794,(R (R Z5032 u109 109) u117 117),Z794,Z794⟩,⟨Z1756,(R Z5605 u32 32),Z1756,Z1756⟩,⟨(R (R Z2718 u100 100) u114 114),Z6751,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4733 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1012,(R Z5214 u109 109),Z1012,Z1012⟩,⟨(R u71 Z2021 71),(R Z5869 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3118 u128 128),Z6900,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4813 u12 12) u32 32) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1224,Z5337,Z1224,Z1224⟩,⟨Z2245,Z6168,Z2245,Z2245⟩,⟨Z3500,(R Z7278 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z647 u109 109),Z4923,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1447,(R Z5467 u114 114),Z1447,Z1447⟩,⟨Z2507,Z6532,Z2507,Z2507⟩,⟨Z3762,(R Z7713 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u21 (R u1 Z830 1) 21),Z5071,(R u21 (R u1 Z830 1) 21),(R u21 (R u1 Z830 1) 21)⟩,⟨(R u36 Z1822 36),(R (R Z5630 u32 32) u109 109),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2848 u51 51),(R Z6801 u104 104),(R Z2848 u51 51),(R Z2848 u51 51)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4753 u12 12) u76 76),Z267,Z267⟩,⟨(R u21 Z1077 21),(R (R Z5241 u32 32) u114 114),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R u57 Z2102 57),Z5977,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7011 u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R Z4834 u12 12) u32 32) u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1251 57),Z5371,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2293 u76 76) u100 100),Z6240,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3568,(R Z7459 u95 95),Z3568,Z3568⟩⟩,⟨⟨Z683,(R Z4946 u114 114),Z683,Z683⟩,⟨(R u62 Z1519 62),(R (R Z5495 u114 114) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u115 Z2645 115),Z6632,(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3828,(R (R Z7788 u95 95) u104 104),Z3828,Z3828⟩⟩,⟨⟨Z901,Z5108,Z901,Z901⟩,⟨(R u36 Z1838 36),(R Z5732 u114 114),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6834 u104 104),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z4077⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35585 ok35585)
