import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s25338 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963856088204754972) (lf 155653) (lf 155653)) (node (lf 11068316686594672508964) (lf 9150593979034708475980) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 122609976631495) (lf 8781343810401557757964) (lf 122609976631495) (lf 122609976631495)) (lf 3457325)) (node (node (lf 1663115) (lf 9150449850652492824628) (lf 1663115) (lf 1663115)) (node (lf 105015642841255) (lf 1130496974085505032) (lf 105015642841255) (lf 105015642841255)) (node (lf 13134604255219358924836) (lf 6494001601647080685604) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3457393)) (node (node (lf 7822230220957683957892) (lf 7896161326730020814902) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 13624713411) (lf 1130494776941264932) (lf 13624713411) (lf 13624713411)) (lf 1974385) (lf 12214951990)) (node (node (lf 11476967587) (lf 12885639232) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 6051198663690790535176) (lf 5436465223) (lf 5436465223)) (lf 136905708437736) (lf 117657073172566))) (node (node (node (lf 1204363) (lf 9150395803058917769260) (lf 1204363) (lf 1204363)) (node (lf 7449485359) (lf 117654455795798) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930391) (lf 8560081965106489327636) (lf 136904298930391) (lf 136904298930391)) (lf 3178821)) (node (node (lf 7527046286980775231620) (lf 954862083760619572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8120705077) (lf 1130496974353940492) (lf 8120705077) (lf 8120705077)) (node (lf 131407143297191) (lf 8560054953404329705510) (lf 131407143297191) (lf 131407143297191)) (lf 3391869)) (node (node (lf 1220745) (lf 1116992771199811638) (lf 1220745) (lf 1220745)) (node (lf 12027664488512300269574) (lf 1130525563401519142) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 974947) (lf 1138746)) (node (node (lf 98967120789636) (lf 9150548936441364922432) (lf 98967120789636) (lf 98967120789636)) (node (lf 14966972615) (lf 8560027915313891016712) (lf 14966972615) (lf 14966972615)) (lf 210014640521278) (lf 1117024658312331376))) (node (node (node (lf 4630683653) (lf 136350985551916) (lf 4630683653) (lf 4630683653)) (node (lf 105564995944592) (lf 126450951569498) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832804045) (lf 7453232285785140805654) (lf 14832804045) (lf 14832804045)) (lf 3490133)) (node (node (lf 9731940489) (lf 864791188308705334) (lf 9731940489) (lf 9731940489)) (node (lf 4094124061) (lf 1130507970007253012) (lf 4094124061) (lf 4094124061)) (node (lf 8121098345) (lf 8560081977201117233194) (lf 8121098345) (lf 8121098345)) (lf 10470088732)) (node (node (lf 10470252682) (lf 13690830906) (lf 10470252682) (lf 10470252682)) (node (lf 50032947060803) (lf 1130525564072607792) (lf 50032947060803) (lf 50032947060803)) (lf 2056403) (lf 105562445217856)) (node (node (lf 3288653833) (lf 136353669906516) (lf 3288653833) (lf 3288653833)) (node (lf 1080978823360118928) (lf 7305766411889671651336) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3227913) (lf 810733701947621404))) (node (node (node (lf 581639) (lf 12080070708) (lf 581639) (lf 581639)) (node (lf 4094074901) (lf 137999716098084) (lf 4094074901) (lf 4094074901)) (node (lf 53332690018385) (lf 7969732114849716273178) (lf 53332690018385) (lf 53332690018385)) (lf 3514795)) (node (node (lf 10403094675) (lf 112162400469046) (lf 10403094675) (lf 10403094675)) (node (lf 12886466742) (lf 1130531059885998102) (lf 12886466742) (lf 12886466742)) (node (lf 1957999) (lf 8560262138778398425162) (lf 1957999) (lf 1957999)) (lf 94567328989228)) (node (node (lf 4228112407) (lf 123151745499194) (lf 4228112407) (lf 4228112407)) (node (lf 44535388872717) (lf 1130534361642156102) (lf 44535388872717) (lf 44535388872717)) (lf 8121147447) (lf 16644104312)) (node (node (lf 58827831877675) (lf 15033253984) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308434414017740820) (lf 6124985642184786214924) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227927) (lf 1116978477548388380)))) (node (node (node (node (lf 286739) (lf 1008892085149630492) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 8265105231896812109908) (lf 97318390292621) (lf 97318390292621)) (node (lf 8191327264458147414166) (lf 8560054939110678544396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473717)) (node (node (lf 80999653353768227677749252) (lf 12080332852) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1107989974220161190) (lf 1130514566271811592) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 57731273252903) (lf 8191147092427720228900) (lf 57731273252903) (lf 57731273252903)) (lf 3424627)) (node (node (lf 10256777044238822162438) (lf 954863183674900534) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8338874188302428700867) (lf 1130512369127571492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1657386792259289136) (lf 963870384875814966)) (node (node (lf 12013887651) (lf 12885770304) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 7453160220494521352200) (lf 6375989323) (lf 6375989323)) (lf 25502318652) (lf 126453166162010))) (node (node (node (lf 1597587) (lf 864785690750566444) (lf 1597587) (lf 1597587)) (node (lf 4228243495) (lf 1117010363385856086) (lf 4228243495) (lf 4228243495)) (node (lf 15101272277) (lf 7969876226739257507860) (lf 15101272277) (lf 15101272277)) (lf 3227975)) (node (node (lf 1187979) (lf 8486466143189543338036) (lf 1187979) (lf 1187979)) (node (lf 34638710399003) (lf 1130512367516958732) (lf 34638710399003) (lf 34638710399003)) (node (lf 8781695141208057757862) (lf 7305766428382346068006) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3506557)) (node (node (lf 118757323341960) (lf 1035927976699265078) (lf 118757323341960) (lf 118757323341960)) (node (lf 98531217821735768159698950) (lf 1130512369530224682) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 811059) (lf 123154631229498)) (node (node (lf 88859811120685952352403462) (lf 1116998268758032448) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 7305658325498614562824) (lf 1712209) (lf 1712209)) (lf 3227907) (lf 94568469331996))) (node (node (node (lf 11074084997) (lf 1035922479141044268) (lf 11074084997) (lf 11074084997)) (node (lf 1466419) (lf 1117024657037197402) (lf 1466419) (lf 1466419)) (node (lf 1826911) (lf 7010528442413815775254) (lf 1826911) (lf 1826911)) (lf 3424599)) (node (node (lf 1187977) (lf 100061598400566) (lf 1187977) (lf 1187977)) (node (lf 4094074925) (lf 1130534358286712852) (lf 4094074925) (lf 4094074925)) (node (lf 16644907238) (lf 8560289142783976652842) (lf 16644907238) (lf 16644907238)) (lf 85771235917852)) (node (node (lf 15944730714125) (lf 15033172026) (lf 15944730714125) (lf 15944730714125)) (node (lf 99739700883462732043010058) (lf 1130514569895690302) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1728691) (lf 13691347020)) (node (node (lf 7046750217) (lf 126458199326806) (lf 7046750217) (lf 7046750217)) (node (lf 5839167571) (lf 8781505937789120135176) (lf 5839167571) (lf 5839167571)) (lf 3244301) (lf 7822239228152575868956))) (node (node (node (lf 1630343) (lf 98962086772788) (lf 1630343) (lf 1630343)) (node (lf 134152566751380) (lf 138001460928574) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101321425) (lf 8191102050933888303130) (lf 15101321425) (lf 15101321425)) (lf 3457381)) (node (node (lf 14161240211) (lf 123157516910646) (lf 14161240211) (lf 14161240211)) (node (lf 4362592317) (lf 765696606900404250) (lf 4362592317) (lf 4362592317)) (node (lf 7584210991) (lf 8781695132953935151192) (lf 7584210991) (lf 7584210991)) (lf 864790093830291508)) (node (node (lf 1843357) (lf 136347495645242) (lf 1843357) (lf 1843357)) (node (lf 121509793849485) (lf 1130531063375659082) (lf 121509793849485) (lf 121509793849485)) (lf 7986798679) (lf 963886877550231636)) (node (node (lf 90068884478223274941366282) (lf 868452) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9003002017000365523092) (lf 7231790286609372577804) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3162395) (lf 9150449837458353291292)))) (node (node (node (node (lf 1138821) (lf 1116978477548781596) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 9150548947436481200212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798001593970114710) (lf 8191210129628363997196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391803)) (node (node (lf 112710479126669) (lf 12080463924) (lf 112710479126669) (lf 112710479126669)) (node (lf 9076653868811560468630) (lf 1130531058946473992) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 108203214782563847118798918) (lf 7969903257133114802212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408249)) (node (node (lf 14429905047) (lf 8486466144289054965814) (lf 14429905047) (lf 14429905047)) (node (lf 11953940561512599404548) (lf 1130534359360454692) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 132507057856721) (lf 1035927979182309430)) (node (node (lf 6778363941) (lf 7896161332227578953792) (lf 6778363941) (lf 6778363941)) (node (lf 7449862223) (lf 7010456377123196321800) (lf 7449862223) (lf 7449862223)) (lf 1941725) (lf 123154631262304))) (node (node (node (lf 872488965) (lf 94564711350316) (lf 872488965) (lf 872488965)) (node (lf 4362477613) (lf 9150593984532266614870) (lf 4362477613) (lf 4362477613)) (node (lf 52232909905995) (lf 6125012669280108625942) (lf 52232909905995) (lf 52232909905995)) (lf 3195211)) (node (node (lf 113259362467974) (lf 98963160776756) (lf 113259362467974) (lf 113259362467974)) (node (lf 34638576050203) (lf 1130525561656688652) (lf 34638576050203) (lf 34638576050203)) (node (lf 1908841) (lf 8560145025396877279270) (lf 1908841) (lf 1908841)) (lf 3408255)) (node (node (lf 50031738724379) (lf 1116992771199942710) (lf 50031738724379) (lf 50031738724379)) (node (lf 963883583311200390) (lf 1130525563669954602) (lf 963883583311200390) (lf 963883583311200390)) (lf 2056437) (lf 9329000506)) (node (node (lf 1035927981061849222) (lf 126457528238156) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 101553901350691461298487312) (lf 8191102041038283653128) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3318163) (lf 7084360458003596869660))) (node (node (node (lf 13221601413) (lf 819754092120686644) (lf 13221601413) (lf 13221601413)) (node (lf 12282405043) (lf 1080990361923141732) (lf 12282405043) (lf 12282405043)) (node (lf 6376087639) (lf 7969849206241004863510) (lf 6376087639) (lf 6376087639)) (lf 3440987)) (node (node (lf 1712273) (lf 1116992771199549494) (lf 1712273) (lf 1712273)) (node (lf 4362592315) (lf 1130496975025029142) (lf 4362592315) (lf 4362592315)) (node (lf 61030076801067) (lf 8560289146082511536176) (lf 61030076801067) (lf 61030076801067)) (lf 819749699509993516)) (node (node (lf 10537361557) (lf 16107044922) (lf 10537361557) (lf 10537361557)) (node (lf 113263389532354) (lf 1130534361105285182) (lf 113263389532354) (lf 113263389532354)) (lf 958549) (lf 14362435670)) (node (node (lf 303113) (lf 15033172058) (lf 303113) (lf 303113)) (node (lf 14430150867) (lf 8191327221019652587528) (lf 14430150867) (lf 14430150867)) (lf 3244303) (lf 9150404801462079504412))) (node (node (node (lf 1138699) (lf 98963160514612) (lf 1138699) (lf 1138699)) (node (lf 3691405335) (lf 138003608412254) (lf 3691405335) (lf 3691405335)) (node (lf 7181475939) (lf 7453340374375221149722) (lf 7181475939) (lf 7181475939)) (lf 3424615)) (node (node (lf 10182981046450943836164) (lf 131953610063926) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1597507) (lf 1130507970409906202) (lf 1597507) (lf 1597507)) (lf 110620845065368920025317422) (lf 98965375369268)) (node (node (lf 1843393) (lf 126450951569466) (lf 1843393) (lf 1843393)) (node (lf 8707854109071898132676) (lf 1130534362313244752) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16712130743) (lf 1035944471588290644)) (node (node (lf 94569476931722) (lf 136354877866086) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775720983) (lf 7969660049559096819724) (lf 52232775720983) (lf 52232775720983)) (lf 3440925) (lf 10469802012)))) (node (node (node (node (lf 1138823) (lf 7896017206044386557996) (lf 1138823) (lf 1138823)) (node (lf 1062946280693858444) (lf 9150593983432754987092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526963769431) (lf 7010456383720266088468) (lf 66526963769431) (lf 66526963769431)) (lf 3211583)) (node (node (lf 6346382602072256233604) (lf 918833286741590068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532535) (lf 1130485979237498892) (lf 532535) (lf 532535)) (node (lf 131407277777063) (lf 8560262117887677497380) (lf 131407277777063) (lf 131407277777063)) (lf 3506553)) (node (node (lf 14563860629) (lf 1008906378532306998) (lf 14563860629) (lf 14563860629)) (node (lf 112163408068740) (lf 1130512369261789222) (lf 112163408068740) (lf 112163408068740)) (lf 1085498367919587504) (lf 100064887128118)) (node (node (lf 99517413499013) (lf 9150539929242110165056) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040730831) (lf 8781343808202534502408) (lf 16040730831) (lf 16040730831)) (lf 7986733119) (lf 136348770959460))) (node (node (node (lf 1409392645) (lf 9150449846254446313516) (lf 1409392645) (lf 1409392645)) (node (lf 106114751766673) (lf 123152013983834) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 6272640665065582018582) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244369)) (node (node (lf 5435957261) (lf 9150593965840568942644) (lf 5435957261) (lf 5435957261)) (node (lf 11584825526706189451290) (lf 1130494775867523092) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8121032807) (lf 8781559997477323096102) (lf 8121032807) (lf 8121032807)) (lf 105562444922887)) (node (node (lf 85232590831888008332066826) (lf 105559156588602) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486466157489704943750) (lf 1130512369932877872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023651) (lf 918839886428602432)) (node (node (lf 319525) (lf 123159530176596) (lf 319525) (lf 319525)) (node (lf 123709085556881) (lf 7305676339897124077576) (lf 123709085556881) (lf 123709085556881)) (lf 3514795) (lf 7896017197248293535772))) (node (node (node (lf 7231862348606289805445) (lf 819754094268170292) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12282388627) (lf 1117024657037197418) (lf 12282388627) (lf 12282388627)) (node (lf 15034212558) (lf 8560199059796312801302) (lf 15034212558) (lf 15034212558)) (lf 3375457)) (node (node (lf 1812111379) (lf 8265006136212335362102) (lf 1812111379) (lf 1812111379)) (node (lf 4228341807) (lf 1130514567211335702) (lf 4228341807) (lf 4228341807)) (node (lf 16175177933) (lf 8781695118660283990078) (lf 16175177933) (lf 16175177933)) (lf 954857688331354156)) (node (node (lf 990878240020267148) (lf 112157300195386) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 113263322349706) (lf 1130514570432561222) (lf 113263322349706) (lf 113263322349706)) (lf 2007221) (lf 1138788)) (node (node (lf 860209) (lf 16107044954) (lf 860209) (lf 860209)) (node (lf 963886882651390098) (lf 8781695088973470040072) (lf 963886882651390098) (lf 963886882651390098)) (lf 3178773) (lf 1008892084880883740))) (node (node (node (lf 614411) (lf 7527136372163099492404) (lf 614411) (lf 614411)) (node (lf 34638307680295) (lf 1130485978969063432) (lf 34638307680295) (lf 34638307680295)) (node (lf 57731139018789) (lf 8781559990880253329434) (lf 57731139018789) (lf 57731139018789)) (lf 3342703)) (node (node (lf 14295474325) (lf 8486421108292781178934) (lf 14295474325) (lf 14295474325)) (node (lf 5570617411) (lf 1130517866014703642) (lf 5570617411) (lf 5570617411)) (lf 131957436235982) (lf 100059450884103)) (node (node (lf 2886000675) (lf 1117024657037197370) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 1130534363252768862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2039929) (lf 1008923973335646294)) (node (node (lf 33538393350187) (lf 963882476483821644) (lf 33538393350187) (lf 33538393350187)) (node (lf 103367511432038939215151126) (lf 5682272791614206427148) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195179) (lf 9150503880653881835548))))) (node (node (node (node (node (lf 548869) (lf 8265105201110486532124) (lf 548869) (lf 548869)) (node (lf 11068316686594672508940) (lf 1117004865827799116) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 135804653068487) (lf 7969732107153134878732) (lf 135804653068487) (lf 135804653068487)) (lf 3522861)) (node (node (lf 1155085) (lf 112162266251316) (lf 1155085) (lf 1155085)) (node (lf 100617327796375) (lf 1130500272620437512) (lf 100617327796375) (lf 100617327796375)) (node (lf 1892455) (lf 8191102056431446442020) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 1237015) (lf 8265096208204882935862) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 1130496975964553252) (lf 13624729795) (lf 13624729795)) (lf 62129856716849) (lf 918834388870463542)) (node (node (lf 11476983971) (lf 123158187999296) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 6493920521460625080328) (lf 6376005711) (lf 6376005711)) (lf 136905708437720) (lf 1117010364661170262))) (node (node (node (lf 1335435) (lf 819749694074175532) (lf 1335435) (lf 1335435)) (node (lf 3154468903) (lf 1035945568885227606) (lf 3154468903) (lf 3154468903)) (node (lf 15101272279) (lf 7453340371076686266388) (lf 15101272279) (lf 15101272279)) (lf 3227973)) (node (node (lf 253969) (lf 963869282344288308) (lf 253969) (lf 253969)) (node (lf 991285) (lf 1130500272888872972) (lf 991285) (lf 991285)) (node (lf 135805189808295) (lf 7969786164642314584102) (lf 135805189808295) (lf 135805189808295)) (lf 3416479)) (node (node (lf 1777813) (lf 8486511180285328752694) (lf 1777813) (lf 1777813)) (node (lf 12027736546106338197510) (lf 1130534359494672422) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 974931) (lf 112159514787898)) (node (node (lf 810742502000967812) (lf 1035933474257322048) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040714439) (lf 6272640657369000624136) (lf 16040714439) (lf 16040714439)) (lf 3187075) (lf 6641602571436743295004))) (node (node (node (lf 4630814725) (lf 8265105209906579554348) (lf 4630814725) (lf 4630814725)) (node (lf 131954281685164) (lf 1080990361923141722) (lf 131954281685164) (lf 131954281685164)) (node (lf 14832803997) (lf 7969741119849947774998) (lf 14832803997) (lf 14832803997)) (lf 3539285)) (node (node (lf 1187981) (lf 12214288438) (lf 1187981) (lf 1187981)) (node (lf 4362575925) (lf 1130512368053829652) (lf 4362575925) (lf 4362575925)) (node (lf 136905372803303) (lf 8781505956480817807402) (lf 136905372803303) (lf 136905372803303)) (lf 10470121500)) (node (node (lf 85772310036618) (lf 14227767354) (lf 85772310036618) (lf 85772310036618)) (node (lf 58829979623499) (lf 1130531061630828592) (lf 58829979623499) (lf 58829979623499)) (lf 2056371) (lf 105560230330375)) (node (node (lf 7046832167) (lf 14362034262) (lf 7046832167) (lf 7046832167)) (node (lf 1080987069898670224) (lf 7453340364479616499720) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3326217) (lf 8855247889082935050268))) (node (node (node (lf 1122439) (lf 918833285130829876) (lf 1122439) (lf 1122439)) (node (lf 3557072917) (lf 137999850315814) (lf 3557072917) (lf 3557072917)) (node (lf 193520556818520) (lf 6272640667264605274138) (lf 193520556818520) (lf 193520556818520)) (lf 3375461)) (node (node (lf 14161191059) (lf 116560447045686) (lf 14161191059) (lf 14161191059)) (node (lf 1573055) (lf 1130534358420930582) (lf 1573055) (lf 1573055)) (node (lf 62129856929895) (lf 8560289160376162697290) (lf 62129856929895) (lf 62129856929895)) (lf 1116987274916986924)) (node (node (lf 6375596055) (lf 126450683035706) (lf 6375596055) (lf 6375596055)) (node (lf 114912724082885) (lf 1130517869235929162) (lf 114912724082885) (lf 114912724082885)) (lf 974951) (lf 16644137080)) (node (node (lf 32438747488291) (lf 131956428636256) (lf 32438747488291) (lf 32438747488291)) (node (lf 9003002018649834406084) (lf 6272559594774731063308) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3277079) (lf 105563585773596)))) (node (node (node (node (lf 548883) (lf 1116978477548732444) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 963886875201421396) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061571222) (lf 8560081960708442816524) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3522869)) (node (node (lf 81000833945388945089052676) (lf 123157382692916) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1107989974220161174) (lf 1130517864806744072) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 56631493189671) (lf 8560081973902582349860) (lf 56631493189671) (lf 56631493189671)) (lf 3473779)) (node (node (lf 10256777044239291965446) (lf 8855392018564662329398) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 1130514568150859812) (lf 1613893) (lf 1613893)) (lf 132507192074449) (lf 100064886997046)) (node (node (lf 15235113123) (lf 131954281152576) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 7969669054559328321544) (lf 7449731147) (lf 7449731147)) (lf 2056429) (lf 9329000538))) (node (node (node (lf 1597603) (lf 918828887084318764) (lf 1597603) (lf 1597603)) (node (lf 7449468967) (lf 1008923970986836054) (lf 7449468967) (lf 7449468967)) (node (lf 16711885013) (lf 7969930269934786052116) (lf 16711885013) (lf 16711885013)) (lf 3260743)) (node (node (lf 1695889) (lf 963869283418030132) (lf 1695889) (lf 1695889)) (node (lf 33539064422427) (lf 1130514566540247052) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076843046387410583718) (lf 7453340380972290916390) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3539325)) (node (node (lf 1269787) (lf 1035927976967716918) (lf 1269787) (lf 1269787)) (node (lf 127007486173379) (lf 1130514568553513002) (lf 127007486173379) (lf 127007486173379)) (lf 679987) (lf 9328951354)) (node (node (lf 127005875298467) (lf 1116998268758081600) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192781) (lf 7453232278088559411208) (lf 62128917192781) (lf 62128917192781)) (lf 3252619) (lf 774704904525938716))) (node (node (node (lf 13221568645) (lf 1116987273641672748) (lf 13221568645) (lf 13221568645)) (node (lf 3691421747) (lf 1117015860944076896) (lf 3691421747) (lf 3691421747)) (node (lf 53332690034775) (lf 8191120063133374562326) (lf 53332690034775) (lf 53332690034775)) (lf 3490135)) (node (node (lf 11879456905) (lf 1035927976698921014) (lf 11879456905) (lf 11879456905)) (node (lf 4094074909) (lf 1130488178931875862) (lf 4094074909) (lf 4094074909)) (node (lf 136355549880550) (lf 8781650071668893925418) (lf 136355549880550) (lf 136355549880550)) (lf 85771235967004)) (node (node (lf 1279055281468424212) (lf 819258) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 99740291179273090748661770) (lf 1130517868430622782) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9224480056518695862450) (lf 14228185172)) (node (node (lf 401445) (lf 14362165334) (lf 401445) (lf 401445)) (node (lf 6107603027) (lf 7453376393276635529224) (lf 6107603027) (lf 6107603027)) (lf 3326221) (lf 8486322014807327686684))) (node (node (node (lf 1122313) (lf 1008905279020417076) (lf 1122313) (lf 1122313)) (node (lf 1098977826827436180) (lf 138001997799494) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272273) (lf 8560036932408750424090) (lf 15101272273) (lf 15101272273)) (lf 3506533)) (node (node (lf 1220629) (lf 12214632502) (lf 1220629) (lf 1220629)) (node (lf 4362592305) (lf 1130496975293464602) (lf 4362592305) (lf 4362592305)) (lf 7449960551) (lf 12080701492)) (node (node (lf 12953297041) (lf 123152013983802) (lf 12953297041) (lf 12953297041)) (node (lf 114912724033677) (lf 1130534361910591562) (lf 114912724033677) (lf 114912724033677)) (lf 7986667575) (lf 116557561413716)) (node (node (lf 90068884532267570048622602) (lf 16107044964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834291348) (lf 7305577262904345001996) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195163) (lf 116558702215196)))) (node (node (node (node (lf 1204357) (lf 9150666010240467468316) (lf 1204357) (lf 1204357)) (node (lf 1062946280693907620) (lf 1008922871206723668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1777753) (lf 8191327223218675843084) (lf 1777753) (lf 1777753)) (lf 3440955)) (node (node (lf 112711552868493) (lf 131953475846196) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362526773) (lf 1130534357481406472) (lf 4362526773) (lf 4362526773)) (node (lf 108203214782563847118798886) (lf 7969930278730879074340) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424633)) (node (node (lf 963870385950048390) (lf 963870382929657910) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 117111747289283) (lf 1130496976098770982) (lf 117111747289283) (lf 117111747289283)) (lf 132507057856689) (lf 100062672109575)) (node (node (lf 6778429477) (lf 8265096213702441074752) (lf 6778429477) (lf 6778429477)) (node (lf 14027448523) (lf 7305604282303086018568) (lf 14027448523) (lf 14027448523)) (lf 137455329968348) (lf 1035951068926492768))) (node (node (node (lf 1409359877) (lf 94565114003500) (lf 1409359877) (lf 1409359877)) (node (lf 7583703085) (lf 1035945568885309526) (lf 7583703085) (lf 7583703085)) (node (lf 52232909840411) (lf 7010456384819777716246) (lf 52232909840411) (lf 52232909840411)) (lf 3244363)) (node (node (lf 1187857) (lf 1008905279289163828) (lf 1187857) (lf 1187857)) (node (lf 32439015923739) (lf 1130534357749841932) (lf 32439015923739) (lf 32439015923739)) (node (lf 62129454243941) (lf 8781505954281794551846) (lf 62129454243941) (lf 62129454243941)) (lf 3441023)) (node (node (lf 50031738740763) (lf 12885426234) (lf 50031738740763) (lf 50031738740763)) (node (lf 1035941177349128326) (lf 1130531061228175402) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2007267) (lf 136348770959418)) (node (node (lf 126456052375686) (lf 13691076684) (lf 126456052375686) (lf 126456052375686)) (node (lf 12396716473473078771728) (lf 8560036922513145774088) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3350935) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 7084369478396991160372) (lf 11074183301) (lf 11074183301)) (node (lf 12148170915) (lf 136347495776356) (lf 12148170915) (lf 12148170915)) (node (lf 6376087583) (lf 8191210135125922136086) (lf 6376087583) (lf 6376087583)) (lf 3490139)) (node (node (lf 14027202705) (lf 105565330604086) (lf 14027202705) (lf 14027202705)) (node (lf 4362592311) (lf 1130500273559961622) (lf 4362592311) (lf 4362592311)) (node (lf 61030076604459) (lf 8781695110963702595632) (lf 61030076604459) (lf 61030076604459)) (lf 94561892663303)) (node (node (lf 10537361549) (lf 16643981370) (lf 10537361549) (lf 10537361549)) (node (lf 927853687049044106) (lf 1130512371275055172) (lf 927853687049044106) (lf 927853687049044106)) (lf 958517) (lf 1138778)) (node (node (lf 860197) (lf 819290) (lf 860197) (lf 860197)) (node (lf 14295916739) (lf 8560262102494514708488) (lf 14295916739) (lf 14295916739)) (lf 3260687) (lf 10469457948))) (node (node (node (lf 106507) (lf 1080962874132086836) (lf 106507) (lf 106507)) (node (lf 4228309031) (lf 138004682154094) (lf 4228309031) (lf 4228309031)) (node (lf 7181492323) (lf 7969849208440028119066) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 12147925139) (lf 136351656640566) (lf 12147925139) (lf 12147925139)) (node (lf 4765294659) (lf 1130511268944838682) (lf 4765294659) (lf 4765294659)) (lf 132507192058063) (lf 1008905281906409524)) (node (node (lf 123158188490896) (lf 1080990361923141690) (lf 123158188490896) (lf 123158188490896)) (node (lf 8117504253868195217548) (lf 1130525566756962392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577781975) (lf 1117009264881107028)) (node (node (lf 11476942986) (lf 16107044970) (lf 11476942986) (lf 11476942986)) (node (lf 48934106488855) (lf 8191020978444014092300) (lf 48934106488855) (lf 48934106488855)) (lf 3227943) (lf 10469851164)))) (node (node (node (node (lf 1204359) (lf 810742496966901804) (lf 1204359) (lf 1204359)) (node (lf 3288719403) (lf 1117009263874310228) (lf 3288719403) (lf 3288719403)) (node (lf 66526963769429) (lf 8781343814799604269076) (lf 66526963769429) (lf 66526963769429)) (lf 3277119)) (node (node (lf 7526974222789667537028) (lf 9150503893848021368884) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8120705079) (lf 1130488178260787212) (lf 8120705079) (lf 8120705079)) (node (lf 135805324288167) (lf 8781623046772594769956) (lf 135805324288167) (lf 135805324288167)) (lf 3187075)) (node (node (lf 1237129) (lf 1035927976699183158) (lf 1237129) (lf 1237129)) (node (lf 116561454579844) (lf 1130514568285077542) (lf 116561454579844) (lf 116561454579844)) (lf 1085498367919390896) (lf 1080963975456096310)) (node (node (lf 810742502000967812) (lf 963875879414054976) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893198023) (lf 6125057697579801018376) (lf 13893198023) (lf 13893198023)) (lf 7449862207) (lf 126453166194790))) (node (node (node (lf 2483134469) (lf 112161729380396) (lf 2483134469) (lf 2483134469)) (node (lf 132504104607917) (lf 1080987063388209242) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224209946) (lf 7010510428015306260502) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3342673)) (node (node (lf 3288473609) (lf 1080962874132430900) (lf 3288473609) (lf 3288473609)) (node (lf 4362575931) (lf 1130496974890811412) (lf 4362575931) (lf 4362575931)) (node (lf 66528037642341) (lf 8191327237512327004198) (lf 66528037642341) (lf 66528037642341)) (lf 774704907143184412)) (node (node (lf 85232590957989897477251082) (lf 105560230330426) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1663051) (lf 1130514568956166192) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 954868683447631936)) (node (node (lf 2617548809) (lf 14227898452) (lf 2617548809) (lf 2617548809)) (node (lf 132505178579089) (lf 8560054936911655288840) (lf 132505178579089) (lf 132505178579089)) (lf 3383707) (lf 8264952078723155656732))) (node (node (node (lf 73735) (lf 8264961099116549947444) (lf 73735) (lf 73735)) (node (lf 1482805) (lf 137997837049864) (lf 1482805) (lf 1482805)) (node (lf 123160269340878) (lf 8560226081394077073430) (lf 123160269340878) (lf 123160269340878)) (lf 3408225)) (node (node (lf 1812127763) (lf 864791191127326774) (lf 1812127763) (lf 1812127763)) (node (lf 4228341791) (lf 1130517865746268182) (lf 4228341791) (lf 4228341791)) (node (lf 16175177901) (lf 8191327254005001420868) (lf 16175177901) (lf 16175177901)) (lf 94567328858156)) (node (node (lf 2080595991) (lf 1117004865827602490) (lf 2080595991) (lf 2080595991)) (node (lf 1679437) (lf 1130517868967493702) (lf 1679437) (lf 1679437)) (lf 2023543) (lf 15436177510)) (node (node (lf 7046832137) (lf 16643981402) (lf 7046832137) (lf 7046832137)) (node (lf 1744981) (lf 5534689831825006821388) (lf 1744981) (lf 1744981)) (lf 3227925) (lf 85768618328092))) (node (node (node (lf 1155211) (lf 7822284277342989189172) (lf 1155211) (lf 1155211)) (node (lf 34638307581975) (lf 1130488177992351752) (lf 34638307581975) (lf 34638307581975)) (node (lf 13134604255219359170628) (lf 8191327230915257237530) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3375473)) (node (node (lf 12147925125) (lf 918834386655871030) (lf 12147925125) (lf 12147925125)) (node (lf 5570650179) (lf 1130525562596212762) (lf 5570650179) (lf 5570650179)) (lf 16108085454) (lf 100064886734902)) (node (node (lf 3422904355) (lf 112163071557696) (lf 3422904355) (lf 3422904355)) (node (lf 8707854109071898083468) (lf 1130534363923857512) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8121032793) (lf 117657073123414)) (node (node (lf 26941055131661) (lf 9150548943038434689100) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441748167) (lf 6124994649384040972300) (lf 119311441748167) (lf 119311441748167)) (lf 3260715) (lf 8265096193911231774748))))) (node (node (node (node (node (lf 155659) (lf 1008892084881145884) (lf 155659) (lf 155659)) (node (lf 11068316684945203691532) (lf 1117004865827848268) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 122609976533143) (lf 8560027917512914272268) (lf 122609976533143) (lf 122609976533143)) (lf 3309873)) (node (node (lf 24740152582149) (lf 116560312827956) (lf 24740152582149) (lf 24740152582149)) (node (lf 105015642742935) (lf 1130507969201946632) (lf 105015642742935) (lf 105015642742935)) (node (lf 61029942616135) (lf 8560036937906308562980) (lf 61029942616135) (lf 61029942616135)) (lf 3359091)) (node (node (lf 10256632915856606773254) (lf 954863183272247350) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 14161600707) (lf 1130500274499485732) (lf 14161600707) (lf 14161600707)) (lf 1657386792662138960) (lf 954863185621057590)) (node (node (lf 12013854883) (lf 12885721152) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 6124994647185017716744) (lf 7449747535) (lf 7449747535)) (lf 1121531563521933528) (lf 123154631229530))) (node (node (node (lf 1597579) (lf 7084369473998944649260) (lf 1597579) (lf 1597579)) (node (lf 4228243499) (lf 117654858448982) (lf 4228243499) (lf 4228243499)) (node (lf 16711885015) (lf 7969849205141493235732) (lf 16711885015) (lf 16711885015)) (lf 3162439)) (node (node (lf 647199) (lf 8265105214304626065460) (lf 647199) (lf 647199)) (node (lf 991297) (lf 855760902866583564) (lf 991297) (lf 991297)) (node (lf 9076870068535266394310) (lf 8191147093527231856678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3441021)) (node (node (lf 14563844233) (lf 1008906379203444790) (lf 14563844233) (lf 14563844233)) (node (lf 12027736550504384708614) (lf 1130500274902138922) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 974899) (lf 9060433978)) (node (node (lf 98967590576260) (lf 1008911876761583680) (lf 98967590576260) (lf 98967590576260)) (node (lf 16040845519) (lf 6494001586253917896712) (lf 16040845519) (lf 16040845519)) (lf 3195139) (lf 6715389547731715719196))) (node (node (node (lf 9463472261) (lf 9150548925446248644652) (lf 9463472261) (lf 9463472261)) (node (lf 131953275011216) (lf 131948912394330) (lf 131953275011216) (lf 131953275011216)) (node (lf 14832738461) (lf 8191102048734865047574) (lf 14832738461) (lf 14832738461)) (lf 3359063)) (node (node (lf 11879456909) (lf 918834384642457654) (lf 11879456909) (lf 11879456909)) (node (lf 4362575917) (lf 1130514567077117972) (lf 4362575917) (lf 4362575917)) (node (lf 136355549880550) (lf 7969903260431649685546) (lf 136355549880550) (lf 136355549880550)) (lf 85771235835932)) (node (node (lf 10403070090) (lf 14362001466) (lf 10403070090) (lf 10403070090)) (node (lf 58829979639883) (lf 1130534360165761072) (lf 58829979639883) (lf 58829979639883)) (lf 1859795) (lf 105562445267008)) (node (node (lf 319497) (lf 123159664394326) (lf 319497) (lf 319497)) (node (lf 1080987069898653840) (lf 7969849198544423469064) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3178765) (lf 9150395794262824747036))) (node (node (node (lf 1237127) (lf 954862082686664756) (lf 1237127) (lf 1237127)) (node (lf 93091568025196665124454420) (lf 138000118751274) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 193520556818512) (lf 7010510430214329516058) (lf 193520556818512) (lf 193520556818512)) (lf 3391845)) (node (node (lf 10403111059) (lf 117659958689846) (lf 10403111059) (lf 10403111059)) (node (lf 1564854) (lf 1130493676758532122) (lf 1564854) (lf 1564854)) (node (lf 7584211051) (lf 8560262142076933308496) (lf 7584211051) (lf 7584211051)) (lf 819754097556504628)) (node (node (lf 6375858207) (lf 7114276922) (lf 6375858207) (lf 6375858207)) (node (lf 114912724082829) (lf 1130522267282505802) (lf 114912724082829) (lf 114912724082829)) (lf 974935) (lf 112159514902604)) (node (node (lf 58827831894059) (lf 136354475212896) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834406036) (lf 6493920523659648335884) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293463) (lf 7822284264148849655836)))) (node (node (node (node (lf 548899) (lf 1035913683316555804) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 8486466160781729382484) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076770979996205891734) (lf 7453340366678639755276) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424567)) (node (node (lf 81000834017446539126980612) (lf 12080414772) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107986125593821334) (lf 1130522262853320712) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 65428391780423) (lf 7969849213937586257956) (lf 65428391780423) (lf 65428391780423)) (lf 3252619)) (node (node (lf 84023517546408279781031942) (lf 963870381855916086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55531042086981) (lf 1130517866685792292) (lf 55531042086981) (lf 55531042086981)) (lf 132507192074417) (lf 1008906381418037302)) (node (node (lf 1351717) (lf 136352327729216) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 8191029983444245594120) (lf 6375989319) (lf 6375989319)) (lf 2056413) (lf 131950724382810))) (node (node (node (lf 7158066364012550996100) (lf 94564040261676) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600047) (lf 1008923971389489238) (lf 7449600047) (lf 7449600047)) (node (lf 16711950553) (lf 8191327227616722354196) (lf 16711950553) (lf 16711950553)) (lf 3293511)) (node (node (lf 1695883) (lf 9150548929844295155764) (lf 1695883) (lf 1695883)) (node (lf 34638576115755) (lf 1130517865075179532) (lf 34638576115755) (lf 34638576115755)) (node (lf 9076870068535266164902) (lf 7969849215037097885734) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359103)) (node (node (lf 32437673631771) (lf 8855473083357955145782) (lf 32437673631771) (lf 32437673631771)) (node (lf 127008023044291) (lf 1130517867088445482) (lf 127008023044291) (lf 127008023044291)) (lf 13651122103079349665842) (lf 126453166161978)) (node (node (lf 100066766635142) (lf 9150666030031676768320) (lf 100066766635142) (lf 100066766635142)) (node (lf 12396644407632502292496) (lf 7674593206973476683784) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260675) (lf 774704904928591900))) (node (node (node (lf 10000375941) (lf 1008900881242652716) (lf 10000375941) (lf 10000375941)) (node (lf 3959857203) (lf 1080987063388291168) (lf 3959857203) (lf 3959857203)) (node (lf 6510338139) (lf 8560081966206000955414) (lf 6510338139) (lf 6510338139)) (lf 3359067)) (node (node (lf 14026940553) (lf 100062672142390) (lf 14026940553) (lf 14026940553)) (node (lf 4094009373) (lf 1130493676490096662) (lf 4094009373) (lf 4094009373)) (node (lf 16644964585) (lf 8560226095687728234544) (lf 16644964585) (lf 16644964585)) (lf 1116978478823964700)) (node (node (lf 1279055281468424204) (lf 15435874362) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 99740291233317385788735498) (lf 1130525565012131902) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 991349) (lf 14228217940)) (node (node (lf 3288637449) (lf 131955757547606) (lf 3288637449) (lf 3288637449)) (node (lf 5704933395) (lf 8191246156226359771144) (lf 5704933395) (lf 5704933395)) (lf 3162383) (lf 819740901202378780))) (node (node (node (lf 1188959098322862084) (lf 98962757861428) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 134152566636692) (lf 138002266234954) (lf 134152566636692) (lf 134152566636692)) (node (lf 1013431976714764496) (lf 7010528444612839030810) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3539301)) (node (node (lf 46732801187861) (lf 126456051843126) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575601) (lf 1130500273828397082) (lf 12953575601) (lf 12953575601)) (lf 7449960527) (lf 954862086377865268)) (node (node (lf 15101075613) (lf 1117015860944044090) (lf 15101075613) (lf 15101075613)) (node (lf 121510062301325) (lf 1130525566220091472) (lf 121510062301325) (lf 121510062301325)) (lf 16712130791) (lf 1008922873824018516)) (node (node (lf 90068884532267569981440010) (lf 16643981412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1761367) (lf 7453151215494289850380) (lf 1761367) (lf 1761367)) (lf 3244315) (lf 117658213859356)))) (node (node (node (node (lf 1335429) (lf 7084360466799689891884) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907596) (lf 1117009263874228308) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287348821) (lf 8560262104693537964044) (lf 53332287348821) (lf 53332287348821)) (lf 3506491)) (node (node (lf 112711552835717) (lf 136351522422836) (lf 112711552835717) (lf 112711552835717)) (node (lf 450613) (lf 1103463281961631756) (lf 450613) (lf 450613)) (node (lf 128108608643239) (lf 8560226089090658467876) (lf 128108608643239) (lf 128108608643239)) (lf 3449251)) (node (node (lf 1237141) (lf 8855401025763917086774) (lf 1237141) (lf 1237141)) (node (lf 117111747289221) (lf 1130500274633703462) (lf 117111747289221) (lf 117111747289221)) (lf 132506789224625) (lf 100064618692662)) (node (node (lf 55528894341157) (lf 954868680830386240) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027448519) (lf 7969687068957837836296) (lf 14027448519) (lf 14027448519)) (lf 7986864223) (lf 1117015861950873696))) (node (node (node (lf 2483101701) (lf 105564659515436) (lf 2483101701) (lf 2483101701)) (node (lf 7583834161) (lf 1117010363385938006) (lf 7583834161) (lf 7583834161)) (node (lf 50033349713947) (lf 8191048005539336503318) (lf 50033349713947) (lf 50033349713947)) (lf 3178833)) (node (node (lf 1140957193) (lf 8486511179185817124916) (lf 1140957193) (lf 1140957193)) (node (lf 11584834534455804051498) (lf 1130485979774369812) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 7047274597) (lf 7453376409769309945894) (lf 7047274597) (lf 7047274597)) (lf 3473791)) (node (node (lf 50031738707987) (lf 954868679756480570) (lf 50031738707987) (lf 50031738707987)) (node (lf 1035945575395639430) (lf 1130534359763107882) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 2007219) (lf 12886007872)) (node (node (lf 1035927981061849222) (lf 136353133035596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 132505178595533) (lf 8781397851398063046664) (lf 132505178595533) (lf 132505178595533)) (lf 3416479) (lf 7527082315773431414812))) (node (node (node (lf 13221666949) (lf 100067638165556) (lf 13221666949) (lf 13221666949)) (node (lf 12148170899) (lf 1117019159479009382) (lf 12148170899) (lf 12148170899)) (node (lf 123160269340878) (lf 8781505945485701529622) (lf 123160269340878) (lf 123160269340878)) (lf 3539291)) (node (node (lf 1204243) (lf 7527136373262611120182) (lf 1204243) (lf 1204243)) (node (lf 34638576148511) (lf 1130507970141470742) (lf 34638576148511) (lf 34638576148511)) (node (lf 58830516477995) (lf 7969903271426765963326) (lf 58830516477995) (lf 58830516477995)) (lf 94567328596012)) (node (node (lf 86322065875085) (lf 112156226453562) (lf 86322065875085) (lf 86322065875085)) (node (lf 113263389532298) (lf 1130525565414785092) (lf 113263389532298) (lf 113263389532298)) (lf 2040053) (lf 15033491552)) (node (node (lf 7046733833) (lf 15435874394) (lf 7046733833) (lf 7046733833)) (node (lf 14295916691) (lf 8781623031379431981064) (lf 14295916691) (lf 14295916691)) (lf 3293455) (lf 954848888547131420))) (node (node (node (lf 221195) (lf 1116991671687921716) (lf 221195) (lf 221195)) (node (lf 4228309015) (lf 1130480481410842632) (lf 4228309015) (lf 4228309015)) (node (lf 15504007363) (lf 8191210137324945391642) (lf 15504007363) (lf 15504007363)) (lf 3457387)) (node (node (lf 14295408787) (lf 7896125297933001785398) (lf 14295408787) (lf 14295408787)) (node (lf 5033730115) (lf 1130512368456482842) (lf 5033730115) (lf 5033730115)) (lf 131957436235982) (lf 98965375451188)) (node (node (lf 1335331) (lf 131948912394298) (lf 1335331) (lf 1335331)) (node (lf 8707800064226900869260) (lf 1103509466550960216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16577781943) (lf 1117009265149542484)) (node (node (lf 1417261) (lf 16643981418) (lf 1417261) (lf 1417261)) (node (lf 52232641372183) (lf 8559955859918876213260) (lf 52232641372183) (lf 52232641372183)) (lf 3260711) (lf 131951865233436)))) (node (node (node (node (lf 1335431) (lf 8264952087519248678956) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 1117009263874359380) (lf 3288719399) (lf 3288719399)) (node (lf 123709622509781) (lf 6493992585651732906004) (lf 123709622509781) (lf 123709622509781)) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 7896161325630509187124) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 991287) (lf 1130493675819008012) (lf 991287) (lf 991287)) (node (lf 128108608413863) (lf 8560289139485441769508) (lf 128108608413863) (lf 128108608413863)) (lf 3219847)) (node (node (lf 1777815) (lf 100062672404534) (lf 1777815) (lf 1777815)) (node (lf 116561924366468) (lf 1130517866820010022) (lf 116561924366468) (lf 116561924366468)) (lf 1085498367650955440) (lf 1116992772475125814)) (node (node (lf 98967590576290) (lf 8265105220901695832128) (lf 98967590576290) (lf 98967590576290)) (node (lf 14966972619) (lf 6493992579054663139336) (lf 14966972619) (lf 14966972619)) (lf 210014640652382) (lf 1117019160754192486))) (node (node (node (lf 4630618117) (lf 117659287601196) (lf 4630618117) (lf 4630618117)) (node (lf 132503030833297) (lf 1117015860944044122) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101305045) (lf 7231871356900223533078) (lf 15101305045) (lf 15101305045)) (lf 3391829)) (node (node (lf 5435957257) (lf 1116991671688265780) (lf 5435957257) (lf 5435957257)) (node (lf 4094124085) (lf 1130500273425743892) (lf 4094124085) (lf 4094124085)) (node (lf 7584161893) (lf 8560289140584953397286) (lf 7584161893) (lf 7584161893)) (lf 819740903416971292)) (node (node (lf 85232590957989897410068490) (lf 1080969471201902650) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 50033081294923) (lf 1130517867491098672) (lf 50033081294923) (lf 50033081294923)) (lf 2023603) (lf 105562445135936)) (node (node (lf 7046750245) (lf 126458065109076) (lf 7046750245) (lf 7046750245)) (node (lf 1080987069898670284) (lf 7969786148149640167432) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3178761) (lf 810733701544968220))) (node (node (node (lf 188423) (lf 819754095341912116) (lf 188423) (lf 188423)) (node (lf 3557187621) (lf 137998105485324) (lf 3557187621) (lf 3557187621)) (node (lf 14967029966) (lf 8191327228716233981974) (lf 14967029966) (lf 14967029966)) (lf 3440993)) (node (node (lf 3422773267) (lf 8855301946572114755638) (lf 3422773267) (lf 3422773267)) (node (lf 96111964126363120197550110) (lf 1130522263792844822) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15906480301) (lf 8560262135479863541828) (lf 15906480301) (lf 15906480301)) (lf 1008900883859898412)) (node (node (lf 4228112411) (lf 1117009263874179130) (lf 4228112411) (lf 4228112411)) (node (lf 44535388921925) (lf 1130525565549002822) (lf 44535388921925) (lf 44535388921925)) (lf 991351) (lf 1138794)) (node (node (lf 860169) (lf 15033204832) (lf 860169) (lf 860169)) (node (lf 12544308436063486623812) (lf 5682263784414951669772) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3162391) (lf 85769020981276))) (node (node (node (lf 1269899) (lf 8265006135112823734324) (lf 1269899) (lf 1269899)) (node (lf 65425170161703) (lf 1130493675550572552) (lf 65425170161703) (lf 65425170161703)) (node (lf 13134604255219359170596) (lf 8560262112390119358490) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3408241)) (node (node (lf 14295408773) (lf 8855355989767643299894) (lf 14295408773) (lf 14295408773)) (node (lf 6644392003) (lf 1130531060154433562) (lf 6644392003) (lf 6644392003)) (lf 131957436235982) (lf 864791193341919286)) (node (node (lf 6644129827) (lf 116561118134336) (lf 6644129827) (lf 6644129827)) (node (lf 1695823) (lf 5460866824533992112136) (lf 1695823) (lf 1695823)) (lf 13872496543863466164312) (lf 1035945568885194763)) (node (node (lf 24741897609229) (lf 1117004865827717196) (lf 24741897609229) (lf 24741897609229)) (node (lf 135804250415303) (lf 8559964867118130970636) (lf 135804250415303) (lf 135804250415303)) (lf 3309867) (lf 8486457122796149047324))))) (node (node (node (node (node (lf 548875) (lf 85769021243420) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 963886874530332756) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571270) (lf 7010510422517748121612) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424565)) (node (node (lf 42334217805837) (lf 117659824472116) (lf 42334217805837) (lf 42334217805837)) (node (lf 855784546461073558) (lf 1130512367248523272) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 61029942616103) (lf 8560054952304818077732) (lf 61029942616103) (lf 61029942616103)) (lf 3391859)) (node (node (lf 10256777031044682629126) (lf 8486457137089800208438) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 14161633475) (lf 1130507971080994852) (lf 14161633475) (lf 14161633475)) (lf 1657386792662138928) (lf 954863185889493046)) (node (node (lf 15235080355) (lf 126456722931776) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 7010438362724686807048) (lf 5302214727) (lf 5302214727)) (lf 136905574121688) (lf 126452897726554))) (node (node (node (lf 1335443) (lf 100067101294636) (lf 1335443) (lf 1335443)) (node (lf 7449468971) (lf 1080981565830021206) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 8191210134026410508308) (lf 136904298930389) (lf 136904298930389)) (lf 3211591)) (node (node (lf 81605370723245044590002182) (lf 963869283015376948) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638710399019) (lf 1130507969470382092) (lf 34638710399019) (lf 34638710399019)) (node (lf 9076870068535266394278) (lf 8560081975002093977638) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3473789)) (node (node (lf 1777801) (lf 9150593966940080570422) (lf 1777801) (lf 1777801)) (node (lf 12027736550504854511622) (lf 1130507971483648042) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 811091) (lf 9328869434)) (node (node (lf 6912663591) (lf 9150593972437638709312) (lf 6912663591) (lf 6912663591)) (node (lf 8781650092566125297862) (lf 7010510420318724866056) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3219847) (lf 7084324429206577840156))) (node (node (node (lf 10000343173) (lf 1008900880974168108) (lf 10000343173) (lf 10000343173)) (node (lf 131954281685136) (lf 136347495776346) (lf 131954281685136) (lf 131954281685136)) (node (lf 1008927826794610844) (lf 8781397859094644441110) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3408215)) (node (node (lf 14026940557) (lf 963870381587251254) (lf 14026940557) (lf 14026940557)) (node (lf 4362575901) (lf 1130525562193559572) (lf 4362575901) (lf 4362575901)) (node (lf 16108036326) (lf 8560262121186212380714) (lf 16108036326) (lf 16108036326)) (lf 1008892087766876188)) (node (node (lf 1286173) (lf 737338) (lf 1286173) (lf 1286173)) (node (lf 58829979607107) (lf 1130512370872401982) (lf 58829979607107) (lf 58829979607107)) (lf 1859763) (lf 1116998270033264704)) (node (node (lf 860199) (lf 14362116182) (lf 860199) (lf 860199)) (node (lf 1728595) (lf 8560145008904202862600) (lf 1728595) (lf 1728595)) (lf 3195149) (lf 100066027552796))) (node (node (node (lf 1368199) (lf 963869282075623476) (lf 1368199) (lf 1368199)) (node (lf 134152566751396) (lf 138000521404464) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101321433) (lf 7969741122048971030554) (lf 15101321433) (lf 15101321433)) (lf 3424613)) (node (node (lf 12013756563) (lf 12214550582) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 1130494776270176282) (lf 1581121) (lf 1581121)) (node (lf 7584211047) (lf 8560289168072744091736) (lf 7584211047) (lf 7584211047)) (lf 98965375107124)) (node (node (lf 1581213) (lf 131948912263226) (lf 1581213) (lf 1581213)) (node (lf 112713566560397) (lf 1130525565817438282) (lf 112713566560397) (lf 112713566560397)) (lf 974903) (lf 1117004867103031372)) (node (node (lf 90067113590792198824411146) (lf 15435874404) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9002984002601856041108) (lf 7010429357724455305228) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326231) (lf 7896071240443822080028)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855473069064303984668) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577765) (lf 963886875604074580) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798002144061472918) (lf 7969849200743446724620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359035)) (node (node (lf 81000834017453136398098442) (lf 126455917625396) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1107989974220062870) (lf 1130525561388253192) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 61029808136231) (lf 7969876235535350530084) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 12282159251) (lf 8265105215404137693238) (lf 12282159251) (lf 12282159251)) (node (lf 11953868503918561476612) (lf 1130525563267301412) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 132507191877809) (lf 100064887078966)) (node (node (lf 3557138469) (lf 9150503900445091135552) (lf 3557138469) (lf 3557138469)) (node (lf 7449731143) (lf 6125012661583527231496) (lf 7449731143) (lf 7449731143)) (lf 2007261) (lf 136348770959450))) (node (node (node (lf 1089541) (lf 1008900880973905964) (lf 1089541) (lf 1089541)) (node (lf 1450033) (lf 8855446079352376918102) (lf 1450033) (lf 1450033)) (node (lf 1117015867454570708) (lf 8560262109091584475156) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3342663)) (node (node (lf 1695879) (lf 1008905279020679220) (lf 1695879) (lf 1695879)) (node (lf 34638576115739) (lf 1130522263121756172) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076870067985174806694) (lf 8191210143922015158310) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3383707)) (node (node (lf 50029725442067) (lf 1080963973644107830) (lf 50029725442067) (lf 50029725442067)) (node (lf 127008023109831) (lf 1130522265135022122) (lf 127008023109831) (lf 127008023109831)) (lf 2023669) (lf 9060565050)) (node (node (lf 126455045701766) (lf 13691027532) (lf 126455045701766) (lf 126455045701766)) (node (lf 12396716465226540220432) (lf 7969741112153366380552) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3285391) (lf 9150359765465805717532))) (node (node (node (lf 11074117765) (lf 9150666019036560490540) (lf 11074117765) (lf 11074117765)) (node (lf 3959873587) (lf 1117015860944126048) (lf 3959873587) (lf 3959873587)) (node (lf 6510338135) (lf 7453340372176197894166) (lf 6510338135) (lf 6510338135)) (lf 3391835)) (node (node (lf 1450129) (lf 1080963973643714614) (lf 1450129) (lf 1450129)) (node (lf 1564735) (lf 1130494776001740822) (lf 1564735) (lf 1564735)) (node (lf 61030076801099) (lf 8560262124484747264048) (lf 61030076801099) (lf 61030076801099)) (lf 810742500255236140)) (node (node (lf 1279055281468375052) (lf 868410) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 113813212455107) (lf 1130531062570352702) (lf 113813212455107) (lf 113813212455107)) (lf 958565) (lf 14362402902)) (node (node (lf 7046832165) (lf 136353804124246) (lf 7046832165) (lf 7046832165)) (node (lf 6107619411) (lf 8781541966586139164680) (lf 6107619411) (lf 6107619411)) (lf 3211535) (lf 8855256896282189807644))) (node (node (node (lf 79174032212100) (lf 1035926877187293236) (lf 79174032212100) (lf 79174032212100)) (node (lf 1499191) (lf 138002668888144) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 8781415875692177211418) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 10182836931262867980292) (lf 12214681654) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953567408) (lf 855768599447978010) (lf 12953567408) (lf 12953567408)) (lf 7449927759) (lf 963869285632622644)) (node (node (lf 1581201) (lf 136347495727162) (lf 1581201) (lf 1581201)) (node (lf 121509793800333) (lf 1130531063778312272) (lf 121509793800333) (lf 121509793800333)) (lf 16712130775) (lf 116557561495636)) (node (node (lf 11544125578) (lf 15435907174) (lf 11544125578) (lf 11544125578)) (node (lf 52232775721031) (lf 7674512144379207122956) (lf 52232775721031) (lf 52232775721031)) (lf 3375389) (lf 123155772080156)))) (node (node (node (node (lf 1597573) (lf 98967589650476) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 1008922871475208276) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882133) (lf 8559964871516177481748) (lf 66526426882133) (lf 66526426882133)) (lf 3522875)) (node (node (lf 112711552966797) (lf 8265060178308352278580) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120623157) (lf 1130484879725854732) (lf 8120623157) (lf 8120623157)) (node (lf 131407277777095) (lf 8191327236412815376420) (lf 131407277777095) (lf 131407277777095)) (lf 3473785)) (node (node (lf 10134659209) (lf 9150548930943806783542) (lf 10134659209) (lf 10134659209)) (node (lf 116561924366530) (lf 1130507971215212582) (lf 116561924366530) (lf 116561924366530)) (lf 1085498367919587536) (lf 100062672109579)) (node (node (lf 99517413499043) (lf 954868681233039424) (lf 99517413499043) (lf 99517413499043)) (node (lf 14966989007) (lf 8559982879317617229832) (lf 14966989007) (lf 14966989007)) (lf 7986864191) (lf 1117015862219309152))) (node (node (node (lf 4630585349) (lf 864785692495446060) (lf 4630585349) (lf 4630585349)) (node (lf 91882494649641645491191824) (lf 1117010363385987158) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558297154224275530) (lf 8559982887014198624278) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211601)) (node (node (lf 3288473613) (lf 1008905279691817012) (lf 3288473613) (lf 3288473613)) (node (lf 11584834534455804051482) (lf 1130488178797658132) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 7584161895) (lf 8191246172719034187814) (lf 7584161895) (lf 7584161895)) (lf 3506559)) (node (node (lf 85231410240267290920763402) (lf 963875879145439290) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1035945575865442438) (lf 1130507971886301232) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 2056439) (lf 12886040640)) (node (node (lf 3288653861) (lf 117661971955796) (lf 3288653861) (lf 3288653861)) (node (lf 132506252353741) (lf 7010528434717234380808) (lf 132506252353741) (lf 132506252353741)) (lf 3482023) (lf 7822230220953321111580))) (node (node (node (lf 13221798021) (lf 7896026217641687826484) (lf 13221798021) (lf 13221798021)) (node (lf 12282388643) (lf 9150666050922397696102) (lf 12282388643) (lf 12282388643)) (node (lf 15034212566) (lf 8560172038198548529174) (lf 15034212566) (lf 15034212566)) (lf 3318163)) (node (node (lf 1543675923) (lf 864791190053584950) (lf 1543675923) (lf 1543675923)) (node (lf 4228341815) (lf 1130512368188047382) (lf 4228341815) (lf 4228341815)) (node (lf 1630363545429098538) (lf 8560262132181328658494) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 11543863340)) (node (node (lf 10537312397) (lf 1035940071326974010) (lf 10537312397) (lf 10537312397)) (node (lf 112163810721930) (lf 1130534361507938372) (lf 112163810721930) (lf 112163810721930)) (lf 2007253) (lf 15033524320)) (node (node (lf 401417) (lf 868442) (lf 401417) (lf 401417)) (node (lf 14430134467) (lf 8560289124092278980616) (lf 14430134467) (lf 14430134467)) (lf 3326223) (lf 963856087936090140))) (node (node (node (lf 352267) (lf 105565196386356) (lf 352267) (lf 352267)) (node (lf 3691307031) (lf 1130484879457419272) (lf 3691307031) (lf 3691307031)) (node (lf 15504007331) (lf 7969903251635556663322) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 12147990677) (lf 918834385582129206) (lf 12147990677) (lf 12147990677)) (node (lf 5033746499) (lf 1130514567479771162) (lf 5033746499) (lf 5033746499)) (lf 16108085478) (lf 1116991672963498036)) (node (node (lf 2885984291) (lf 136347495776314) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132620) (lf 1130531064717836382) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16577650871) (lf 117656804606038)) (node (node (lf 26941055131685) (lf 136355548954736) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151174) (lf 8781316788803793485836) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3309863) (lf 136349911810076)))) (node (node (node (node (lf 1597575) (lf 810742497637990444) (lf 1597575) (lf 1597575)) (node (lf 4228259887) (lf 9150666041026793046100) (lf 4228259887) (lf 4228259887)) (node (lf 14564384981) (lf 7969732111551181389844) (lf 14564384981) (lf 14564384981)) (lf 3547567)) (node (node (lf 7527046286980976582794) (lf 8265096207105371308084) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532533) (lf 1130494775330652172) (lf 532533) (lf 532533)) (node (lf 127008828350631) (lf 7010528451209908797478) (lf 127008828350631) (lf 127008828350631)) (lf 3375485)) (node (node (lf 14563860617) (lf 1080963973643976758) (lf 14563860617) (lf 14563860617)) (node (lf 1630279) (lf 1130522264866586662) (lf 1630279) (lf 1630279)) (lf 1085497268139327664) (lf 1105978)) (node (node (lf 94569074278532) (lf 963875880085143616) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714443) (lf 8191093033839028895752) (lf 16040714443) (lf 16040714443)) (lf 210014640652350) (lf 136348770959466))) (node (node (node (lf 2483200005) (lf 11543543852) (lf 2483200005) (lf 2483200005)) (node (lf 132504104607889) (lf 136347495727194) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101305037) (lf 7305658333195195957270) (lf 15101305037) (lf 15101305037)) (lf 3424597)) (node (node (lf 5436219409) (lf 1116991671688314932) (lf 5436219409) (lf 5436219409)) (node (lf 4094124077) (lf 855765300913094676) (lf 4094124077) (lf 4094124077)) (node (lf 8121032805) (lf 8781695105466144456742) (lf 8121032805) (lf 8121032805)) (lf 864776899690758172)) (node (node (lf 85772310036618) (lf 1116998268757737530) (lf 85772310036618) (lf 85772310036618)) (node (lf 58829174317131) (lf 1130522265537675312) (lf 58829174317131) (lf 58829174317131)) (lf 2056419) (lf 1008911878976176192)) (node (node (lf 401447) (lf 14227947604) (lf 401447) (lf 401447)) (node (lf 1008921229322190992) (lf 8560081958509419560968) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211529) (lf 8486313007608072929308))) (node (node (node (lf 319495) (lf 9150404814656219037748) (lf 319495) (lf 319495)) (node (lf 4094074917) (lf 137999045009434) (lf 4094074917) (lf 4094074917)) (node (lf 1843297) (lf 8560289131788860375062) (lf 1843297) (lf 1843297)) (lf 3490145)) (node (node (lf 5570256915) (lf 9150449851752004452406) (lf 5570256915) (lf 5570256915)) (node (lf 12886466742) (lf 1130525562327777302) (lf 12886466742) (lf 12886466742)) (node (lf 131957301805228) (lf 8781560015069509140550) (lf 131957301805228) (lf 131957301805228)) (lf 1035922481624170540)) (node (node (lf 6375596059) (lf 117653784674362) (lf 6375596059) (lf 6375596059)) (node (lf 44535388921869) (lf 1130531063107223622) (lf 44535388921869) (lf 44535388921869)) (lf 8121147479) (lf 16107266160)) (node (node (lf 1400875) (lf 126458870415456) (lf 1400875) (lf 1400875)) (node (lf 12544308436063486623764) (lf 6051198665889813790732) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3211543) (lf 1080949679992553500))) (node (node (node (lf 1400971) (lf 864790091615698996) (lf 1400971) (lf 1400971)) (node (lf 93696104730988573316399126) (lf 1130494775062216712) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 13134604253569890156580) (lf 8781623041275036631066) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3441009)) (node (node (lf 14295670933) (lf 9150503894947532996662) (lf 14295670933) (lf 14295670933)) (node (lf 13356277955) (lf 1130534358689366042) (lf 13356277955) (lf 13356277955)) (lf 16040902862) (lf 12214919222)) (node (node (lf 11208532131) (lf 117660629778496) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 6124949611188743929864) (lf 5436465227) (lf 5436465227)) (lf 136905775456473) (lf 1035945571368353878)) (node (node (lf 26941055082509) (lf 1008918473428697164) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 7010456379322219577356) (lf 119311441649815) (lf 119311441649815)) (lf 3326251) (lf 9150539909450900865052))))))
set_option maxRecDepth 524288 in
private def p25338 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16226f3c04f0131379608d8a809bc71a742fc4de1872a02c26efc11b151137761d08dba9bb7173434d85c49bb3014404e4dd780f6011404c4dd589ca25c2407ca4312e604c44074dd38b1a011402381589aeb0e4c6ba4dd187160e3c5ac4dcf8c5e16ce05385b30bad37362e880a69b97029c19185d11b931a343144dc7966615ec5974dc580be018458c4dc382ea07ca6e0c2f7064535d603d8d749b7f0bdc1fa83289b7b356c01381f29b77101422e4db982362b4a6cdc38b071e181659d8d2d1671169e6968b5c8347068c6c78d771af6169c5928aa1044201cc05b82e305ca09bc1428ad10b6218146dc85ab1b3536e602e8db08c0b0e141c88b2d06c62cc22d8c0d501b6356c57545a78b4e35ec0d18d8f00ce0b8c172826f050a181454c85b103ee2a746d081d714e936860648abc8b630174173822700ee36842d88aad01a2075c53a81cb153a36ce0248d0e8b6302fc1c285b0846f08dc0534da182b616ac54d46058c0a35c60338dad039603245668abd809201ba302c1fb05ce01dc033805d157a056c0eb8d7101a203243028385151535c605b81fb044e01dc6b880b10db61b5409881670d7535c606d815b00ba0df46d84abd80ce16ac0eb8da114f62b9406480491b65169e6bd81a300ce2a8c17182e504de0a142d38ad300ba089c03b8363167a02e41c285ab15da368c2efc0db1b61169e569822700ee2d041c885a715da16ae0b38d808b4f058c02e80db0bbe17842d385ab0292174455e80a7016a048454145df82c635c22d3c5df0bc2169c2d585eb0ba204e40538433016602e459d8b3d01020e4c0584db19b62029a6dbc06700dd36d62f0868d0ba136c62e98da59a5204122d7c1d703b22a420d1c0c31b2605fc027807b1b32019c6bd82e305ca02c4173826f050a0df40a981a303ea369c0d784831b6236cc6d28b2515a6089c02e80db1b6a12740378b39150604142f085e30b5616bc2e8862b014e02f459e832307260bdc59d4db5968607740378a829b4b0df4033853f0a6e3694252839500de36b402e81d70c093696033849d00de36b40eb805d06fa150429b8a87150218141c983971a322a242088a8f09a60fd451246058442369454585b1814e140c11bc5d5046e16c43024db395da075c0378a7a9b63368c0378dad02b636be0eb8a7a9b5b075c53c4dab9b522bec0b18aca9b53056c0af8ade9b4f01d403b8aea9b4b02fc05d8a8a834705fc02785430a6235a413481a29b472bb40ad8ad29b372bac0ad8ad09ad301ec0ab8d689b27364c0228d9a9b43072c5764d9f814e35ae6b585bc9b3b0fd40864d9b9b362c140eb8a7c9b37072c0e88a829b27162c03d8d990426030c04c816705c5362e03380b09af7162c6bd8d9300f6362c6cb8d85042636660c181f29b2f362c58881b9164536560d6826f0209362e6c98d7b041a2d146c581d71525054e0a98d809b17364c02780631b1601ba6c9cd7b1b2336146c7c58b1b1b085410c8d8980fe36226c5cd7b0b1602a417182390186085410c8d89830207ca686cb7906fe35ca1b3c35b1a5a0d9c1b28b6116ae2dc4030838105e6168c5bc839d08b2117422f83ed1a19361e34d86248b470e04030815f014e17342e885a30b5618d431483ad08960c826c2c2ed05c5360e022806e9b0301f40a04d7f8a8614dc03280671afb0a341724d7b85c635ec0ce8b1103960bb45a24d7b8a8614dc298826704d2014c0cf817f16460b9414681c5022e2a4a6bcc6af0d0935de03f81ee9aeb0d941aa4d7386c62dc2690c0811a4135c602e81049adf16c42fb4d6d82d211620d2c36316f106760ce80150349039603e80e5028935ae34d85cc9ad3013404c4d67871a0e246b2cb611a5a2daa6b1c0671ac305fc0d6468180ce05fc0d745b78b6e1a026afc55d0b3e33ce679857c9abb012c6804d5b80fa05126acc3a108b9355e2bb811104ae0a2a6aac185030e152a6a9c42b0d1116e62dc86989aa3155c2c94d4f82220a320a5c131029535362ae85a09a9715f42a685b50d21350607b86a18ab21a822ddc5bb0d3f1a7c2c446a184a209a2232c58908ca35043504d498ae21a226a3c4630cb616d62da86a10b11350e6a184629a8b159c2d04d438c7a3506351865a9a7f155c1e8841f088603e41f24d3d8ade1094344c5550b051936344852c8c7f1a5431f45ef8c9a1abc2f74d3b81a202c269cc555098615b42c04d378d5e193269ac0cf0481191635786449a6717c4303c6950c0d34c611f80b09a5f167428286ad0d5e19ea1e2c6930d2a19721dec3bd01560f12696c08107360c0c1ac4d2b8ab2099a694c6770bc5349e05680af005912062a784811a4b162433386950d49348e034839b066134861ce83589a3f10fc1bb4d1d8ada161268dc37f076134661b18d069a2f10fc1bd4d1589ba164a2c3c5550b0d344e0318d11819601ba687c06300dd343619083ad1a171894684c69b0c69103e079819700591026207853b0811341e5448433151d0d4e040830106a534161ca8d0380d20bfc1994d0180c60334037436388d20e5c22c435386c60e4c1a94cff872a0cc267ec34319f710dc2c4864d19f31abc34f4cf78d22199635186648c0308042c486010d061a9a67ac43f0b2533ce3478cf18d5e1ab209fc0e9027d0f561e983d5005933be2258ced879e10da675c8e5083223a22bec54d0af9) (q (ReplayFast.packedGroup 6 0x40364eab964e089c5a84e939d260d62754c3f5020d1c566d38ea9027a036c38a4ea99c8a0ac474a4ea79d2a2cd2752c35b06a93a8e1ad83ac85bb06cc120826f05ce0b72727c05b014e174c33b861b0ba21a3431485cf0d3a17e41798323090606bc0d9817504de079c72782dc9d4300540d74e9f82fa05ec3424e9d83363a6e5808afe9d33134c1a64e978b362daa74ac59b166139661128e589d271744346862905e200ac02d8d670645396e72d8af29d230fb4747c0db020d3a361ac8b2a9c73016c1fa8e39020d3a2e16686849d130894158800b001a04f41a381ec9d0f166c5a04e859a5a2d9a2cac59505661a12741c3f51c0537466e88b61070e2daa740c28b035939fe2e680a69cfb35d45a44e7b9cc2087c5934e799686125c59c4e779a5a2d1a73ace75045608b458b4e75964608a45a845a78b4e2d9a739c59b164d39be15582b30b2a39ba738c4d312c939be17d82fd0d091a8e2698b268d0f1a8c343852c9cdb05e415881f503cd39ae28a82469ca70b4c72948d791ae0b5c49c4e6985620b72733c3ed08be115a732cb3503e22c42106c20d15d9398e02d806c9cc3089410d8b369cbf128427f4e5d89a62d9a0aac03100662a7c0aa8ab89cb700dc0364e59845a2cd272bc2751691395613a8b269acf120c0d743918722359a729c2d1119139462cd8b349c9f0b9c0fa82409c9b2cdc13d8ad29c97389c49d45d58baa079c2fec6570bf9392628684f6960b2c146c48b249c8b391457f41f1830207c2723c629064139161588b348c471a343114e438c3a18ba720c50d048d082603d820903dd38fe6ed80a69c77029c1d98d090b99382659282b1166d36be03f8d9883e301fc10381f09b4338242e44d9381b604126c8c3cf089610e20cdc1411156066c07285430a6e054c6c8828a956f13cc29f85370b162ada0cdc19b03a222ac07281410a8614dc1458d8503ae2c120cdc8ab00fa14c42a18d931b5e36840cd4daf804e356a6c9c07d0026051255bc4a5072a145a308c6a30c2122ae6c98aed11562adc0908dae9b2736146c94e398bc619dc31583269c6718a41914d938282150c29b828b1156045455b48b18a8614dc14445cb8c3a172a106cae5018a083412048ab828222ac14f82a31b2622c26f3c07b018a08346f34d938a8614dc093811d14f60a2c0eb8d6b9b0a2bb2458c0eb0b1a14c429b854107ca160c50e89ab01da059c40848ab81d6150c2988269112116ce2d9863a8e2f14c42a182688e2b2b7c2cd8ae28283050471982d711551c4e29b85410822047420341418e2a38cc4558e271c561c4c38b891d0e320b6416d88b102ce05c40a08925156e11340198afb08b20d8c1be8af9017a24260538d6b00d922c645888ab0e32389c7158d9314f522c638c87151156389c715858d0a62150c2a08167024e1f340a0826907ca2adc42e80ed12111c5670588ab024229ec7198715038a0744458471585ae1c52458c8b115c938ce7198e3b1596045471c4e3d8a1e13ea71dc7310282054471cc5310a8638e413488709c730a544664e33919a09d445545b98b721902455c2e511561c6471988db1b262bc2455c5310a860b94578807d1b4222aa71bcd850a62150c7058d5b02a609a401380131b1e066a458cd6115cd22ae2988537053a0a5445888bf0b06109421688ab116e0f3c2288e231c6b10e4358864f8d46193a719c2e705c214c429b82a5053224c448e8583084a10b4489845708a22d32349c6950d2538c62ea80a69c5f2bc40728ad49c53192c33086b68c7b1a8c31e4e2785ce38a47134e2d8a0625d2715c93b1c530b5c16888da9c4f0b4c4664e258b160edc28d4e238aca113c2d04e2196920e2c5a84e1f80fa07ba6d0c26901c205126c9c1670281055603e81549aef01f40188033154e2b040aac0e102aa050a6b4c24f05ae0ada307c0c31ad116ee2dd860e99f30e6428584fa8d5b1abc3568d4c96032bac2698af6846f08bc11b81a31afe06fc0e581d71602368453f42378a8614dc1728237051a06fc0eb8cf89ae306fc58d4d07837e2b9a5afcd0714f521160df8b20846f0b946bf8d77059e0a1442284f709fe06bc280837d07320e94013817f1ab6369c6d582e5050a08bc17182e71ae2364c02e81cb16062a74586821b017208da422c4a1093235c41178e1d1c3616bc2a08537082214c42c084e11c3e0e645af884b08a221125afce1b03b216345af8b6f1abe0fd4209846108da210a70fc0c90b1613ec058851f0022340270ec58b06c60e9428f84fa9c3707645bb4e19873202c270bc21b043a2c4a6cec3a508b116c602e8b31165216c40b18d9c9c2b07345804e0b81c2356a6d2c4f709fe14041be823689df369402f85d30bea029c27781a89bf7382c6fd8aa09c272cac6968b289c2305e424781a89c1f04145684e0d817602dc53a4e0b83fe07ec5814e098d1a1702703c4d3163538161c5838f163634b458c4e0380ba029c6da810c9c030fb41fa845d164137fe05f80a69bfb09dc4954365810234b41aa8aa906ca2d6a6fdc1f7153935f62a185371af937e658d848f16b137de34e85c69beb2b9c57b848f1a5a2bd267cc11b14fd1a16296858919f21a126f8cdf10b4137ce2a68d4d1be3162467c86ac9bdf33c43314ded96b637745b64deb955237745584d7988fa14b46bc86629bd3349423e46a58d4a) (ReplayFast.packedGroup 6 0xb3c73a8dd90722057c03a805b014e173434d85c50b360d9a76fc03101192c4654f81bb15390d9e0408075166a07bc0f981f5005606041ab8b1106b60d9c01a808d15653b6e05d8eee9bb300642198b6b1dbe2cac113839102be01d402d8dd9014e02ec59d8d851db5376600c843302be016c2e8868d0bc23a5c6ec8b489dbf10cc76f4edb8b362d226ecc2e504de071476d8b1a83c709cc58d401983c600640408d2d073e0d541ac8b5d06b60bc46ec8b6d1dcb02041cf8359003e3be26ecc381017a13ec27f850109060ebc6858e32803300641cc81e309f6143c2858b4103b62dda00cc1e316da00646ec8b311dca05747808da89dd72d040e08b209dcb13fc24181e316ce3bb45a682e51dca3bac6e0c37f00b63702776c4ff09060dfc05e807500b6089405385cf0ba21a7434685eb0bf218a47448e331dd72d7472f8497164207245bb4e3380b60c8a6ecc1e31df500660f18b6716da02b405583a316ba38cc5a682e51dd22cc400c8eff1b51006617281e316ce0bdc1bf80bd003201d402d8ee50646120c27b85011bb2086c5a0850d1dcf07745bb4dd986fe029c2e685cf0d361a7431a85f91bb13b961378b6706fe02f403a805b0c5218ac34686770ba2178c053822316423b6e1428d931d7138ce0f183a316ba0bdc05580ad06fe02f400c807500b605747748b31044a029c2e685cf0ba21a6c34e868d0c6a17e43148323090613dc2808dd9875e0d6c1a1835d06be07ac5aa8ab103ea37626b3c0bb016a2a8a2d4c05b1c65168e31a83ae83c710cc6b3858d0b16168c0f180810b51078e2d184ff09f6078c2198b491b0a162c28f8b3b09323a360e08b1a8b47078c2d1843302be01d41be83a3073e2d645a48eed16c60b9475c80bd04de036c1fa8e0304363bba2d1c4330b163a3427d84ff1db602041aa8ef306b20d6c5968b271c26007c17882e31a62168c28f8b250932385a76dcb4916560b8c03f8d9903de2c6c11d8ead83822cea746c0ad073e38e676d8b2a83c710cc0f18d67873213ec09a8091873213ec287850b01211fce03f81f3003a1fca0f1c58d0b16078c040839f0b530d541ac801f1dc9078e6b382250b5210cc0af801900ea016c75c8b6301b602f41c180a70b9a173c2e8869b0d3a1a3431a85eb0bf218a42f9813703c613ec27f850109062c345ac8e5f163609ec0bc81a883c72d8c1c180bd015a02bc05583a316b20dc40f181e69acf10cc7708eeb01020e7c00f83588b5310cc00c858b00ca16a41cc84fb0a1e1fcc6b38b2b16760344058807b155608540fd86d49acf020477b83548fe7162c03f81ef03e602c40c08ef48b53019400c858d0b163bac1128ee70866057c03a805b16c602f41c180a70b9a174434d868d0c6a18a43f984fb09fe14042418b0d16b2397c24b85a8961b0e0c05e805b0766112c19347f380ea10cc5b180bd02be016c1c180a70ba21a3431485cf0d3a17e42f585cd0d3618d42de8065015a02ac1d18b5906e2079c0f18001026d0dc602d8175001a05e41918d671635078e0a3858d0b1607d40f18099013e01441b841e396c60e0c5558087089a0eb200cc0191dfa2d346c281d71681006600c839909f63a3409ac08106aa0d641dd8093803e02c2048cb3b03b62da200cc58b1d1a02041cf83550b1a0d64180837b05e2005c00f802b06b63bcc69680190866078c09a813309fe02c42418093018a02440cf8e391e061fcc5868b4b1d5a2cf2781ceaf16122ce4756c1f7046d38e67098ad1071a38e2746c01908662d246c281d71675006621982b11d5a007400c801f015e07cc74641e383c63bf4780cb4d05ca3bfe14281c516413bf61588b311df701fc774cd9903e62c840c081bb161d078e03284331d5a078c75782e5050a3bec77e8cf91a5a16a65b481c91635078e0328ead086604d4098813300ea016c18f838d1dd23bec1d483991dfa39f45a480b5006202041aa835906b60bc404585c90b8e1a3434e85a90b9e003c0f180a69dfb0e6429f853719f20b9427f828509553bee0328ead0b1610cc7768081073e0d542c6835906020dec0328ee28fe704c42d181e50fe53bb65a482e5050a3bc2774c0651dda3ba277cc08106aa13ec77bc3bb01613ba60328ee89de3071458d4eef9b0a2cea756c43305623bbc756807f1b3207cc0c08ef31de13bd606382189de701fc0f9802b073e0d62778ced916353bbe1588433063e3bac776c0d107323b74595808101613bae2198ee98b1a162c7708ee781020e7c1aa83591dcb0c041bd8ee3818602c2770cb2b1dbf01fc76dcd991db53b761cc853f0a6e01fc6cc84fb09fe142c25545a380ea02f42d14edb83e62c6c0c08ed983762c2a76bc3ed020d3b566d78ebe9da713ec72f8b390a1e2d6a768cb7907ea2b8a767cab11aea2db2766cab31aea2dc275dcebb16d539f65a68b4b154e10cc73e4ecb96622a8459684331aea2caa764cb250a1e2cb2763c2b102793b16001806c9d872b5456c8ec19d123a6272ec59b1cb93afe7538b269d7b175c0534ebb8b362d9a74fc2b109a610cc21a81eb03da29c42cb82cd1d3d3ae656f843315b13ade5b0859b16b93ad6571838b15b13ac66d78b291cbe3ac2759ceb3044a089c5a38e5f16a13ace6d78b271652397c72c4eb19c260e2c59a4eab9cb23aaa757cb47169a34b42198b489d5b384c2198b308003))) (q (ReplayFast.packedGroup 6 0x18d431485e11dc636bc5958f15165237741d08e9115a13c5617b8f151e2f016c7874f1585ee36bc02d8397165a3c366e0832107da115c22f84e707653b8e776822d02ba0064767812f1e1a00640ae822d00ea016c05385d10d1a17847718f1380b62c646ee83a1159e3a46748845c9e23016c726810b15a53b8e03f858b03de07cc00e818104323c0c1d08ee29e1b08b40ae8f0b9e163ab67568b1a9e1701d47858f0d16293c3e22e83ed06413c3603f81f303023852785c2f700b6029c2e8868d0c52123c6e0832907da11741cb813583822cf2097c07f00ea016c053801903e208240f781f303ea00740ba812f1e1204d45ac4f0987422a7606780b0826b173c34e85a50b9a1a6c2e2807500b62c245548035026904be03a805b014e173c34e85a50b9a1a6c2e28a9d006a06ec58d8a9f05ee04ba54ec5cf0d3a16942e6869b0b8a01d402d8b0b153a0bdc018812f825e0222767c22d00ea057402d80a70ba21a343148b2b16263c245948ddd07423b3c5684f0980b60bdc24783291b820fb4596839708b93bb600c8dd9166a01fc6cc8b231cca3bb2767c45d01b609ec1f68e029ccb2cd403f8d99164606ec7324dd982ba01d402d83a508b2117c7678daf1cbe13ec5948f010a02376431286290d361a3431a85d10766029c10f8ec89d9f0e945878ef51d9e3c0474f8f07962607045924f019df62d64594837f1dba2d6a77dc31f070e0e045958edd16c53bd610f822916293b3e587815d00ea016c05385d10d1a18a46ec8f051d970e9422e83ed02ba01d46ee8e9f16260d045684e9f8b1613ec27f84970fe6147a6ecc3a508ba0fb402d8ee105ee0c82587c3a508ba0fb40ae80750a7e14dc11784fb09fe143425580691bba033c058807f16562c4c7648ad104520dfc1a0c0db012f09ec70140198032025c1a08dd9149a2d346c28b4103462112526cb0f00ea05741588a4c961f02d405e8ece949b2de41138d2d16ba0e3c040805b014e17342e8869b0d1a17142de86291d3e3b2c5a08b0f16aa2db46ba8393149a2ac25aac58b0752140c28d84eb12e92c3e02d80a70ba21a3431485cf0d3a17e419181cd001a0bcc58781e716aa05fc02b81f5033d3b2e6968b7916ba0e3c113805b014e173434d85bd0ba21a343148e9f00ce173c34e85f90c6a20345b68ecb1c66120c0d7817509d607b2765c22701020bc4006835703da0d6c27283ae9d3f2de45ae838f00b62c842478e7d9d8a0c8a6ecc09706822cc40408ee88683006404b8b7916ce0d0405d80b516822ac46c28b4d04122cc4588c4d30562253a2efcb2116f214fc29b8b5d0b5312bc1d8c48f12e10d0600c809716f22d9c1c580750256016c1a08b4d1df62cc411383b116420b9413782851b56177c75c43b1812e36141d843418032025c5bc838b00ea016c0ae822d014e173c34e85eb0bf20d046d78b3109a60ac474f81ed001204da1a0c019012e2de41c5807502ba016c11680a70b9e1a742fc8b2106822cc426982b102f207b21a0c097164200645bc838b00ea057402d822d014e0d041d8c1c116810d9e2678684868301fc2e7869d0b4a173434d85c5012e01d402d820903de07cc55881f502ea00c409acedf01120d04097c12f001d025e00c8dd9012e04d42d48367016a02f41d88e7c86cf025c00c8dd9026a16a45a8822701020e440af807500b6029c2e685d10d361a342e286350c523b2c0d18b371d5e0d9c5a58b111cf929360fd8a4c9d9700641c8807502be025c6ec81350b522d44113805b014e174434685e10c52173434d8635101a3c045a582e504de0a146c98ada901f020402d8ea309c6203a751c08100b63a8a407c3b3075e112c1ad832105e20d5a2d4c15f00ea16a4112880f0b363b2a751ce33064e0bc42258ea306ad3b2e1c8822500b6029c2e8868d0c52173434d86350b8a34b45b08b4506ce02047668b71162307ec1c98a4d9d4a3b7a407c59b101a0e4402d80a70ba21a3431485cd0d3618d46968b6106ce2dc22d4c0b5017a166c76641359bb2203c09a80bb016a02f473e8d851de904d604b8019101e2d441138dd91a5a0e440af807500b6029c2e685d10d361a3431a8ecb1e0a17cc3148081089a0d9c5888393026a0d541ac801f05e202c42d483b909d6139c5264f0596323c0e0e08b389d9700641c8807502be025c4078b51044e016c05385d10d1a17cc31485cd0d3618d46ec8d2d101a3b2c780cd2d06ce3bfe6c28b469d972c445ad480d81022032588c22700b62c745a58179091e0b9413781a8901f00646ec809702be01d42cd880e826b0e4c09a437b860203141bd480f901e02d405e8ecc901f08941c8805b014e17342e8869b0d1a18d43148eef1a5a2d84040839106ce2dc4406c39301a6024e049835886cf016c0408451089a0c841d682f106b60d5a04bc01906ce025c6d78b27076336140d140979dee00641b38b511bb23b2c04b8e75044208ac6c28b14812f02040f9802b06ae0d6c1ac8393030207bc0fa85371a5a14fc257839102be01d402d858b014e173434d85c50c6a3b7c5888209012e146c226880d101e0ec458e848f16b5203627284e71baa04c44064b519af62d4277bc1c516253bd66b38d7516793bbe5918eed83822d121b3cdd900323b2c1b38daf1ca13b2e04080b3017602d405e8ecb03e600740588393167a082455643678032) (q (ReplayFast.packedGroup 6 0xe945a8812f044e016c09980a70ba21a3431485cd0d3618d417b8f0c825f00641d2800d025e25cc6d781a3164d25ce00c83a5072e162c097851b001a2d441ce83a106fa14fc29b84af1e0e2534099895712b3123c5aa8b1492af37544b9494d9e160d96110822b162904be006812f1b5e2532097c00d00320e945a8839d07420e5c056853f0a6e12bc097895706ca346c0068d85154d0d962c6858b01060d7c1bb836492af2cac6fc8b4903de3754171823b12e50d964ac84eb12ad04be006801906fa01d4099813106ca007c0978d1b841225366c28b26825f003400c83a516a20e741be8aa1025e2a7a1b2c00d00320e945a8839d06fa2cac58d812f845604ba00fc03105ee0d7c04585c90b8e1a3434e86290c6e399a006c019001a02cc05d80b5017a33ec58882b11a3601ec00f833d1b160d941b1894c9d2309ec26988cc929b0cf416784490a8614dc5ad8b631bda298458e8069052209ec0be88cd09a62dc219ec39707422d6a00fc019001a02d405e8d1b00f602ec67d8b11056202cc29f8537063e0cf46c585a9003e3b342578d75163a123c4a6433d80320e7419e4d1b86c62ab200fc31f0b520d8c5b18b7109a6007a67dc36316792c461b18a6d955a08245964a5d966a082455945a98a7e14dc791433d801a02f405a80bb00320e5c7768b63167a2ab41048b1116590316269894e803f0c7c29f85370b522c72006c019001a0cec696839d08b2031419e801f0142298c49dc58b07520e143978d64803f020400c839d06b234b400f8b19127605f4781493b9a5a0cec6b2838514c50cf60628019001a0e7422c858b071e0e0419e83b901423b94397cf2909f50ee6040839d06b2007c0be8363026b04d458e433d9ae60062062c019001a0e7422c845f08ba0fb4040835906020bc41aa835b1a5a3b8c112815d00ea016c05385cd0ba21a6c34685c50c6a18a478d8b53006e028459c83ad06ca07ec04640a181020d64180801f06aa162c40680b1018a345a006cee30562057400c807500b600341be845d07da028419e8b5900d2377456c80db020e178c33b85fb0772397c5b583851e310ee656c837d044a0b3c2a1853716360a440bc827b03da1bec27681c116d605f459d433d80323b8c00680a106fa1164158838b06fe0cf41a289590e5e1cc449d8a5d16e20ee40584a5d9da608bc52e493b86fa116416785430a6e298c6ee82911c4e05c449d4a6386c62d6a52ec58b09f613fc1db8b5b092e147a0bec53f0a6e13ec27f8f091e41028618f8387070237440488b62801b3b8c112815d003201d402d80a70b9e174434e868d0bd617e431885e1001a05f40508b591bba0e847488ad882fb0034771822500ea057402d80a70ba21a342f085cd0d3618d400c817b08ba0fb41b884f51e2605f41a08b591bba2b6227ac45908be13fc27a8941893238721b8c17b08ba0fb402d8e8f06e113d61178ed309f614041d9417d803205ec22c845f08ba0fb4771822500ea057402d80a70ba21a342f085cf0d3a17e42e6869b0c6a0ac42248f1302f207b41a1834106e205f452e84f50a02346c53083b7128129866f68ada94bb07040e48e7886e32d846ee8ae28683057403a834082fb05ec02d80a70b9a1a6c31a82cf0a8614dc0be81f916c201a46ee8f0905222b8c13d86fa83f313ec287850d03922dba0bec17b08b2117c1d6417b87420e945b0400d9dc6089403a815d00b6029c2e8868d0c52173c34e86310bf217ac158801908923c3c0508a6d02f611741f683210bf217ac03a800b001a0be409b81e7059a33ea0bdcee3044a01d40ae805b014e173c34e85eb0bf218c478780a114da298c03384e10ba21a3431485cd0d3618d4158801908920e5c5b1837103da079c0fa817b16762d540fc850306460ebc17c8cfc82f702ac033807502ba016c05385d30cee186c2e8868d0c52173434d85bd02ee38cc24182dc82ef016c76240a1856208940ae8075086a3a24269834b03da1cc40f5835b001205dc0be817b03ea165c09b8147059a021c3428a5d14c2013c0504a639e1e3b8c112807502ba016c05385cf0d3a17e42f58ef109c214dc18f853f095e0ac4112815d00ea10d426981ed12e207ac004817902fa05ec246813714c63a2a787c0190b163c9478f8f0f16d60e9427d80911e5313fc24c851e9e3f3c9478f8eac9e4b3b8c112807502ba016c05385cd0d3618d400c8f251e1e2dac1d284fb012211642808b631e4f117c1d94f0f80ce3b8c112807502ba016c05385d10d1a18a42e7869d0bf217ac2e6869b0c6a0ac400c8e891e1e3704733832109060d6c1a1835f07da3a8439881eb08ba07d405583a5013a2aca792c31f003214fc29b8f1f16d60e94791c4fb09fe3c8628684aa9e3f3b8c112807502ba016c05385d10d1a18a42e7869d0bf217ac2e6869b0c6a0ac400c8e891e1e016c733832106860fb40f6845d02f20e945914f0f80b63c3c776c397074a2dc2733c05b0642399c1d64ee382ba006403a8ee301020e741ac802b1dda07cc78ec33b1c260e3c1c08b351dca2cb2776c39d01020d6401581f31dd93c6e02d83209ddb0e7422c845f01020d64178835506b60cec02d8e131e2e1894314869b0d1a18d42e883ad014e2cb47728e589dc700647768ee3070a0e2c78cc36316c53b8e776822d02ba006403a805b014e17342e8869b0d1a) (ReplayFast.packedGroup 6 0x370476c40038006071458b423d87060dfc2d340038006368c00685a909f601a404981c515722c4a049c07f03de08f405840038126003403a805b015a0df45668b4d14d22d1c0af8d2d07462d2473a8b51014e17342e7869b0d3a17142f586311baa000c00582fb05fa04f409c82c11cda16545934e6d841207bc55381f506be02326eace9906922c9c1af8209154d2b36049805b001a2b346d1c1c516ed2c262e7869d0bf217ac0ae80751aca39947448b0896ef2c845a9c59b16452c262e7869d0c6217ac0ae837d015602b400680751aca39941a482b106b60d741af813b16ae2acc0a3805101352b360ae837d015a01d41cf83a316b22c6411480a70b9a173c34d869d0b8a17ac2fc86310e2a0d240018e89165208240f78aa903ea023238ac229015602b403a835b06ba0d7c5a98aa9041201445948e6d01390d460ae80751d122ca40dd81f11611024e006807500b614fc29b831f07020d442d48e75095e024c5a68b1716a2057c24780a7148217342e884e50d361a3431a86290766113c3174093863e0d442d48e75070201d402d815d014e033c38a808101251c562e8868d0c52173c34e8631063e0e0400680750e2a38cc5668df9091e0d2458fce9906be2b865898209153d2b360068e6515730ac44a3471585ee3aea317c31f06420c9c17882f71dfe37e45b5435187020c7c006807500b614fc29b8351169a2c5c0af862f16a239d4257848f014e29042e685d109ca1a6c34686350c520ecc22783268c5f0e04006807500b60e7c5a482f70c5e3704241848909ee14345a7462f8c4e18a434e868d0c6217441a480a706be088c2e5caa704122c9a1a8c38100ea016c0ae83511cea029c2e685d10d361a342de86290b9618bc08a806d000600cc7198ac9091e2ae2317c07502ba016c05385cf0d3a17ac056800d02561c5477481f107ea2b340dd8ace8b97174434686290b9a1a6c2de838100b637521a8c15d070201d402d83510b96029c1148b2107ea0fbc567811d163d172e1a8839f070200342e685cf0ba21a6c34e868d0c6a17ac31480191c66120c27b85010766251c2278efc86a30e7c0ae80ad070201d402d8221014e08941148ee116260bdc10481ef06422a7c0fa862f06be172c76f422180b6173c2e8869d0d1a17ac3148019064104be097848916420fd4567412f96ee0fd4570401982ba003403a800b05ee04f41588ee0801b0064006812f017602f42eb8d8519f504be00c812f06a208846d18941034508861108019001a12321a8c351003204bc22e85430a6e353c17243519e1613841a8800d168e3c646968e209e1708841a88019025e00345a8848d06c639e26d1c019001a175c110c351003204bc22c845d001a368c7858b51070a3c7c0d18b3704423c5a78fcd85001a04bc00c845d08b20d446d18f0b16a20e147598f169e1714dc2a08e5f168e0b941428e3b884610326d1c351003204bc22c845f08ba0fb40068f0b16a20e1478c8d8506ca3c146ee8da31c76056c0e08ace9c77140c1c2807500b638ea78dc6350765368e03a812b162a368c56980db04ee380a78cce751e2f0d4400c812f08ba0fb4006807500b63c3e5a38ddd15aa036c0ad8f0d814e36d40834f0b80320034097874907520d4473cc58b09f613fc24bc51f0962125c7668e7896ab2c5c4acc1c1166d1d261d4858d0b1616a40348d2d1e1201ec6c28aa706ee2d24274c35f0e910d4600c812f001a13a41a8895916aa068c2eb4dd580da000c1904b55803225064a084fe92b30d44274812f001a006403a805b12b22d441c78ee306ca18a434685d1014e04cc1b18537063e14fc257858b163a146c247895692b304bc2748351063e14fc29b84fb09fe12ac28581348c770bc417b8eff16c5175e1b18b4a86a313a400c812f08b2117c22e83ed001a01d402d838106a236bc7818b5103462c9c59b82270a060ecc31c863b0d1a187431485d7064e029c0998b5486a30e042748019025e116422f845d07da003403a805b1e162d441b289590266029c762835092b314dc18f853f095e25646ea4f0b80b63c0a274c019001a13a42464d1b850a0b92274c019025e1164050800d1a36003402d812f003211741f6845908be3c0c5a8838100ea0bdc19086250c521a6c34686350ba20ecc1d6834309d2029c099894e9e070e0427d84ff0a02342e2418d0a891b0d8c2464ee3871e0c7c22e83ed00b63b8c17882f71dfe37e41934eff81020d626bfcd7f01613b8e1c78f169bab0e3c6ea8d0b864e25ce68583b286a30e3c18f85cd0ba21a6c34686350c520eb4190832706b60bc41a88df8825f003400c83a1074a04bc5a389731672068c766c1c1163125ce006801907423bfc097c00d00320e941cb812f169625cc59e81a312eb070458e4973801a00641cb812f091b36145a5412f801a00641d28b51073a0e5c1be844900ea016c2c5812f044e25cc28d8ecd03462d245348b3709a6140c4ba81330556029c2e8868d0c5237042468df09d9b00641d283970b1625cc28d800d16a204bc113839d07420df403a805b0a7e14dc2578ead09a63b14053813312ae139c4ba4ec58ba21a3431485cd0d3618d402d82f71b820c8424783ed162a115c2818f2692e7003400c839d1a3625cc0068019074a2d44062812e92e700641ce800d12e6346e6c28b4892e70df403a800d0032)))) (q (q (ReplayFast.packedGroup 6 0x36bc006807500b6293422e845907da02841908a6b00163b1a526c00d00ea2de45988a4d100e2d9a6e1c0031b5e37546e18b4c9bab016c22e845907da117c7814dc3801a2ae655c8b3096130b740018daf00ce003403a805b16123aac05385cf0d3a18c46b98b2716a2201c5a480811d2535ce16e80031b5e019c006812b019e02c4393859b1c892c2616e83a90006019c006858d0b162c2406780b100f60204553837716921d961af87649613000c16e84ff0906019c006807500b6033c05880810e4e006416c80a685bb361416e480785ee3a623c4c32100160bdc0868ad88b8325841a4c44f12bd0b7616e834902ba143c1d08b4686930b740018daf06923aac006807500b6029c2e7869d0c6217045348b27168e2d4469683a116922d34319c4d31baa39bc4b245c1800636bc1a48eab00ea016c05382dd075200342c58b090b361704158896509a61394275896712c6145c24e8b5d073a2d622e0cb3107422ca216ec349000636bc006807500b60b740ae850f164e2d441ce8b4905ee134c6ea89650c6604b4346801f100e170455381571582186e019806c85bb000c6d783491d56003403a805b014e1e242e7869d0c620b745a68b51073a2d2417b8dd485bb000c6d783491d5601d402d80a70ba619dc30d85d10d1a18a42e7869d0bf217ac3c480ab00ce003459982b1027a002c0048e3303ce120c0fa82dc966736bc598839d14d7174434686290b9a1a6c31a8daf1cca3c5459547898692000c03380750f1229ac24181af02fe07445834a6b80b6268e05385d10d1a18a42e6869b0b7a39f23c4c00d15721a8e2cd8e648693000c6d7800d00ea016c1d2839f0746143c1a48b4714d62ca45ae8b590c5f0ac41128965014e13542cc85cf0d3a17ac2fc813b027a002406f80dd1d16079a287c15d02be2d321a4c07500b60d2405380030a1e089435184f70a1a18ba351c225093218be0ee8b4e8a1f000c6d7862f09ee1434287462f9b5e1264287c1dd16650d261cf83a50b9a006434d84830c6a13dc280850d07663b9c1cf81f98ba21a34314805b03f22d2417b8323889e0c820fcc44f044100662e8868d0c52173c34e85eb1b8238cc00c8b4880073614006800303f22d2c069832306fa38f471083491ced0c8e00181f90646175c5a64323800607e45a580d3001a057c1918e3d16a20d245a380691a5a122e5a480b1070701fc351878a86932d4458b853f0a6e0c7c24784af0f0e1e240584323800607e45a58b1700ea016c1c9839507322d245a38e7516a20bdc2478dca83f3000c00685430a6e07e41be832307060d245318d2d1bba0a4475a8d731c0a09ec276891c86930c7c1c78dd1101a2dc2191c32307222de41c7838b1d0a3ada191c37d0b5213ec696850f16da0e245b141f982ba000c006807500b607e419183831cea029c2e8868d0c5217841a48ee31e2607e4001832302ba01d402d800d070639d405385d10d1a18a42f083491dc611741f6844906820d8c530434988ba0fb402d862f06e10c8e006853f0a6e02b41cb83a1074a0e74776833d163a2d8c257848f1482258c26982d109ca3b3c4d18a43047607ba0fcc003064607e45bb815d00ea016c001832303f239d4053800d09160c7c6968349163e0ac472e8964963f01a4566c59b16da2cc40698acc8693057403a805b014e173c34e86310bf217ac0068b711cca359406982b102f23a241a487270276079c1ad8087028e07d404f8ab2891739d4006853f0a6e12bc75b848b091e1e1c52089630562166c2728b310126290a245c5cf0d3a17e42f5815d001a01d45bc8a731cca0ac40bc813b027a079c4b1859901be0374166848b0d0907e627d850f03f22c72191c003064639d458f8eb7072a368e5b6859b16e12c7e29f8537063e12bc5bb815d00ea016c05385d10d1a17cc056800d163e123c4b182b105ae166c5988dc303512c7e0ae807500b6029c2e7869d0bf217ac0068b7914e62dc473283931d2e0ac4587c17912ca04ec09e81e70e9313542cc80df01ba3a2a191c15d000601d402d839f07320e8c5b18b1d16b60bdc11480a70ba21a34314832305f7120c24484f70a1a2dba001c00305f62c3c1be8381070a0dfc3a48d64961f0bec58b8003001a01d402d8b0f08ba11643a483ed08be39d45a88f0f0a7e14dc18f8595091e12bc3128a410d36139478d4b0f801a01d41d083a5073a2d1c5a88b49091e0bdc6e08dd50c4e0d4634e863085f7000c00682fb06fa0e041c2837f0706359217dc15d0006003403a805b05f611741f683831cea029c2e785d10d3a1a342f585f90c6218a42f0859506a20dc478980691a5a37741a08ec31d9e033c566c07f01610d4622e83ed001a0e0c03a815d00b6029c2e8868d0c5216542e7869d0c6217e42f585cd0d3618d422c845f16322d841d6835b06a22d6438ac08106a90d46006807506a20d7c74c8aa904122ca22cac05b0c5d0e0e2d480691a5a3c2458782fd85621c9a17dc15d0006003403a805b07420e941ce8e75014e17342e785d10d361a7434686350c6218a417d8b1916362c8c17b8b1f1ccd0bee03a815d00b6029c2e7869d0c6217e42f583a507420e7400682fb16b21c541a8834885f701d40ae805b014e173c34e85eb0b9a1a6c2de800d05f60ac4000c00102790bee03a815d00b6029c2e8868d0c523994767848f03e2) (q (ReplayFast.packedGroup 6 0x162c18f82f90a3600640d18d97095e0d941a48b15091e139452040198752000c2c582f90a360064006805b06e236bc0f2838302ba143c5a8845d08b2140c1b283ed08be342a1c1c2f906e236bc755800d00060ea42c5851b03ca006403a805b014e17342e7869b0d3a18d4318838316a22c9c28188070f1a0ebc7528b4887070be41b88daf1d5601d402d80a70b9e1a742fc85eb0b9a1a6c31a800d00060ea42c5851b03ca00641c182b104390e0e59a85030766166c22f845916610dc61d480030b160be428d8019063e003403a805b0a7e14dc73a84af06e2029c0ae8b5106ca2cda1b8c31f0a6e14fc25783a90b16146c2e8868d0c5216541f6845d069a0b9c1b2c50306910d3659b833d9d0e2d1217cc0190752000c09681d706a504b62c5872e81bb00344a3400180ea016c0018e61014e173c34e85eb0b9a1a6c2de81df001a382400040198752000c006858b025a36bc00c81a30a36079406e815d0a1e2d44593839d0a060ace5a484d3148903760068003025a36bc00c81a30752162c28d81e51d5601d402d80a70b9e174434e868d0bd617e431480dd043a0ac415982ab16a229a42818a4509a213ac71983270aca0be4342421d801a01d409e8967001208cc0f341e59c122d144b284e512cd03761d4858b0a362c9c5928b350a0629142cd84eb166237041ce8b2a803304b41d280190a1e346c6d44019873e0e940968daf063e000c006805b0a6e150400c82e504de0a1420880dd043a086c0fc8a2503ca257a10ec00300ea016c05385d10d1a18a42f0878903ae07e65a083f515a5037618f8b3116562b4417b85b107ea179c721832080330e7c1d2812d015602bc0568003001a01d402d80dd1cc2029c2e685cf00321a6c34e84830c6a17ac27b8ea10a020ecc1d7835b03f22d9c5a6835f05622ac409d8147013503761cf83a5025a36bc001807500b62c9c5988b25043e0372096c31f0752000c006853f0a6e162c096851b095e08740ae815f16a20d242818b1516820cf4247839d1482134c7564349948a13ac521421d800604b41a4807500b6029c10e85d10d1a17cc1a682e51b2e09bc70881d716290d36001812d069208740ef807500b6029c18f85370a7e12bc1d4858b0a3600341a6836503822c8458b8b23073a0ac47628df912ad0d9618f85370a7e12bc58a8e09168a123c4b1434d80060d340e08b53162d0d3659b859b16890d2673a83651b2d087600180ad075204b478381f300560c7c03a805b014e173434d8635067a08741d3894d05cf0704591421d86ae0d6c1d785031ddd04b600183a5025a057c775412d874a000c7758003043a077c0968e1704462c52096c21d025a0b8c173839f00060d4c778807500b6029c2e8868d0c52173c34e86310b9a1a6c31a800d05ee37041a6832109060fb427b8da50a0207841a483b286a7071458a421d825a02b400180751e0e07cc0c0835306e2087470a437180060cf21a9c0ad05c60b9c78381ef03ea0e7c02d80a70ba21a34314833d1b4a120c0e08dc116350cf658a822183762c12096c3a5015a00340968b4d1dd22ae2096c39f00062d54001807500b63bd406ec0a70b9a0064110869b090618d427b8501089e0eca001c00d045e000c0338daf01ba0df406f812d1d623b4c1c8833d16a20e2c05080d3016213b43c5433d872200346b982b114c61c9c784412d81be0df418f8387071a02844068e3d1ba102865b68b630142116206fc37d07020e141bf823d1aca116472f80a116b1037609680dd02ba3614246850e81bb361406e812d000636bc033822f001a01d402d80df1da63acc05385d10d1a17841a9837107060cf21a9cb4b16a2034c406848a867b39cc59a40df867a037c1a984f50b3635ca27acb4b072a2d1a1a9c0df16e20e545b040df87320e8c5ad40dd9b0a04b40018daf001a01d402d80dd06a63aac05385cf0d3a18c406f8a6b00ea000c6d7812d01ba0d4c033800d0d460e0e15887270b3602c40698b7086a708bc02d84fb09fe38f47648483169618ec1128dca81bb04b40018daf00ea016c06e82dd1d56029c1a98b4b072e2d321a9c5cf0d3a18c409682dd000636bc0068075166629341cb839d1dda201c5b142dd874a0e645b640dd825a000c6d7800d00ea016c16e8eab014e173c34e863101ba037e5938b4b16a220344038b4881bb01d402d80a70b9e1a742fc85eb015604b40018067001a1a8c15889651c9e04f409d859b0b322d5c00480df01ba29cc5b8835303ce3a5c16684d50d090b7603a839f07322d8c5a58a6f0c5e2cb2096c00300ce003403a82dd070605740ad8d85019e143c56a80b108ba101403d80810e4e2d1c5538b49025a007a1c1cd8505ba000c033800d00ea016c5848eb3014e17342e8869b0d1a18d42f0863309ea0dc45a88b4d168e34b4784838316910dc66d78067001a35cc22e845906e202846e182b112ca1c9c2698f0916b1370e1f6805b165210147478ad09ae72d745988b791a5a0ac47388b6689eb397c27a8b5c8c6701d402d82dd00062c2475980a70b9e1a743188daf001a370c6b98a69164e2d445a38d2d0c662d226e1c2dd000636bc033800d1cbe2d1c59482b10e4e2a72584c2dd000636bc006807500b62c246e18eab014e173c34e863114d62c9c5a88b4d100e11640508b4894d7174434686290b9e1a7431885eb0006) (ReplayFast.packedGroup 6 0xcfc10e84fb0a1a0004050807d02fb2b9c0e48afc81430be419f821d0b5234b4034809109f6028411280770002016c0be8019047a029c2e6869b0c6a3bc428082f9067e00040cd8343075d024617c833f043a13ec28084ff0906028411280770002016c1c08dd50032029c04885cd0ba21a6c34686350c522c341d78afb16ce0d6c03e8354867f000405a80bd155a054c57c421d80020e9400c83a3073e0df405780ad0142089403b82f900b6029c2e8868d0bc208741b2834d15f20b740728145067e2b6a1b2c00100b62bd4072814515ae009c06a8d9486a709bc0d6434d8002016c0488af716ce03940a28ad9067f0354754421d814201dc1128001074a00641be805b014e173c34e85a507460e7c05682f9067e088458e821d16c50cfe03b80010336016c57a8b1916b205140bc834701aa038400780331585088600083a500320e7c1be80ad01222bdc5b38b1b01bf03940a28ad901aa09ec74140a185f2000411080a11b5e2cb457580df00fa0cfc1a4c0cf1b150cfe0008aeb01ca2b4403e814501c22aec019819b00b60e7c1d283a31c722cc40d282fb868e01b61fa806d0642361c2de42f9873238f2159c00115e22c9c03e8dbc814302842d484fb00d2024c77b40a184420004056839f074a0e8c05081a51c720064114821c844302d405e8a6c843b01e41be800100b6029c2e8868d0c52024457c82dd05f603946df8ada834b000457a8dbd165102860008ae71b7a2c4a048c00103360d0c006401982c2059456f80e515f5003603c805b0006029c24185cd09ee1a6c28085a28007016c03c8dcf1b8100060068001016602ec05e80030032359c59e807b1aea3b6c0488d7b05662ce41ca87f3043a2c92048c3991afd00666c28003814202440018b51001a000405d80b5017a00645538d75043a2d2206ecb1716a214fc29b84af168e123c52040a181ba024600080bb017a000c0488cfb0699024600080b5017a000c58885cb1daa000405a8ae1017a2c440018a5d001a02440508b1f1d6d028629f8537063e123c2578787159902460068001017602d405e8003003214fc29b8395095e3adc24789d480332cf45a58b7114da0ac42cd896516da134c5b1839d0141000e00183991c7a000405e80bb05f22cdc158800d0166359c03d87250161000e00080bd016a02ec59e8b4b01ba29b2000c0030002024400c8d7b03460d4c0e08e0480330004001806b003233e477283630b5e2cec1c48b408033000c00c800106fa2cf4096897481230004006834901220e441b282210562259427681a4844300040488391003238845a88b4d1a5a0e3c5314091869200041be83830442019c72f8ee501222d1c1c38b4881230df427d8ee5001a0ac404889650e4e0cfc05883bb12a90886110848b001a000c1dcc8b105de0dc21c1c34900020df400c8003001a150c29b8b4b025a0ac458e838316b634b45b1838914c237b413d829111910e0e001800106fa04b400c8387071a2d8c1dc8b6c86e3394c46b434980020d241c88365034a0e3c1c583630b4d0d96000839100322dc45b6838f0716298c6968b6286a7366c5a243498002000c1a48b2706a6384c19d83891bb22cc21a9cf1d1df50d261be8ef31d3e3c0217ccb3d0fe62c92000c1d700010b9e7038b228003000c000822103460d4a159c1a3162a2d1429f85370b160c7c24784af1482258c0dd8b0503be134c0f08b3b109235d410a42218032000c59e8cf903ba2d0a000c01900062cf4006807500b62cdc0ae8221168a08b405385cf0ba21a7434685eb0bf218c42f08001167218141598daf1d822c92159c395166e2d140ae8405162900060018b3702ba01d402d8221168a08b405385d10d1a18a400c8001168a2cf41a683971dc508860018b3702ba0884000cdaf0001088600c8003167a0e6459b815d14ce003403a805b1dea2c5405385cf0ba21a7434685eb0bf217841108b390c0a3a7c1c18b251c122c3c5a0422180062cdc0ae8019167a0c7c76e800180022c9200cc003075200641be8381070a0dfc6b2893b1cf10796158827b119100660eb801900060d240f281a31b2e3c1458a82211a5a2cec006821d89a6275a0f2c3a90006162c1a4851b0032003403a805b03ca0dc41738daf1d560acc0ae80a70ba21a342f0821d0a06166c4b38d730562370c22e421d86920b9c6d78eab00ea016c00680190752000c2c5851b03ca0acc0ae80a70b9e1a742fc85eb02560872173c37103ca0ea4001858b0692146c00c800d06ca0b9c0ae815b05f2143a173c1e509160d2473a807500b6029c2e8868d0bc2079400c82e70b3607047898b2085cf0d2417381e486e307941d480030b160d2428d8019001a0dc46d78eab0566057424642b396a22d1c59385031a5a0aca246c07500b6029c2e7869d0bf217ac6d783a90006162c1a4851b00320034095848d074235cc2cd821d966a391410e448d96c22ca428182b112cd0dc60f283710917070458b4371801a00641a483a90006162c28d8365074207045bb43658a7e14dc5b084af06c907961d480030b160d2428d8019001a01d402d8b3716722d140f2815d045a01fc6cc80a7162a174434685e106e21016743838388ba10141f68f1086e3000c1d08e86869300641d4800303ae2ce41d18e5f1cf10be66dd8ad481bb0ac406e40198752000c006853f0a6e))) (q (q (ReplayFast.packedGroup 6 0xe64057800d041a120c24c809c8143398473d8b24813b0d245b781db1679024619f805b0c362aea006c037073204d475682f706fa00dc77a8001074a00641cc833f00b602b40368145004e07cc07280d501c20e0c03b80a70ba21a3431485430a6e0a442a083a3082236040cd83490442003419084831ca60dc41af81f91b4a07840a9816d0b822ac2036c001074a00641cc833f07460df405580ad00b62bb457b8af915ea087c03c800d00060d6c1ae835f09062bcc54d8051013a07d41758da4806f00040cd805b00da00dc5788e2f16a201f40a28d770052024403b822709a62d241ac837d07260e7419f8b4d02c62422048c2b3006f01b42c6858b012200dc6d780a1080a08741d4808106aa0d641bd8d8a806f02440008037034a0204696835915ea00a40a241a5806e01b404880a103490c3e02d8ae3166a2c8c5b0816104f605e41d385e30cee17d40d48483066509f603e814501aa0394000819b00b601e41c584d316262b4413d81050bc619dc2e980a7016a09e60a98aa0834b000457a8aff043a01a403f80df9e12037a01bc06d1cea0244000805b09a211741f681a5067602041aa835906b600ac01482f10602356c5798aff15ce37d401b838f06521894313862d0d361a7432b86210b4a17dc188830f03e600040cd847114be016c6d38aeb02f2384400781c9037609f413c83cd1af1069604884d108ba116418f806d0a6e15040d280e51c7513460368091014205f210ec0011d390246048821d015e01b46d7840501ca02b4245c145004e150c29b8e80880b00040cd8af915fe2034580421d812208741b2c0ad0002066c1cb8eed073a2be45b1814509a6009c0f98b2c843b01b4048821d101a368a10ec001003201b473a80ad033606940728145004e03540f983ad016a3a9c1a684d302a62aaa0d2c00103362bfc573821d16010246056806d000202440d28019080a36bc72c8365028a03846d78e590002006405e837d0336016c7538077014e173434d85bd0916134c246c59b0b4d122e05e805b0c362b22202c0010122069400c806d1cea10120d2c0af015a00040cd817b1e120e740d284d316b1101605e837d015a016c1b280e5028a009c06a81f3075a0cec6968e1316322b5c03b827b1b610eb61be80010336016c1c18077014e174434685e1074e134c58d809715b10e9e02d8ae3012e2c8a1c1c37d015a016c71c8b1315a201e413d80a71b6a383a1b2c0bd06fa02b4000819b00b62bd457f8d2d16022bdc0f8820903de01e45728a9b03ea029c01a835f1bb602321a4c0bd06fa02b402d80031c7208f6562803380ee00cc48440918a8614dc036823d01ca023c05780ad028a009c740408f815a051401381f301aa0394000819b011e0e7404882e782c22b8c56c82dd89a62b42048ce59017a0df4000819b00b6024416c8077014e174434685e105ce016c2478ae3012f09ec0824091817a0df4056805b00062dac58d8e39012e2b62047c0e50a6e0c7c29f84af015a051401381f31cb203540148d81028e02f41d4837d0002066c02d854100320e9c208835706b60b740488ebf00ee029c2e6869b0b8a18d41d783ad08be17040f0808f0692138c1a6c15315650d262278a2285bb000400c8e5900b62de45988b2115be025e03b817904f613ba048ce59017a00040cd805b01220b6403b80a70b9a174434d868d0c6a18a41d6880f08962b8c04b8b2285b32cd42478b128123396405e805b1ca201dc048423d8002066c57f823d1b5e0b6211ec00115fe066c573823d05b32c041ce80de847b000410ec1f103762b920bec00115fe037e2cd8afa8123029c2e685d10d361a3431a86291d4501b600082f9067e0244578807d028a006c54e80011c5e2bc46bb805b06fa0e7c1d283a316922d345a382f700d9024617c800101be08f406f809105f20004097834901be13ec28680910002150c29b85a900d234c41b8829101ca05f2097c58d0b1601f403d808115360ddc3b28af681bf024417c833f000214dc2a080ad06fa0e7c1d283a30032087406f8af905ba2d8c072814500f22b6c20880d507ea257c16c812e843b00041d2801907460df405780ad05f20cfc02d81a515ea01dc11280e5028a029c56b80d50ba21a342f0810506ca09ec58c40df80020e9400c83a3073e0df4056809105f20cfc29b854101be38e457b8b6700ee0894072814515b2104406a83f512be04be16b8e0281bf037c6d78001074a00641be80af015a0be419f805b025e03940a2802701aa08342418dc1000618ac112867716622b442f18ea8841b150c29b828b036904be06f8daf00020e9400c837d015602b417c833f045e2bac112800d00060d6c1ae835f09062bcc54d84f700a20274286823b15fa075410640df80020e9400c839f06fa02b417c833f025e2c6c71c8af716ce08a403b80de825f00041d2801906fa02b410e80e5028a009c0f9812f044a0bee1148b12825f0bdc03c82f9067e016c00180a70906174427b868d0a1a18a40978320843b00041d2801906fa0be419f8ae70452000c241848909ee143457e409185f20cfc000809115e201f40a2801b153a00047178af11aee066c02d837d073e0e941d18b49169a0bec5a3409185f20cfc000821d012208f657c80a180fa051400d8a9c81230be419f821d000202440508e5f15ea01f41a440a185f2) (ReplayFast.packedGroup 6 0x1ec38c870b013b0ddc1a1870281232b4429b854100da2ca42088b3107ea10cc4864037806e024404e80b39d3622aa04ec11b0139029626985de813b000429f853714fe2a145448a930562134c4b28b5f1bba12bc1d88a86812300dc0328001019e02442d480b11bba046c53d800116be0bf454240918002024408d8a7a81230e94000809d0122046c547409d8002377a048c037003e369c048869d0c4e046c21983a31b8a0e941be82f9000216345428a8705620bdc1918961023a11b2048c3a5023617e42f58433000229fc5428a5b02f20ac40f6800d027a1d2409d406b823e101a01bc0011bc9007e00f822504462c5a00fc2fb164d00360f3800902f204f458d8433164100060068d85000200dc035800c8003003401b8daf0122007c0a98d8f000208dc71b8dfa800300dc006801f0346024403e80671b020b8c172816b01620e94142800115a6058c5a04091801a00dc17282851b5e00046d5821d1b0a0242047c3a5025901b61d285a8800300340008037003e01ae04781a280030034000806d1b0a0882000c00d006e0b8c6d7806b0b5600340008aeb043635aa035c00d006e0b8c033805b013a01f46c0814501aa007c0b580b106fa01ac053807700f238e2035c00d05ca09bc02d85d10d1a1784082800d05ca0a140358dad15a50276000801f03ae2bb2036c0bb001a00046b54037806e03946be800c806f027400fcd85001b000402d8037001a2bc459b8e2f00fa03940a28221004e00a406a801f169234b41ac8357168e0df41cf8393073a0d6c15981f31d562d445a6807702c604d4053401f800200347178af100fa051406a801b004e00dc110819b00f2007c58b8daf164e02842698b51006601b40b18b4d01230e944a0406d80b602cc053403386fa0e1c72f8b46803f00dc4ac800d806e000402d800d010234b400f8daf0142023c01980a3014a00641ce845d08b23bfc1aa833f07da0bc41ad80e515da2bd457f846906422be43128d09012d00ce6968081067600040198d6515ea05140148359073a1232019c08100b602440368145044200a406a80e106b20d5c1be8393073a0d6c19e8033026a029c03b807304f104d602d85cd0ba21a6c34686350bc2025c56d8ea916d9025e28183ae8067016c59a8033159101b6000805b15da2b2c6d38aff01760e3c05385d10d1a18a40368eff05e20c841f683f508ba2bea048c00100b603945768da715fe02ec1c780a70b9a1a6c2de806d1dfe0c0472d408f80ce0e7c77c812c803f00dc0068d2d0676007c7668604803f00dc006801f010202740a2802906b2023c1c9839d1b4501b61ce817c803f00041cf8eff0052356c036400d8002066c00680911b5e087407282e7001a02446d7821d00fa051406a8027006e08840728e59003e016c04b8ad9165601dc09a80a706fa24ec1c88b6306c62d9a09ac0670167016c2e8868d0bc2365204bc00d012236bc10e807d028a03540148027006e08840728001033607e472c801f00b601e404b8135014d025e000819b1b5e0b74033805b0ba21a342f0809709a60d4c70740978ba21a342f0806700b62d8408381db07da2dec24e83348123007c01b8001013a03946c0809102c2006456b83a11ad9024601b801f01223a343024091801a39d401b801f013a01f40728221028a009c06a80b30122025c09ac3890716343204bce1f03ea01e403e814501aa36040a3822101ca016c05385cd0ba21a6c34685c50bc2025c0e0815501122a7c1058e14812f016c56980971629024603e814501aa00a400d80e504fa0c3a00fc00d006e00040cd81351b5e0874072822105ce087403e814501c2396418f8dd100b60d2400f823d1655007e03e814501aa039472c80010336016c03c82dd014e174434685e1003e3b5c22e401f9cb2016c03c80a70b9a1a6c2de8001033601f40a280e11b02051c1cb83650122007c269834c8693087403e814501aa039418f8dd10002066c02d834900f2029c2e8868d0bc20b741bd84d31da2041a1bdc05b1d522cc216ec2dd15c50d2602d8b2b15b22d9c03b83f51e1907e659d8b2509a62d1209ac31f001a00dc000809d01ca04d400c833f011e0d9209ac037001a39d404e807d028a0354013853701ca088418f8541016608340068e75006e027403e80e50442051401380d501660c7c6e8805b0692029c2e8868d0bc204d400680371cea0274072807d028a0354110831f1ba207040fc43498a8214dc18f84110a7e12bc03c8b6b15b22d9c6fc83f50ef907e659d8e4d15a607e403c8e02816707cc1d6400d806e000400680b30692019c0968e5f15ea01f469d43498166003401b809d00fa051400d858b09fe13ec05880d1092d069621886848167003401b81a500fa051400d80b31a7604b2059c00d034a00dc059433f800214dc2a0820d003108860a98d66826b2b3c7008106816701f40a2801b01ca0c7c29f85370a8213fc27d80b1090612ac059850b026a083622e8e3b08b104d677a800100323ab41c3800302690696006803700022bb40d284ff0932076c57e41a5806e0276000806d95da00040e08ae6801b00dc000805b015a02bc1be8399074a0e8c19f801900da03940a2802701aa07cc050800d16722d6456b8079014e174434685e1038204141a98b18801b00dc056806d028a009c0f980a101c2039400083a50032)) (q (ReplayFast.packedGroup 6 0x1ae00785310a8614dc0358b13162a0ac404883a508b2119c14482ef0b060bac460829d127d024606f8b2080d7003c035805f01220e9422c8467025e04d409b813a827b0dfc6ff413b819205a46eb413782f20ac477a815d00ea14c42a1853703ea079c2fc82890b061a7413986191cd20a944684135874a11741f68ef502ba01d45928b2d017e04d2097c3a508ba0fb4224805f1dea16342c5821506ee04dc158812f167a2ab40fd8833105a0d0c415412f80be057403a837f02762a8c05f80a70682174454c868d025e37aa09dc37f056202e41af8341105607ec6dc4137874a11741f68ef502ba01d45928aa1165a02dc09ac37f014e3b2c2e88b290d1a04be17b8e468123017c77a815d0122024c158817901be2db41bf80c900ea2d0405f80a70b9e1a742f585f903ce04b60fa8dd70c1e051c56380d9026d024e06f8b30812316342c5821506ee0244158811f01262cf45b681fb086620b208fcab101bf10cc1dc409386be20ac4aa81fb08662d02048c5430a6e2a845988b2d08660d7c4aa82d7051223da035cef502ba01d40008a7f15162a04541805f017e0dfc1588179014e173c34e85eb0bf2079c0fa81fb03ee29d453e807b009e183c0618a77013203640a381368077134c725401f919a23241a188c4801f003c03f81f3003a007c01d8af115fe037c007807f03e60074000803b14f6032c058801f15fe2b9c57b8af1041216342a1853f0a6e162c2578af5091e01ac1488acb04f6024c1bb859b072e2bea035c537003e14fc257803b15fe2b9c57b8af1001e01fc0f9801d041216342a1858b00d602ec144837704e6047a01dc00f00fe07cc00e8015000200ec6888a84807701d400f800f00fe07cc00e81ef03ea08240f8815d012204b401d80cb013900ee000803b151104b60698de080770004549838b14fe017c01d411f8412077c049812d15c2047c58e40938126246a096c48f16b62aa408fc35f09d623ea049c92b068623e2048c00f00fe07cc00e81f1041207bc0fa801f00ea057404980cb0121037615782a90b2e1a12049cdd11b8a0004544803b012602ee06980a5872e02c2035c01f001e01fc0f9806b01270004549806d8b362a3a00fc00f00fe07cc10480010b1a150c29b858b0a820be41bb806d074a0e8c00f8afb15ea2bc457b8a7b15ce2be454d806b06be0a44565841104f60fd447a401f801e01b41d183a50b16163410482f906ee01fc0f981df000214dc2a0801f150a2d245a585cb169a2d1c035835f08662b5420883f513f101b603f81f3003a024c27d401f80ea007c17c800f00fe07bc0fa820903e2077c6e28f0100da16a4055807f03e6027600e8091802a01ba036c00100762a22035c027003a150c29b8541051201ac089403b800229fc5458a7d14ea08a401d835f017200de71f808c801f14fc29b800f003e02cc0ae815b0a1e2d2458b8b2716a22b546ee84d3095e2d1c06e848f026625c200fc03715e2058400c801f159500de0ae815b0a1e2b5400fcddd00d9003e6d380010a8614dc01b8291012202cc04e80a5001e2a145a48b1716a22b5406584d304ee00045428069119a247409887cd1ba601ba007c5430a6e0a4400f82b1001e2c6c56c8b6b00be05e406d827b119a166c2758b6703520e8422e85f707da195c2f2810c801f150c29b8291003e0c7c15880bb0196003c042c273025d00be2198eb904f62c82007c2b10df21bec46488cd068a10cc16e84d3068e036c5918b7902f605e422e83ed068204342f185e10cee1a342d685fb0bda003c0f38137005e02140fa814701322aca052c09d0122150c29b8037052214fc25780a516922c5c5a38b5115aa123c2698dfc814b14dc048853f095e02740598543006e0a4415880a516362b645b58df904f6232a052c09d012202cc2a18537006e0a44052812d072e047a096c5370a82083208fc2b1017604b408f88c8825b14dc29f84af025a04be13a8ace825b09ec56b8ae305ba0ec208fc0ab015e16342c588cd068623146c183768177000453f8a791d222a4a052c2b10a8614dc14885410822047c21980a516f1027604880b30a8614dc01b8291003e2c9c5958b1315a22cd413d838b013a3a541d0845d07da0d041b180011502032c0318b2d0172360c550409d966a299429f8537165212bc16c88cb123624ac15782a9086a165c1b340918a8614dc01b8291000216342c582f9012222ac5788af714f62b9c5758acb15f2018c065827b01760e8c058807b013a04ba05dcae7159609ec45584d514be14dc2a0806d15ea104457d83f5118e24342cc82a7055a0692048c2f90a8614dc01b82910b1a162c048812d00d20c7c1d180bb1e1201ec1bb81351692175c2748aa6826b0ac437d87270e621c8c1a181e281770be42a18537052216342c580bb019602c403d8377026a2d247578b4b0eca2a9a09ac2b10df61c9c39887231d720d0c13d8b1a825b150c29b82910a8201b420880bb025a2d2458b8b47169a2b541fa843304ee2432096c5410a6e01b420882b1023e3ae40968b1b16b22d9c13d83f5118d047e1b88171023d04b62a0853708223ae42198b2116ba09ec46383f3024e2dca08fc8c90b822c8413d8ade8177150c29b8291000229fc53c8a8516be0792048c2f90a8614dc14880010b1a162c5408b2716562c4c5688063019609ec04883a30162) (ReplayFast.packedGroup 6 0x1984320416b8d0619d20aac6830ce5054e341866882a31abc33741458c3a19e20a1c6ab0b1105063548588827f1a9c2c4413d8d1614b209dc5551a3904de0348cfe826b1564135412f80ce06b2095c0670361047e03381ae8227019c0d941058aae0f92077c069066503960328112813701ec04d409980f6026204fc07b013d037e2ab83ea81bb155c1f340d58aae0f8a062c55707d102de2ac82688167156413640a78aaa1602050c5550b09024e03e813e812301f40a1408f80d20cd2044c069066d0216034833080df01fc0f9406d8606348a000c001151900ce0008a7c805f0004542401f80022a4200ec46b0785006e0348338803309cc13a8c40801f171434d85e8801b00042a185370b16003409580e5003e0bbc1458141001e2a245a48b3b15b2395c03182eb118200646d78b2b03c200bc10a8045018201ba00cc01f001e35c459d400f801a04ac2a1853701ca0a2c0a0801f00fa000403c81531b0205140a38151004e006c00c8e2f150a2cdc5538ac100ba032405b8039003a36bc59384d303f62d44044800f0066172405881b5168e1a341d284830c5236fc5a6401d8032007c00e402f904a0b444114019801a039400f82ef02a636040a8812b0a8614dc145814106e20d141a180191b5e0284017809100fa0514009809304ea01b2017c58b1b5e085403c8ad3156a2a6456882eb007202dc0fd808f10520b6c01b4019801a04ac2a1853701ca0a2c0a0801f05de0dc41a2809100fa051406a8d8102a601e42c685310b16150401780851dea01b41bb8363024e00642c1840b02d2031408285e30cee174c05380dd016e02cc55740dd96822cfc1f88ceb122d031629b85310b062b4c56e80b385d633ac4c640938b1a162c6808376812301e46c08151028e054c0728001150629e47068a7514ee087c02e81610072024404485c70d3a173c09e80a715160e241b18a8e812300040fa81fb1c3e2a02047cdaf00c21d0c56b800f05b9007e00f8067001a039403e848a803f003403e8145004e07cc0068d81019e04ac07285430a6e0a440a0801f16922c5c59384d302ce2d44123850d038e2d3a00fc07d028a004c00d8d81019e054c095814101ca01bc00f406d80da0dc200fc16706e200042c6858b14fe2a2453c8a8104f60d0c269801f15260be41bb406d8686007e00f88d4807f0124689402f80ba017c567400d801a00bc01f8aed000229ec03385430a6e046c14581ad02fe072c572403f805e00346d780b3000229ec08f8afd026a074c572403b9036212c1508836805f00bc006803b166e00fc0008a850192019c55e403f83962c1a01dc00101be2a12017c0c5056200fc0068daf0a8614dc036808f02360a2c048809301ba00ec0178ad881bb2b8c17582751181024603385430a6e0a2c1b881b30932387475c8091167600be72b802e812310cc70d8b40811f00fc177406d818a0ac401f800d1b5e0004541806d05de023c1758938811f00045af8d19011d01b60008a831512162c549806d06c6146c04840c5800200346d78a81007e2c9429885430a6e0bbc175811b15a20a2c09381211caa160c13488df0546214a01fc00d01ba057401f80c501bf019c2a18537026e005409781ac818b0ac40008a8900020314549403f801a36bc00085310a8614dc54081351606046c568812100ba036c72a8d9304ce0a2c55d85dd007e098c34d885110b2176409880ee81bb00346d780010a62150c29b811f01ba2da45448b2b0562046c56c812716ca160c72b828b0af6234206ec00d01ba037c09d8045026d04ee08f80cf1b5e019c2c58135042e091409b8015002206bc55b80b0826f033c6db413580ce150c29b8d61025f046c14540df8562037c158807b023e000454880cf0a6214dc2c08d8b074a2d7c4b481d3054629f44348de7025b03dc38b411f8932392206fc00105f22a2c067858d0b1629d41bb835f0e4625545af83a51b15037600680011b5e2a040078b2900ce14c42a185370a82046c56881271caa2cbc2c1840d05160fcc0d989170932371a035c17f033d003e1d18e5e801b00340078d0715d90036007800d003b2cdc0df8b16801b01d4007800102ba3bd4006801d06c601ac5448b1b16762dac5b1805f070a02fc05385d10d1a178408d8ad903c6364a035c00d001e162c00e83630a36150c29b82ef01be01ac14482eb01ba24f416b88dc81bb1394715406b85de162c1b1851b0a8614dc58a8a67051209cc0358e2705a2037200fc2d1003d00ee158803a81bf2d140df8b22812300045408a8b0562134c716401d801a3aec08f800d001e150c29b801d0122037c5908a7105120bac139806a80db0004036411f801e0bba06ec4e5119d01ae1b8843500d638aa049c1f91c12392a035c4cf01ba230200ec0df16f10036007800d00fe07cc0c0801d16362cec0db8b0a803b162c007800d00fe07bc0f981810432030c00e80b1074a02441dc84331089003600785430a6e003459d8b2b05620a2417781e3005f0bac460400d801e01ac1b18093025e047c09a83b9025e0ac406883631dea0574219800d0d3a1864175836302ba39a408d802e801b01d42f585f9025a003209ac363001e00045af83b8823f0ac40078ef502ba01d42c58215023e07ec05b882d0da620cc21983451642029c0bc85d4825f0d8c048409386c6024a048c0df1681))))) (q (q (q (ReplayFast.packedGroup 6 0x112c21c8c3504ea11fc32a446b885a1a22210c42106990c8621f832087bf0b5c1ef4469861a07e221dc17b0411051e0b381470d850ae60b386bc828f1c0436b854d057e050c0d88147057209fc6b442b9857e093c0f082ad08d20ae2190c4d906410dde0a98608844b01ec03f823b04490d1621e841d06790c86040807b076e0dda16fc47103e509fe13f86ca844712f40f941e5868610da0d7c3cb041501c60d78642801b1c84006807103ca0b9401080e5044634f436682df0d9a0b04127832103620adc098878e86430b040a142df80f601f42a88553154a2bbc3ba86f7029203fc55f42238042039469e871c83cb01c4390802101ca088c21281e484471c8401080e500e2088a16ac13f0b6e141215cc07f00fa0ae457485ba844b136c10a4223869a079616b871c80e301c4390800d04460c84160811503ca11a416b854d0da2050c0d882b903c211ea038c22300e21c8411282df05ae0b4437e422580e21c84006822306420b042a680ad09f611ac1c4847b08fa089416a81410336166c21d42d589a605040a1819b03620ae4295859b0871089603d859100fe085411781f505821534040807d18f20d141a1813f0b6e089408a8c1a844b01fc03e8c6f044a01ec600803902362e6402d80b50af600dc28382d50e3511f6160807d091611f408e8c7e8917020403e811d18ed11f62a684d3028606c415c824f0e0111ee16b871888d71c840068223064211a6098838985ae1c2a190c2d70d79088e006822309150b7e2c8807b00fe08ec10a42ad857e0ab2111c2230e4109fe098878a8447045411182c10a9a07940a181b1056e04c438582970de1088e160854d022a02cc0c6813f02a60b7c13f847104450b7e14e870e84ff12fc0f94223853a1c62038c11d00e10796124824f049a02dc3724071801a1c8408a80710d8a11ec172802101ca1c2c19e82d700f607940b8846b184a052460741e580fa31cc0b8846a80e300840728115067a0034390847d05be1c0416b810308d204c41608561049e020403d807100fe01f419082b7183231b45ff86130c2a00e40f2819b053609fc39d86b90236088c1e58b91087202d4731838908a6367a23ec1710042039408a833d001a1c8403e811b091604c414e847d172a008c03e81c5025e319a245c29d0d7911fe0d882b688f71c2c14d873c88d30a6c35f4159889a10e2018c0311cc6368411e400d8e420084072811d08d20564006816705bd11ae3b5841b0f0900360b3800c82b301ec03e8591022a0562006c081001a34fc03f807d08d615642c98169088a122c14d847b0e721cf423f87448917020403f807d0e0e1c34381870b0e32106c23fc343198a33541588c7688fb1c1c20d870c88f71cec20d873e88d711ac37e82a10dc911ae14d82970dd111a6010811d01ca059c1a6871d05321d1a233c1ef0d650cc619886a486a70d4c10444358306047a218c11107a20354205840d0742340a156c1e10559062e0c4818b0a950c3e327830e881f036c1f244058ac6167a044c3a301110fae28a839507810fa61f48bbf038a329a1f4c1d9037e075c5d943e78d5a1a3a11bc471046d05160a285fe81af035c06d8bdc87cb017478643e388ea15d42a543e18156027408f430387360c0a1efc1e109ca330a1eec2c1057a059c3d943cd99e216721dfc42d0b0d0ee63ea82c712690ec617282ee875b09d462143a788de07ca1c8c3c9082a082a1c1c46f09ce07cc24981510cc50d9e1e4836687030f2420a844f1a86082a1bdc41506f3113c711837188c6069435b4367882a388c105863f0d650c9e221832686cb14f41acc0ff016d0d5e21e80d481c30384048431d89ca167a181c30301dd0c5e18b801706390d5609f85b70a110d4e0bd8140869b15bc344434b889a118a1a4c63d0cca07e42938208868f04442bb84108683094419b433f87a2037219ec3d102090ce61288134866f15dc088828a866b15642c943338aee044420f840a866318fc10543298a5e164a193c0f902090c9611d851a861f196c2314019861e006413b8caa827b124c0aa813c80a3014404d43238e2a3bfc1808d1682bb05740ad832282bb0574619816318e905760b0815d02ca30d2191c15f02ba314a190cc7118460524606430f8032313a17ec4dd06f1039e073809085f7032c17cc04b1a1d0bc60ce819f04a602da046c0b9007a0d8404642eb88823542173c2511a550b760698e6a85b302d40188e62856b11042c942b389b6085a157c2f3043d0ab62dd82b485530e9427e42a78a02131a045c36101150a462208104851f14442c942878aaa164a13ecd25046d03060608d0e84f30bfc18d426d81a20efa039c2870a7a0a3a01bc073006d000e1c3800284d703ec207426980f2201a133c0cf048d09961c08e32847b01cc76f42378a9e11fa046c073011907a603b81e8827301d409c422980c20c92110c0790695087e0308320843b018419441a980c20c9a02fc05f0351043602e810c820f0174083410980ba0422085c05d0215022e039808a8437154c132420d8aa20f82105c55107bd08262a883dc83d701dc0f541f98a9e11ea0f9c54f08f907be34a864c83db1a5433841e78d2a19220f2c6950c19078e34a8666836b1a342ed41b38d3639fa0d8c61f0c2d06be30f860a835b187c30141a58cc2197a0cdc6610ca505f6330864a82f7) (q (ReplayFast.packedGroup 6 0x212302c3cf0c090f3634f856309ce113c1e6465187ee079c32844bb93e612ec4f4465789b20a1a303c419139517ee22685fa8a53181c294821a8ca70b243d7464d8aea11dc2a546158c2a269a325c451089a28c2320c5450a761902324c2cb05921eaa07cc44301f20312321ccf70af919060d584ae8c771144515432589b60c9221dc43b0cd518d61e48a288c2f185c3d182c50f6118ce16182cb05921e9a318c30d136518be2ae85308c5313ac2b1859c8c4b0b240ca860a8133030c04c46218aea0a321a9c55106a5187e16688168c3715d430d461d882e106c515461b8986029a30cc0d30481185e16682c71029013e027809a8c2b0a4c4934613882e272a198c3c90661082618682088c1f113c6a3460d8532217a305c4711bd1182616087b28c0b114421b423783c608da301c56508a237c22ffc29f13550f1623183c50af917ee2278a208bf312ec4fa45f58bea218415d88768bef15342a788bc8beb0b0c15e89328be70b0c15e893e8bdf005c0d045e387ae00b22dcc5e310f90e0e2dc83828bdb06e424945eb841a17a60bd866a8bcb03441e145e38536216a2f0c4bb0a0d177e2b184e70b39088e23882228bbb11342278a068bb710644db45d99a6e19622ebc3b5073e146a2eac4e5097614ca2e9c44f08c51746168896e8b9f05ec34c847a8b9b040c1fc45cb89ca357a2e3c4710d0d166615085988b8b26ac14989308b83204c0768a1e880b139c20245bb857a0b2c3ec45b9857a0b2c3ee45b18f860b0443945af883627b22d6c6910af916ae20a897e8b53105444345a784760bba2d2c01500dd168e20d8415139d167e15e82cb0fa9166614b88da8a1f21b416087bc87d7106c44a438390e20b043e0415f89660e0a0a5c38d02bd041e20f8106800702f400140f18582052a06cc0d901e1022e05c808a870f034c1f54269870e09a20dac3450369125625983a6847b02d411e40c1892a143a022c0450181088e0c98222804f009c00981a085e705fc095422985e608a2080c05302010ee61dc82bb05821f922cbc2bb05821f9a2cac2cb059a20822c6c43d0209162e27384e513dd12de26084b713e1162606582468b0b22344dd80ed0fe1160e26089ec8b0310046ac41818302067a29fc477005914ce2ae8cf30b3914c620d8d4a81d303a46ad43118932044a021c04308f20c42297c52f0f46064c3d5452f831e06443de452d8482136c123450f8a7214cc29f854509eb355408f415f80ea01841f7815f1b9e0aba276c4ed0eda10643b444ed8836105c3bc4409888203120dac06500d2143c20440f1807205240784041836a17b2007c041001d10c62dc857c820f15dc21840058c5637246948dcd000a041a256c4ed176512a625685390951103e2ae859c82b7056c207445b89ea116c27cc6ff05321cd222dc45b09f213d420987350eaa1bac2a982c31a8d13d622d842b09e9144623781f889eb116c20981670eaa1d2c36085510e3e0b046a3445b89ea019c032845b18ba32ec13b8d490dfd08261e4820889f315c427444f580d2019c032845b081213e465b84f5188913e603280690812071427c874e8a1f02bc22c44fb80d201941e8840c89f301a4032806317a22e341f98bcc89eb0fcc3a7445b815e0d3422d44ef8ae2029a276c1b7177d13a6033806504a20a32271c015025d003e05c815f029210cc045800f0271134669380ee827303640a48138821b355409740db82b6036c086449780ba058c718448d8ab23452245c067023e008c058414d887217bc0a6447d88e207e223dc55d0af9006e00d870085730bbc11785068037006c15c8023025e1c8400680ad1a7a1dfc0b882e508b61e4c16b844f08fd006e0d38147057211f40a38225015a13e43908389057211ec011812f001a00942b7801b05ca122c2bf82d7187632cc6548cad09c60fcc3c0448b80fe01f46508c6b056232c223ec22507bd11ee112875e884313ac24943df898e029a15cc147044a131421082b9053a1c4215cc3890e420f7c14e82b90e1d11760f1867e8573117416082b888bb15340dc8d25074d0f7e011812f07121c8403f807d07bd10861c48023025e1c8403f807d0f3a1c740d383df994231ac15882e519610e260a382250ebe0e2425b875a8713051c11283df0ada1084260838887bf12c40a38225014e0f7c210c7a1053a1c6a1efc4c10962029c1c4c4bd0f3109fe09080b2828f051c390424f98aa09cc62341478e02093c0a3847b04fe10b434486e1001a02b42b686df09fe0b9427582d718aa09dc659427f88f605b4006807f04fe1b2c0f082e505ae0f7a13fc47b08420034056807d071204c4172845d04fe11f40f084510f0111f603f807d18c609cc6364389871211f40f0878a88fb11ec006807f05ca0f7e64f82771891051e127816d0e02051c056807f0dc61b3423e83210f420b9427d83df0f3d11f6006807b00fa1d9c043878f02622fe413a82e517fd093e0a38763049e34f43a8424f82ce093a22ac56d014d093e1f68701001a02b40118455049e15b409582e508fa0b5c23fcc5304ee32ba127c6890856093a13fcc3504ee31a2127c00d0e02093c23d83ed015a115413f847d889e11443c2427f801a09fc13b827505ca32ba13fc07f00fa30d462581e104fd11ee011812e849f0fb40568455049e01f436e86bb0db21b6c16081310796) (ReplayFast.packedGroup 6 0x7261ae877e838710d4340821680170f94002800b043d07063b5847e837b07040de81c9038607040de81c91739073e1698706837b07040e781d5037a2e920e1c1c31735116616382bb0fa50e2616282c70f5103de216842508ad03c615287448043008425f80f10dea0a8c01040f18e561d4c010848708b20e2407580ff01ee09440b8876f0d921e4407883cb08361a0c2f844878ea600843a084870e5609446a086c902621d0439582e3066e0b44351877a890f0a6c38742b385661b9c15f86ce890b0f2420b820a88b31a841c442b3857a0b2436a412b80f601fc15940218ec604ac01280210022008c33384d083b714f42a384a4839307240ed81d5190104ae0ee812b0ec612c40938586824b049405b412b825612c427787628257121c22c802302560b9424287190f361cc424482d7174d12160068023025602b403f84ff090a190c3c784890e220b5c396478f9746134c5da4643976e134c5e44485804604ac0408bc317122eac242827b0e21121e333876288b3121c333864308b21d6e0b882e28c8701f45c9807f17722f041588732890f1d6c243876288b302b422c807d172602043cc878e890f12c405380ad004615c427f812b179e121c5d4428789b60a1a23ec64308f91f3623685910a2d1f0e11281468f8303b43e3436b9166064440e418f8326063c426405186d601423d8c2a1110d16be4ee85af13751a561648840863b1a5418e416b845e05aa3d5c4af021a0a042a545ad9ac604bc0c28d2a895b064416f4201857e08021a4c3490b5907060e084ad174107063d581c10376322a3d5cc85039a329a3d3c3d10aee044420643458b220852199c3d1066501561a2843d083a015406a41e5879e07923d1c4430189130622080de890b130465a848519711306244848719bd12de25b84b9097e130452844b7896e27da3aec4d30eb900d601a8e628f332f342198bca8053004c01483188f2b09cc5fd4793993e134c659478d830604ba3c5c19d00d61e261288053016d034e0698d0e8f0f136c10947818896118a3bcc77904b21aea3bfc37f075d1df637e802d01e602da3bcc475065a12aa3bbc3c9082e173e2e7820a8e5f0944386c72f0e19119e2a78d4b0a4237a21f1c4670b410ae62ac83e283bf139c1d381df0cca0b3c33e82b88ed30c0418e445d89ce125422e85e082ab055435a4301859e1da20efc4051bde12520b5c47102a605ac0ef81f2817f015c1804097817e025a052c0cd00c6029215ac4d905691db63b682a30dd5116e22d875489af1bac15184d68eeb019c03280728ee704c46c8445b889e116a26bc4d70edb1d843aa845b089e11343bb476b84ea09cc62244d78ade1d843758577052e1bfa0efc4d7031a077c109451989b608ec28c44e98aea13a23b4c22f05dd13b61f684ed0ee610543ca418b831601ba319c6a10341057e2b1815e8c2f18cc30b45f78aa617da3b2c57108d50dd62a78d46800b0174002437386ea16441b9475f8a9e16d211cc23901611d460728255016d1d260688e188b1b10a42c64743858216d239fc4ff0a2d0f9e1f3847a8cc311346a245b98cc216e239ec5470a720a2a391c2e3051119ae64687231935192e325866b14791cee15282a310ed1ce614f889a8e6b0a8c43c472f82fe1aea1f1c25107c508060f082008e4f25f420b897e8a4b14942d0430181020c02392c2d1056d1c8e2cd8c968e3f02a4120408b8156090201ec03d01150c06180802c8e3b08ec10c471b8aba352a38bc4d303d11c562a480b68e1b047c35d46d9874203ba0adc3f502b518d636c863514291c2e47188e9083623ca383c2d111851c0e17f86fc8e030a8c152887a8dfb094c12a802c84b3095c12c45db80ce176a37dcce919ae166c673425984b200b2372ccc719ae0ac463e466b889e28a22eec5dd0dc91836335860c8b5316a444246f9822201ca37bc0f701651bc61a3842e8dcb28242288a128dc70b4c16888d087d30fa40ee81d9038e2e9236dc55d0db519ae14f82a3134d183645c82a510f9176e03282e300e50d3e1a785db0c190d3e151866a8647347c191834f1a41184e30989be8bff17fc45f46e18a7a1a222ccc59905360a8442e45998b3221fa36fc30d13691b76279851a8d0b1a1434f46bf8aca1afc2ce46db8aca159c48b46d987960f3c50846d388860412368c41914151b2e2b9854b0a7f11d429f46c586260312360c02b033d1afe71483f88d7b106441e452b8a5610e2356c1910d590dc61b88d4c8d7715dc6a746b987ae0f8a357c297114d185630a88b88b8b171445f46ad897e1aa2355c29712251aa62be8cf705bd1a9e322868e8d4715941e784511c6a1682302c3430c091a761b885a08d37139425e859d0d2b37bc16f4657882a0822222c4450cad1a3616488348d1711342278a2689af11c426b420d841a17a423e4353861a0d4a312c54f0c49182e2a7860a8817102c20683a108b11a0e31f868304151a1669b84388d0703ac05b4679889e177a0acc3cb02b119ae14e82a510a50fae44583eb1109176e14a866a86a70f241a945a38cf2168c2ed89c08cf326e44f28417138919de0328063025119d61d588828ce710644434671902e0b1443b466f889e1134451460d8c1a2202335c29f11bd15862af8561121d19a621585868ccf12c422a46618c2a0a5c15088d88cbf12ac25386598746))) (q (ReplayFast.packedGroup 6 0x1d240604229889e0b5c6f84221878e173403c421f884e041210ec1310d09081e2b6868883ff07cc1bb81a883fb17fc15182a510fd07ee0fd8a5709d629620fdc4e509ce2952069c39500c6034c0fbc011153907ae23984208393153c2a889ba838736bc1f441bb888203520d9c1230b0d06a612682bd0435061e3708d2a82f31a8417380fb00d5016e02d84a682ef0b447114175915e225c1a188b682e71ac4308864f0a560ada0b2c0690e05058e1b08479135d0516061809e81c7038c2f1404d8186013404d41338b721852085c4630bb210da084c44d061e10e2077c36d051d035e1d58504819f136467a40c189b608ec28f40bd862a102205dc78905cd028e0888423012e06ac17380a307ae0cb420640a3814602be02980490251028e01680f30c65025e12886ba806b00d46058c0503ee3022040c68b147501e629d8549051501de5e88bd50b362f12030c41f0679017e325859c80b7151c29c8288806b00d466081fd191500d60ff81fb190d002620c841b1321000e001800917c9000e0678003001300240eb8b7c800700245be8be502122fd4001803517de04cc5f0849d00ed00d65f2810917ea14540018395152a2a5c12283c103663452001c00300b62f8c03f803480b7016c5f6800302122fd40998be103d6362c3ae8bf680b7000c04080359b160182001cbeb00b604245fa8a97152a0df406b859100be000c72082dd048e2fdc5f78501006a2f8406081c3093601e45f6839d17e60c1c3d5840080f300245be80bd1b82372431c83b303920ebc22f8be906b60c5c2218172806b07d41be800916fa06ec5ef820717c600d40bc80a28007018402f8591038604245fa849917ee017c11d81f500b6025c5f7800300f1025e1be80af015a02ec1c98bf3012e2fb2001c10917ea00245be80030805017e0048b7d02662f8402f80db8f16358a06bc10917ea00245be8a9701ae0914289833503a206745ef40d780122df42e8820f00bd028e0a28bf309a605da04bc2f7012e0874313862b1bc634a4051826f01b606a406b40a3825e1e340ba407985da2f9a02dc0a317c2120c0848bf501de39045fb848f17d60c0c02d8bef0a2a0e1c6828395048606cc17e405b81de028c5f0800916fa016c120820703762f7a02dc0bd02122fd40778e4117ee028c5f0848f17d6120c1818bed071601e4115800916fa2f8c0bc84d302162fa417f8d03011e1b640458bf303ea0aa402d85fd17e2125c114410b87160bd4153822081df028c5f0848302122fd4085850d17ee123c5f580ef07422fcc17684008217042424184c717e903be03480b1004a03ba051c4830012028c5be41098012061a06dc16302ca042203bc68117be087c1d180db00ee042a10fc0cf091507ae24c848a803b03442858399003906ce1e0843f078506a61428400830f07745be418385da34d20adc38d02b505de1ce8bec826706fc5f281c509a22df2074c49f0946152a03bc0e9152e2a541f28bf3030a061c1fd8bf1030600ac00a80ef17ee2f8c1138077017a02ac1cd8bed09a6016c6878b7c80b711841c2805b0b16275c1d984530b6503a6015808e813b095c320864c80c3002404e8b7c806b0e3c01a816502c62f9c5ed82ed00c2120c0744061871e0184074c0cf017a091c08e850117e20fbc2308973035101862478be1050a044a01ac38f044e01dc01a8061091e0992030c077044e0e3c03080bd134500d603080bd1d7a390c0d985bd090605da001c24503ea1384060831f152e2a541ce821f17da37043138de306a20abc24d803517c6089c2698269000607ac16d813317ce2f7407487aa806b0e745f68dc11c86170c05e8207006a2f7a157c435023e05d65f181750553089c38b421f890600245be821f04cb028c5f0421f8906123c1548bf6800b001410f422987fe2f6a05ec0bd00122df20b0c07d0217127408f40a5840e0912051c68100bf07445ef4009801213c45fa4009814a2fac00482d317ee2f9c02f8be505f6049c5f48bf102162f84139811b17b60fcc0b082650bce390c11482af06fa028a085c50d09320c446a484c4814b03240858be1014a005c68742d380122fdc06482d300be2f92169c2ed1c81042e0648db3090d04265ed828517cd036e0ea8bf481af042c5ed40a5893a0f8407740a38906122427e850d17e902760e28be0812f0fd41f78bdb023a2fc203ec0c90139017e02f81bf17c1017e0048bf709321a040e58bde80130e7c08d8bdb00122f940df8be1071e032417c8be9055e18ac6e48d290c72036c03181090216035c0b1807d17e602940588bef073a0b4c04b4009873e0e3c17d8be9055e18ac3168dc91a5235bc31c80a317c208ac247827700be002408440a385f62fa406480a301b709bc0f440a38192036c0858bdd014605840b1807d1b162f9c5f982ed073a0e5c2c48bed17de14040e4439f8be20fcc1cf44f189e201240e98bde89e3071c0e98be117be358c0bf863289c7018c058439f824e2fc20f4c4e31a1d051611381e9028a13c2183c307073e0e745fb8bf305c61002183c3071dfd17c608d8bda8ba32a5c54a859289a300fc243c1b917bd100e2cd8bf28803166c5f343fd8ba226a21fdc3fd07f6152a1f2c401080635521aec2c30d190b4e1b0835d17d909961f9810a82ef05dc1324031816a00c2110c35d0392134c31b83510441) (q (ReplayFast.packedGroup 6 0x354c350803b12a5011e1de8d5d0476169c26d82150e92070c3d584c880770a74461403789e602c2009c25306b1000e01b80030026033419781610492034c023807b0075011e01b8003065e004c06684e280270cbc250816100c6147406581f71a1d000e01b84a102c2021409b83a10006049c3e64003810a02ac250803702c204dc28e805d006e04dc04280ab0742058400984a10a3a343c0238d390a2e1644001400f831e0daa001c1e900da002c022837304920b9c0b0812701be168c007800304c600e4673816319b5000e0018c2e801f32446018c8f1926307c0078c60812714bc335407d900a114440140138942058468780130122147402ec51702ce14b2021c29711e100f625d8a530bf2296201dc063016201fc0108211006a1b5a007c149007a17243118361001e0bd46738043192d00de0b0804500fa00ec0658589048a343c2778011008e0bec0938036807319bc15a88ae806f07d4031823902c2128c250800b072a0e6c1d0832f09de046c176817102ce0a2c03c80e701ba057401c85a300ba00da01dc07d008a1284124800b02c2018c01d82850502068c0648121024e343c09a813b0022004c058839507360e841978093026603a4236843d07b104ce2c7846c81270bec09980e905f6024c6108c4d1916333c6668cd104c611841f888a481270bec18180df0886024c01c8169039632541188c9c8607168c0b4c1cb193104ce2ab85a316e900ee03180c91a1e004401d832f016100ee124800b02c2049c09d82fb024201f408d807901ba128c145853505ee1284177804500da021409b83a102660dcc2fb8211006a07f437d85a302d2185c01d8141033620f4302883a806f00dc672407d80fa04ba17ec5ad069d08060d6820085f70bec25f858313d50bee4fb84bd0b05058e23c85848007000c61581631851002e02580c91a1d001e21980d8800b002c003800485f304c435142358a860a2a118c3f108c222941518a3082b708c411a884e806f30546748cd7185e338405c822d006d01d603a815a85ef15d416d42dd81ea037216dc251051500e662b8c5b17fa30dc60b8c5f001e316201bc039006d0b4e39c898e858715c46a942b785820af43e242b588a22292024c04905e10abe1d5850885530f44030841f02ae03d417f80d4849303246d941b18caa066c0d886b704910a6e25f898484f3015c13c403786be00da134c3d106ad00de1bf803684931494134421b854a1cd20c5c3b70a3d062626b84fa80e301c410d40fd8a7a14d407e41858b620af416587de82eb0b2c1608866826714f407ec5430a92062a07cc5bb0f7616ec160886a817b151c29e831f082610a420f808f00d2094c0c282570cbe12c407e80f90ac202f40998919015a1a9c23d4133882610a420f806904a6095c2a3853d011e061432f84b101fa03e405e8561063e11ec3478645015a0a5c45740ad879e02b207cc5470a7a023c32f841309620c7c07c855f026615f43478175054621620bac175052e21a20baccf105ae388a07cc55d02ea15342be869101f2231c42b817d857a16d207cc5490d5e15f4348854d08fa0c2c07c829710ce1d0c3dc41758d562242099c55f079e112c2be86a707ed03f620f808507421964034818904ae094c215841304920c7c07e85f7026627d44e788f30ad60a6a099c42b13b503f6214842b13c902f64878297114902b622883f680d303f4214841f085601a404280ad01ea04cc05e82a9082605d4124831f079e157c2a6845107ee191c0be864f0d0e1adc20784cf19d90aa62098175138a157432c81370826113415489cd0baa271a154c325138e1ab441e42a78aae0ad20bac9cb063e0a9c4f040bd93ea104c124831f139e0f3c05e864b0aca0fdc3238a4b0a9e171a05ec085015a0e844e786590826159418f844b03ca152403481750a9e17dc50180bd0df905d6124831f00de0a6a099c085074202b432c82490a920c7c0348175017a096437e806f0bee04cc2e282a9134222b432586db0dc60b0c6f842a988260f3c36d829b12da192c4d38a4b05a211c41f141338b3204cc3d8897e826717dc209855f02660a6e1e7844b07ee191c327868719de133c26a8cca82eb104c124831f02ea0a6c2a682a9055e157c1e7844b07ee191c0be864f0d0e1adc67784cf081d0abe209844d12fe0dc4168894485530c7c4e582a78abe0f3c22583f703ce19743c0429b939e27d422583cf0aca07941fb898f02fa1adc2d082d112b505d6209831f02ea293c518864b140215940f2417588260c7c1538a2d134a11442ae83cf07ee191c3278ced05360a840ba825112490a9e153899d05422294128829b121d0a9e2a6841304920c7c2af83cf054e11441fb86470d0e11c44ff42a78abe104c18f82a683cb0f3c0f242a7879e11440f2c65103c903f607e8069083e021405680f500da0e8421584131386276c2af89d713a60a9c25886a9031a064c0598888854f275c4ed84bf0a66338c269806f199101066138c750082304207ec41f054d03d607a80fd00590a9e21480d883d7158c0f5421f887a087a0f4c0cb03d10a3e22086c484df08ec3c34157883e1e9a063c4db0e3901360ab804c80ab0f4402a4051818e0142134c2bb0e49099626c85d682730bfc18280c481b3270c22789d0808304e402080d884830c3420d834882b304c40ac422b8a32) (ReplayFast.packedGroup 6 0x43c08d8058829315d408e842f0e7a0a0a05ec4b1048e042c05e8105820a13cc176851c820b00840b780b0817b042c1238575004212c4177813309e6016c0d580bd022a03d4145832b03b502f62ba80210216091c25882ef026613cc28b8591047e03040b38ab7054e027c0038061017a075408284a50b02024e6c080d90af6024a09cc60713c1024e0ce8093182630b40a48c7a817b15d408e828b03b604e405e428584a20b9c3c58288850713cc19784a485030084058426b858e1f5a02dc57500b509a608e828c84c71b4450b42558a920a0c208410b854a0a6a06fc5750e45035622080df020a035418980f481bf11041e9810b01ea0c5406f41d588ee151423a80f5020905a64e384171375016602c816880ef01dc0ea866a80ab015412a42598af212fc2d74255863209a2129c2c71a8d091e2bc82fa848309443914239879e114405f4231889e1a72115c2cf0d3901c61e480ed00e2082a097c2510d4204bc695421186ba19c206bc4e501ad080608488f312a6080410887f702e227944ed817385820b5c330844d026205ca114c60b13e908460b382018402042614e8209042208a4084800705462152084c8e30e1623a43e388c311ce0f2c0988108845305c4104418b89b2062a10ec41d04d108460b38209853a0a9446940d981b2113422889c4818b1394062420191e60a644c6418f831e1faa0e7c1cf11a6073c16b893283f30a7c44641f7861603ac19f41f18972279a0f4c0ff0671079607f86a081a71164069893283bf091c10841c3889611920dec673111503960728128836b277c20c89c8831f1fdc20b87ec83130b2c30f403b80760b72003c03b000d05ee01d82a881eb00ec07a416b807608aa051c03b0145038e01d80e282d300ec29f416580761b2a0b1c03b0ef1058601d8238828f00ec3a4413b80761df209bc03b0df904d601d8258826700ec698412f807609aa058c03b016100b601d802c821700ec1ea40e987121f8c166883481a70aec16087e2819b0c3412085210a4610ec0fc40cb8aaa033a032c0651309032615e8608815b02b416f40c58b6e05ac28340ad840219b2033c9c10dbe27b2032c2a11119018e23485e90411017618981ba808312cc0ef403b807634f43a780ad08b600ee3b0803b02e2017402083ed09da10bc2af83ed0eaa019c031876d053a19dc0758065072205ec34c857d03ba071c5d740658e0a1dd427482cf0189010602e803b00ce03242178041053a019438481d7038a1dd41768ca281930a7437f82a300ce025c375405d819202b402e876d053a03fc350870880bb107c02e81b4819302b41f6876d053a03fc35086fe818b113c1b383e709721dc2032c06300ce2ebc0328b8b007606fc13b8bbd0e120bb43ba40bf85820872056c1710075024625a851080d313140de400587ea001202ec0ff0311015e16380498aa20cc2020c74f082e1d2a01dc5db09f100de0df8b9c8037081c263401788de12cc0fc40138c92207c16687bc801b15ac114400780360d642a480ff0166001c02b80c4800f001c00d800d083e104c07f83590a92163401d853d1aa61a8400980b30aae110c0cf8049002e01a401b82f308ae1b6c020805d010a12fc064408593e212d44f6405d9a96192c023cbd7038a32f2020c2bf05821e9414e87ae800f03fc00380258d420b92003c4b1001a107c20980ff06b215242c6803b0a7a354c12a86a1002602cc177812f000e0cec05f87a31bce024408e86db004a0b5c4748041089a042c1e283cf122d010636d8921121a113c1e2402588ae104c01288e9008211340238c74808305741ed80d90081011e226813107ce1f42012c47f008e0364228844d0262200a003c01301fe1a841ac853d1aa60bbc09784b10a8e001c26684c90a1a12ba003c00d083e104c07f83590a92163401d853d1aa609543508013063e02f414781670122115c097811d004a006416b8047000e11fa023cc6504ee30ca012c6db004a192c48b88ff12420794498402588f6239c34c81a50d1e19141a580ad121d006e00d83590a7a354c12a8549002603fc0598199005a0a3c0128139088601742d384cd008d01760598d8502de013c07e8344808f03fc1ac82550036004c0598199005a009409c844301220034209803b0a7a354c35085a705de0bec0f8812f007e08e41d1832b010900961ac854901fe095400d80b3001a104c01d853d1aa6151c2a186a10aae009401b82f3008e146417d805d03e200fc0b3809105da021604280cb172e071463540cb85560ac438d81fb19b1021665081c5177501762ab83590a92150c29e85471aa6006c07f80b3004a1a8401b82f304920fa2023c0ff0d42155c1ac85490a8614f42a38d53003600941728557006e169c27b40378a8e14f42a18549021a12aa012c4cd0992169c0b780370f55006e00683590a7a354c2a385430a9203fc35080130aae00940a38069021a006c11284cd0955003607f86a1016619dc02380a9001a36cc094404781fe02cc1ac854901ba041422083270b1a00ec29e8d530d42004c2ab805d008d015e02b82f080bb017417d830b031a0214064c29d11d5021624082c1053a1f1a02ec057033e014617285a6808f02cc02b81650a8e14f42a1854900ae06340cf830b13da1fdc023805d0962030417d404780a2011a02ec2c1090100ee07f83590a7a)))) (q (q (ReplayFast.packedGroup 6 0x120431889be807b28745028353146d00c616682c50fd1009623780198a9e37a2000c019004a35040b88000800f107410e82ff00a900060008d3d004a001c2a180b7000201b401e823b044a00146c7804d0186132401880b1065e1c4a01ec5431a5602dc029803c80db001c00dc4cd003501ae05d82e7007b01ac04b403189b236741b1851a800f000469e802505ce00043978001004a094405d86a105ce156435c8007012e03cc0bf802d00421d8c39086c30eae1d34160862e804b080469e8000803b104408c840680370bec00f400182ce001c000801984fe00fc090802505dd0006000801905ce34ac29e80a7040100660008019016e14f405380308033000400d8053024604542c38005003201ac03982008033006c0008053000a0bb403583e8800b08940b54001811a00041738005040100060028171085e0004350801c8003001400c8171085e168c000801b02de156402980e102fe047c0378499033e0c9426d821501de013a00cc005003200c63508171085e007200cc115003608ec06d8005096205c417681230b4601cc05c88f3104e1f1c47488e5059a091a002c06d02e2001408680190036130c01880ac803306244e581c90c1e2782002c01b0112001417784131a920b92002c4130d1214f405b80531a92358c0c684c3096208bc11d850d0a2a379c176819f0462060408a87c3015600ac705808f007a00141398277038a2e1a002c37d018200641ce815d038200141358074800b001413a87951862093c61e8c3f016a08b40a54005993e32cc113800481831e4c13a824f09a630e2044c18d003602246a486891ac614f405b80ad022a0304070c0e1037e07145de40e1975e075c65140c1896208bc176803d017302e413b827318a102e61d68cac815b352402840898036130c2bf803101c20ec400d84c3006215fc0708d63031a05c4258822f1b0a0474044803c800b301c61d8ca9016a0012044c0f703e900f641388eb015a230a018c01b047608940cb819909b605bc091813b016e15242a1854701fa0a1c02780b9042a0db41b4832501120c2200dc01b04fe092400d401d8ea204a200dc1b3003a006c01880b3099a00f4060423d8c2627d2018c1b30036007401e84cd0061006e00d858684631b0418d41f581b207020d9c1b30af205c421741b3803a27d44e589bf085a27842098381129e159411880eb05ae1a8447740e18d4209443c581190519007600e808d849209fa00ec01d011a0b9c05e40c182e2048c2d18bd303a23262046c01d018215e4052803182e210bc2d18bd304f205c40b78de7048a168c2178c1517a607d4046831706b600c2046c5a3182a2f4c1368cdd0b7e37dc046823d19ca0d6c1de40a58af2133200ec2630366007417d816f049205c42d1842f17a609e417d82ed014a0384372895284f3075c667426d8b4610bc60a82d917a5098e173801d040106ce266801d803a06ca12cc1c5197d061e0eb81d1038a320200ec01d00db02cc0918186803b131c2b68689031a12c42ac817104c608bc09180b70d4215242a185471ac6007403684e104da19f428389e304b21fd2136c6650c9e0b7c4e987f1138e27743b9894a80db379c2b684af00da09e41b984470b26083c26f4263898e15b4131868881730c5c246836f068901d65bf8bad01722e145c78ba900ea2ec2135cbb5045a2e9a0d9c0a70a7a06cc05b426385de048c01240818d1628bc228808084b32544478817313b104360038d3d02e2272c4df841513c1007600e85e5072a0434257425588e613ac31483ef0921091e2af84191a9507c634981f0842f01fc03d8216847f107c1e881ba831f15e40c741338266227420c889e819b14f412a408588360332009c0130109036e11d80da814715cc05141f18a9e1a920b1c57702c506260c482cd057e1f720c4c83305821eb20a4c59704d6165c49b414781fe1c542c6414589ca19f435887690a0d04ce20d84171149016e2fd805a809f136c027826e81cf187413140e181ce038405b4105820a21b415f881e821f013c109410b89ba0baa030c41f07a2110402e80f500c104260c487a905921eca038c2cb00e1041615e82c910610346151888c8183000c05ec579021102ae09982ee813f048c23640098012267420b8992809f013c10a404b809604a204ec2490251024e01084b102d501e61dd83b5016101de03c84f480b718ec51c4059854622ca001c003002712fc0f84003821605c40018021028e042c0b3810b048e12c428c800300b2016c254878b05ce15d42528545059e01dc1a380d9002501de224801280b700841ca805a80b3091c001802100b209b41dd80b080b3091c08584b10a3215d4142819d00b2000c2bc8397072a096425285450de2074c3354059800600840a380030042016402dc0d101610166123810b096214640018059059e001c1cb833301b2059c009c0131be50166001824700b209b41dd828080b3042c12385a7000e059c2ab84b10aea000c01080ab156e13cc1cb83b5072a0ccc04f84a5013a11d439e80f5023a024a001c247021612c40828002802712fc0094003821605c4085824700b20bbc11f8021000602c202cc10b02e202f2001c10b0962091c0608575050a06740b38579004213cc28b805b09b2051412c83170292000c252873d022a0162001c3a10656000c03b40598e7a) (q (ReplayFast.packedGroup 6 0x13c38d405385461bba004c01f004e0044011819f02ba07a417183410011013e20c87290f0a08e4363404583ee012a013c0270002009c0b880450af2013c15183ea808b007c0038045009e153c02e80530379017635e87ef108e20bc11c884280a7000c3128138809f007c02280030311012e2a781ac808b059c013c027003e01ac39d4007800e041c030825703561aea003c0070295009e087873a801335040048003003e0a9441a819101d2119a00fc0270002009c00f814705c60d042ae8d4105ce0634001810b01e9007e0138001004e1a8407f8d4105ce06340758003003e0b8c1a081490c1603c200fc0270d4203fc001804f05ce065c00f8009031a03ac042401f81e6014c12885590e5e038c0b28249003d00b603f807b0429009e39d81710e76059c022873b009e012c013808709ba085c016805d066e1be40b0832f03b60e94066405d810e3614016c4dd042e086410980951b5e058a013c04f008a012c0168111004e040404e8413031a000c0648466805b00b404384dd047e110410b8315022900b60ab832d083e04440138181015e00b40d581628097013c0018579009604cc02e842f1932000c09d405d809604cc0c6810d09ba1cec027800500060312025c0450e76013c00285790096021c26e821700ba11042ab8593024e006a02ec05d0171012e2ab804f000601a426e8441009600fc00f8592817311042ba80d480d31cec02780050006012c10780f88097013c39d818d0006012c2098467082600141778003059e0612025c04f0006115c0b58ce7054600e2022c73b02ce012c022808702b6361426e8213086a07d2025c04500d21cec0c6804b0826059c09440458e76059c0348579009e000c0bd873b000a021c26e8045045e04d40d040458b4610bc64c80b9043201140e68bd280970604025413580061574099857d0d2e16dc2f084e70aba04cc2be8699034a1a44349813480d301a469f81570666041c36c8143010d01a639d816702f61cec02780050006021c034822f031e06861518892831f15740c7857d0d2e16dc2f084e70546223a0c7c55d0a9e104c0de81b509ce117423785e104ba19f43438665078e005c18581ba80d31cec0bd8087009e001426e85790432084c022806882f71cec0b3816b0aba063415181c882d70a8c0de41298aba04a209ac54f0d4a078c0ef4129800615f434881c10391002e0058128822b058c0d5817a81ab075432f81ab01a9041e220810681eb034c6a5404f809e045407a875b0681045607a800101ea043e173818d0d4203fc0758d410006042c042c55d0d5210c4042410b8af21c9c11e847100320b1c0c74085810a0a944cb40f5809e05c439d40df8d020a32027c04f04a2037c19b800105c5037e0278d410d4203fc1288d2b0af200042d1818d0006034c23340a58932037a042c1af090a0a944cd404b8222050c05781350e1900ee088841f02ae13240b5832d04ae04d401d80f50095013e05281b309b6042c02781a10e7608ec0b780790dba02c2027c0a5000602140b380871b12013a085c0a50342043c39d823b0b4e045408584990345043e087808702ce1cea087c4db0e7608ec0b78d8902ce043a0d9c22502b906862bc84c8809f05bc027413b8266153c38d825f027600e42af81b2821b000c09982a3021906060118011034105261dc8777029102162bc81810c1a021438041f581fa1aea0c2c1850b960e0a08ac4dd0882042c0af85430a8235f41348115052103e6043818d01f2031623380c5070503e6043818d037a04e430580f9059610643f641f38c1622420f8c6f308361bb20f1c25f0381077e45a85d311510726001857d0d2219941d3875f0f7e0b0443741c18c7a19941d381f30ebe149c165826104161ff20d9c57d0d260f1407c86a4835b1a94294801882bf14dc1944133854604ca0a1c02b0bdd03be0df815e818b157423d8d4b0d2e03140c240db8a9e065430040c7889e2002043c0bd05ce021c39d409b8a4e02fa003c00702ad021e06380bd05ce05d406380bd02e2021c17382a31176000c0774087817a0b9c063809b054622643de881f010e15344368143035a036c0f08890818f02f406382e701930a8c06441998f6e0b0443240c782e202f417380c700060a8c44980ef854615e42a684cd077a03bc1aa81cb1929031e04d80bd00060b9c151854d0d4a078c40b84ad1121026e13780c702de026a0bfc46f03c607b42f683a6821b11ec2a6869102fe043204dc5a5013505d60ba850e80e30934038418982121c6a02ec3d300b9013e11d804e8303086c169417f8a9a1a440bf808501f207c20bfc7b50e86218a01ac4cd006905d616582bd0fb501a621a806882d7055c24e86ba82bb0a9415186e880770f4420f803a80130a94004415b8df2355c08f414b87a2107c2bb81110815036e06d8204827705d43dc410d8f6e1d0c43240c981922182077c675111503861db809e81b7072c10140c3851a046435040c180fe01ec05481de8177107c19f40b582b626b40ad80b4817310bc2658cce816b08cc41c40ad83220062055c999058e1ffa044c0890fd20b0449f4097942228543b98a18811f15942b18a32811b153c13e4089858e0aec3f0407588de01b2037c00100ab0b8c1a04031806220e4018805480db0c342f5846880ab0b1c3d7403d8d4a08dc01e404d8c16) (ReplayFast.packedGroup 6 0x1ccc128802d0f4208943a382e302ee0a2c0888782805b008427280d70a0e1d9c11784dd0059007e0098023001e00243ce801900220b9c0cf818d0e66008403e87a1044a1d1c15d860b0f3d004e00c801f00260b9c051872e802700646a0801f04a2003c2ac800900261a8407f82e7000200d401b818d0112153c0184037887e033c02a8de7031602947124035801e006400480011a820b9c0c6808905f608a2018c067011a00f4238823c802700646a0801f001e002401b804d031a00c435080eb01fe00ec31a80570026019c01a806b041a02aa02bc4db032e10fc0af811f048100ee0078009009a131425b868109ee07ec65f8259037e2f6401f803a806301340c680370032350400f800f0ab2002402b80ff006101561db80e109b20c8a018c03100aa13fc1d28399013e10fc01a405580aa01cc06784d900e23892039c031006b004c01a407181161864264873e80d7287452a80751409015625b84c5016a090c01d401f803200dc02a80190d4203ac00780370012350407f86350a9e022434f86a51a6e18fc00f85a30415017e0df8cd0807713dc01d40578d420062026c2e7003100ee0fd8cd2806f000400c401f8ffe025c4ae40198012003c3b1800f0012225400f8171001e002444a801f0012003c00c82fb012621044a9804d13e9007e0078009003d0066004800f00322252013c2d1089a056409881b080330064007805e803f0a7c4c64019803e003c004854f003222e401b85a702ce21d401382cf0f8a22443058743031a1ac41378e2301fa36bc35d88ac806f20840c8806b03e500660b3801f001e002400c823b09b6009c6c680830076064c3058977102200dc0d48d33029d00ee00285a7059e00ec0c9860b12ee204452382f9146d006600c80710326182c025803780ae204200cc071032600dc03881930c16192c4bb8811148e153c04d8018803f002400f800f1129007e007801f00bf00242f981930c1607f200fc167003d00de20f8036809303b4024401f801e002400f802700be17040c9804a80bf003c004801f0fee003c004854f004e04fc0a981930446012c02bc0ed1439007e00780090326009c2a7860b0ebe012c00c84810c8e19f435880eb0a42149c18588110176192c02b80bb0c9605040cd8df1059e01cc02f82af003e130420489cf08260882039c96d017e28f202fc05f0a061192038c5950ca5015e4bc8813017e2922026c1e1049a0b242a782ad0602036a022c44d017d00de0228480801f15c4344800f000215c4350811905c60b6a007c00f015200440118181009a015c69c8d0f023e00dc095871e80af0134007818101821d940428070809b003c16187651a7a02743ab400f8eca15c4007804d0d121a8400080eb03ca35042b88413084a046416d82cf00e6260c3f78057138901ce2a78a0913261fec50982c70c0500ae2b88d390d120464015404d8ae21a2400786a101d615c408c82db059e1094209800103ca3504026854f00e60e043f680d904a501ce2a785dd04a61faa026c37912fd00ce0158119098e0282015c25101bd005620a8094801f0b0c00780730ae21a242098d3d02ce222c0c98014801f15c434484131a7a153c007802b019200cc04a8876806715c405384b103260a7c2fa804c8057003c16180c2801f15c403c80a709621a242098d3d001e34e416185a702ce0b3c015803306f2221a015c07b00561a74227889d141e064c30540799a7a0b0c05c80730186031403c85aa818b0314064c887053e25fa062c54f0bea183a061c885053e25f205cc2c3013a278c27784b11116153c4e289490aca05f40a289e0813b02746a484130a9e00cc443886107ba183a04ecd4908260272019cd49082613bc258854f032602bc01982bd128902be307826107010276442854f136e183c15e8942813315c41ef40958c1e0ba41bd407d897a158c273817f0cfe141c0e580ee804b11a42f48656801f003c2b8868904a215c40bc80c2801f003c04280711a7a34e42b880a709621a2420980730a9e0844012829f0c1e221a038c5711a7a01c43444079853e16a2038c07100e7260c14f888a80e3104c03884bd11260a7c4c5407180e20a7c40b82c50ebe196c2e9888680e30844026c60b131100960128986801f059c00740338c16272a015c5630aca283200ac7ef138a222c4a480711371003e6a48001033a15c46a984ef096205bc08e8127001e34e4042803300d20bb408480b1006e047c00a802b06360264026807904ca0dca034cd3900e5003e6a48127024600040ce85711aa634f4209807705da0424007808708ae01a404a407782de09141774069807201a403e80ed0bb901ce2b8855500ee01ca04acc8903ae2e7a043cc1d03ae2e02007c54f001e06440c9860f103102160c88193102d01fe0e581d1170500de03f8187006e2e6a03fc1cb037207445d2407b8b3e0662035c69510420afc43a406981b20dd2030c195003101762a783cc80a7139c16a404f8966277a00bcdef002d00d6240802513620c344de4027856e254a00fc9fb1402256c3fc877313f9002601380a900f6004403f8023003e000c2bc819f00120b9c0ae805d02da021c19082450069002600f80270022008c0cf800305ce0024159871b054607c2004c00902ce052c00f80270022008c0cf82e70006013c029405d85461b3a027c2b30a9e))) (q (q (ReplayFast.packedGroup 6 0xd346a486d3043e0a4400289110f9623e4496892312360b2c1d581c2800b1a2429d80eb1a920a4410f80dd0da600a4012855b0b0e0d34474830b0aa6001448a87cf11fa020448f82cb079e33f449740058962001447a844f001200ba002c4e70aa60eac02980051a5d00a60758d490d1214f405b8854804b1a2429e80eb016e352442a80eb004a002e344853b05220374014834d1a92002c08d80e4804b352447186890a6e0d346a4803b003e161c25882071a9223b407687c7005e23840b6846f004a23a201dc0ed088a1f1a01bc46f00c1006e12d801a806b158c12a4033825a1112008c011178e0714658402f806200bc4464031800623ac0008299130900be001829511d5002e6a9842b001614ec06e402d8c5205540f5402b85c200ac09081cf195a07145e2402b85fa081c0894021800600840158902804300844c9402b80020a5444f40218532240a00ec01d1109006600188f2802b0d3400f400d801a000c100400d801a00040018021002a12c400c8855005615b410384130ace34f46a9846b003e221444583c9089e00bc016867f0cf6079c67883f904ea388a017c001000634f400f856d08d6222c22788550ace22340e5869b112100b628384e5112100ae26380148033006469e801e803300641038413085a10ac015801d0aa602ba015c003052a23a200cc015001a008414a84b1000623b4015801911d500ae33c817111d10066273846f0ad21ac435986b50cca07b42db8495092606dc2834015801a029c2b7801f0ab6161c20984550002000c0108669077e006400a8855111e221444584e70792113c33c86bf0d6209c4343846f11190076001829511c5005600680010cd200641df80a70ade007c2c3841308aa008400a89bb137a26e4020825f0c1d0056000866900320efc053856f003e161c2098455002a02bc4ee40158792000c05788e9009e277c125846f0039003600680150047000c14f829511a50076273856703de04f4359827308090056001887705322152006c003001a082447988d3003a23a401088eb0a9e01f400a820711d90056001842b084a238c00a801e803b000c0068209003a23ca006c29900190076216846b005a161a006c003041200844c6898500fa261c2b6846b130600844c2854f000601f44c3800d031a159c25e81cf063a2622006c003041226342b685670e6e02cc69586f701a624cc0e780fb0a9204dc0068df1003e1124196801c8043000c01088f11126008c000898a804300844fb800300850086015802f13c634f400f8e230d6227ac2a7802113160004449817d12a100be0108171131500b62b684c68057000c47882d712a1008e01182931125008e000898b0043000c14c88f0803f008400f88868043000c14a88e4803f000c000897f0532239200dc2a30027000c009401780062152009c8f3052a2252008c1c703ba2e9a007c0030179002600b85de800f0b840e7802e800b0b2c0034003800600243ac4003800a01bc00280110012003c009861b0046350400d80030059006e0048005001e0044009861b01fe350407580210059004e002802301fe003c01580090022004c09782e70492006c13384cd05f6007c0b489ec80370b9c12480ff01d60024209801b05720f1c17d89bb0b9e27b2015c011000a008c2ba868900121d9407f811905ee0b3c4dd89c706f62772009c0050046004c007824300220944266817900561882009c005004600442ba82510062004c310403182f20012008c0051a820042015c11707d1004e08c868880230014004800f0022004c35080eb005600b64058a35147e0ff417c896e8057000c01040238d420012010c2a5133e1ddc4ca401f999e075c5e9401383ca0012008c00500221a8401582e6802300142b886a100660b9a007c001000b00240028765001d0016004801f02ce0012007c0d113d9001e22680c6800b002400f8009000e0044002814b001e00d40ba80931a7a16bc01640058012001400880070b4e0b3c049801300b600dc0108133004628d2009c0050012004400385a702ea0b3c11d84db1a7235242098d8d0106004c5158809142e25ac51c813100b60f240a6401380b6004a002c011000e00240ba8005058617dc0b7805b006200de02c8a4a806302c426484f3064a0ea4232402187ce1a742b28a34802300240088035004200c201ac0591a7a292a018c0091a7a0bec2d78009001e05d4016c71b147e25bc4058a1b07960112010c14b0023002406880110041008e073841514350046161800913ba271c4dd85850701001e004801100ca05c40034011800e1d940104007800e00244ee400780120044446855d107e0b2400185311376001c12389c680230044010c00913d9007e0fc8984803315442a98884802334f4004801105862774004800f1376271c00a89848023059c6a48571001200440828d53001e34f4209801f00420b3c00c40219a7201da00fca17116620240248a2a803316d43588e23138d00460ce8167013215c46a980091a92048c08e81270032060c2c28010803315c411a80688027023c34e401180fe021a007c5510aa62282004c009001e006400980210e660b9c0c6879f00221e5c00f87470576182a00fc18d00421ccc0b686cd0582182a008c009001e006400982e7031a00840118011033e007c3cf82df0cca19f43318cf10aea) (ReplayFast.packedGroup 4 0xc3469e88ed0122007c25a846f0cc6018c6788151006a23ba009c009002d003e01580b680170d946a9400984b6008c002c009000a003a004c0150006104c005800f1a7a10b400988e9096200340018855000634e400f844b005e23b42b48009104e08ac2d34013801e10b40058d3d09620054006801f1a720a54445844b111e069c0168890801f006c0018855053a004a005c00f002600540018d3d085a115407b801d0006044c005401d80720a542268451121d002e00e81c70372002c64e401d997a074c0ee81d919062ec401f8ca4802b007414a80150002222200ac015003b000c473401585322602005c047197a00fc02f4009859200da002c587001a00040028009096235240b38051005e11bc40b8109015900160178d490b0e12c40028009032611bc0ff82951185002600480050b0e12c41038d49001624a40c988cb057a012a005c2950013081c000888e800b1a2429e80eb016e001400e80eb001500160b8801500120a5400240098d1214f407580b71116113c20a83c9000a1a242ad82071a9200241fc81e70cba118a004c1030d3a09ec08983ac800b35240b380290f82059c0048005005200941a68d491202242c3e482cb02e2008402e89048013001401482071a92241c07681670f9500160148553004a03ac344853b040e)) (q (ReplayFast.packedGroup 3 0x2c2c381251a72002c001811305c2073c008400b801215fc002853d0ade002c0038299000625f400989830b56003a009c02f1a72001c14c898708de00242b7801f000a002c4be83c9096214f429b80b701d601b4065897a801300140188d39000e0a644c38689084a007c003800500160a644be846f000e1a24209800508d6029c258829900c6260c4bd80330fc600540b98932800b001c0048299000a21da003c00700320a9400188d30002004a003c0030026002c4718017001a00cc3e3800111a6156400a8007019e23a401388c2800f000400185370a86001c0928688802f004c001800b001a238401788e31a72) (ReplayFast.packedGroup 0 0xd000a0004003829d0532263400280090a7a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25338 : (runProg 6 (evenMask 217) (s25338,get4 s25338 0) p25338).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h54 h63 h64 h76 h79 h80 h87 h93 h94 h100 h109 h114 h117 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u84 := (R u20 Z970 20)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25338 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5021 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1098 u54 54),Z5736,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2226,Z6931,Z2226,Z2226⟩,Z3531⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5350,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1378,Z5984,Z1378,Z1378⟩,⟨(R Z2586 u54 54),Z7490,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3829⟩,⟨⟨Z491,Z5464,Z491,Z491⟩,⟨(R u65 Z1692 65),Z6352,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2878,(R (R Z4324 u36 36) u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5590 u36 36) u100 100) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),Z6734,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z3119 u92 92) u128 128),(R Z4608 u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5206,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1139 7),(R (R Z5790 u109 109) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2274,Z7126,Z2274,Z2274⟩,Z3632⟩,⟨⟨Z298,(R Z5376 u114 114),Z298,Z298⟩,⟨(R u28 Z1407 28),Z6056,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2658,Z7576,Z2658,Z2658⟩,Z3874⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z5486 u109 109),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R Z1787 u36 36),Z6440,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2939 57),(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨(R (R Z914 u84 84) u114 114),Z5623,(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨(R u71 Z2021 71),Z6804,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z4724⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5256 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5828 u109 109) u117 117),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u126 Z2391 126),Z7221,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3713⟩,⟨⟨(R u71 Z361 71),(R Z5418 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u62 Z1510 62),Z6136,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u20 Z2684 20),Z7641,(R u20 Z2684 20),(R u20 Z2684 20)⟩,(R (R Z4074 u36 36) u100 100)⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z5521 u36 36) u93 93) u100 100),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨Z1876,Z6524,Z1876,Z1876⟩,(R u121 Z2959 121),(R Z4448 u114 114)⟩,⟨⟨(R u20 Z976 20),(R (R Z5670 u36 36) u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2079 u100 100),Z6849,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3353,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z1300 28),Z5898,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2459,Z7316,Z2459,Z2459⟩,Z3763⟩,⟨⟨(R u65 Z418 65),(R (R Z5443 u36 36) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6228,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2825,Z7838,Z2825,Z2825⟩,(R Z4240 u117 117)⟩,⟨⟨(R u7 Z722 7),(R (R Z5559 u93 93) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1937,Z6652,Z1937,Z1937⟩,(R u57 Z3022 57),(R (R Z4506 u36 36) u100 100)⟩,⟨⟨Z1032,(R (R (R Z5689 u36 36) u100 100) u117 117),Z1032,Z1032⟩,⟨(R Z2161 u46 46),Z6888,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3425,(R Z4977 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5036 u114 114),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,Z5754,Z1105,Z1105⟩,⟨Z2237,Z6980,Z2237,Z2237⟩,Z3568⟩,⟨⟨Z268,(R (R (R Z5355 u36 36) u100 100) u109 109),Z268,Z268⟩,⟨(R Z1389 u92 92),Z6008,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2623,Z7519,Z2623,Z2623⟩,Z3837⟩,⟨⟨(R Z517 u12 12),(R Z5469 u117 117),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1706,Z6376,Z1706,Z1706⟩,(R (R Z2904 u54 54) u64 64),Z4334⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5594 u36 36) u100 100) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z6758,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z4632 u109 109)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5222 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1146 7),(R Z5794 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2281 76),Z7148,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3645⟩,⟨⟨(R u71 Z318 71),Z5385,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1450,Z6076,Z1450,Z1450⟩,⟨Z2662,Z7598,Z2662,Z2662⟩,Z3878⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5494 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1791,Z6468,Z1791,Z1791⟩,(R u57 Z2946 57),(R Z4396 u93 93)⟩,⟨⟨Z943,(R Z5641 u114 114),Z943,Z943⟩,⟨Z2030,Z6811,Z2030,Z2030⟩,Z3321,(R (R Z4925 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5287 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1235,(R Z5835 u109 109),Z1235,Z1235⟩,⟨Z2401,Z7229,Z2401,Z2401⟩,Z3719⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R Z5423 u93 93) u109 109),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u62 Z1518 62),Z6168,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z7685,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,(R Z4100 u114 114)⟩,⟨⟨Z657,(R (R (R Z5525 u36 36) u93 93) u100 100),Z657,Z657⟩,⟨Z1893,Z6580,Z1893,Z1893⟩,(R u121 Z2963 121),(R (R Z4472 u36 36) u100 100)⟩,⟨⟨(R u20 Z980 20),(R (R Z5675 u36 36) u100 100),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u57 Z2086 57),Z6855,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3375,Z4956⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5332 u93 93) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5918,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u80 Z2489 80),Z7329,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3780⟩,⟨⟨(R u65 Z431 65),(R (R Z5447 u36 36) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1607 28),Z6245,(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u63 Z2834 63),Z7851,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4264⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R Z5564 u93 93) u109 109),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨Z1959,Z6668,Z1959,Z1959⟩,(R u57 Z3032 57),Z4554⟩,⟨⟨Z1046,(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),Z1046,Z1046⟩,⟨Z2187,Z6893,Z2187,Z2187⟩,Z3441,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5052 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1123 u94 94),Z5759,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2241,Z7006,Z2241,Z2241⟩,Z3591⟩,⟨⟨Z288,(R (R (R Z5359 u36 36) u100 100) u117 117),Z288,Z288⟩,⟨Z1393,Z6024,Z1393,Z1393⟩,⟨Z2634,Z7553,Z2634,Z2634⟩,Z3859⟩,⟨⟨(R u76 Z529 76),Z5476,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1735 u36 36),Z6400,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2916,Z4352⟩,⟨⟨(R u20 Z877 20),Z5608,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1997 7),Z6770,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3207 126),(R Z4652 u114 114)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5229 u93 93) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z1193 20),Z5800,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2306,Z7175,Z2306,Z2306⟩,Z3663⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R (R Z5393 u109 109) u117 117),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1461,Z6092,Z1461,Z1461⟩,⟨Z2666,Z7603,Z2666,Z2666⟩,Z3882⟩,⟨⟨Z609,(R Z5504 u117 117),Z609,Z609⟩,⟨(R Z1813 u100 100),Z6484,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2950 121),(R (R Z4408 u93 93) u117 117)⟩,⟨⟨(R Z967 u84 84),(R (R Z5658 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2054,Z6815,Z2054,Z2054⟩,Z3326,Z4939⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5313 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u121 Z1265 121),(R Z5854 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2413 63),Z7261,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3737⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5429 u93 93),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u63 Z1557 63),Z6188,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2732,Z7730,Z2732,Z2732⟩,Z4196⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6600,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4480 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z984 20) 28),(R (R (R Z5680 u36 36) u100 100) u109 109),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u121 Z2112 121),Z6878,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3385,Z4964⟩⟩,⟨⟨⟨Z194,(R (R Z5336 u93 93) u117 117),Z194,Z194⟩,⟨(R u28 Z1344 28),Z5942,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u57 Z2512 57),Z7364,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787⟩,⟨⟨(R Z462 u12 12),(R (R Z5451 u36 36) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1659,Z6260,Z1659,Z1659⟩,Z2848,(R Z4284 u109 109)⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5577 u93 93) u117 117),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1971,Z6688,Z1971,Z1971⟩,(R u121 Z3048 121),Z4570⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5700 u36 36) u100 100),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2196,Z6897,Z2196,Z2196⟩,Z3454,(R (R (R Z4996 u36 36) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5199,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1128 u94 94),Z5772,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2248,Z7059,Z2248,Z2248⟩,Z3608⟩,⟨⟨Z294,(R Z5367 u114 114),Z294,Z294⟩,⟨(R u28 (R u20 Z1399 20) 28),Z6036,(R u28 (R u20 Z1399 20) 28),(R u28 (R u20 Z1399 20) 28)⟩,⟨Z2646,Z7562,Z2646,Z2646⟩,Z3863⟩,⟨⟨(R u76 Z576 76),(R Z5481 u109 109),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1761 u100 100) u114 114),Z6424,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,(R Z2926 u128 128),(R Z4356 u117 117)⟩,⟨⟨Z907,Z5615,Z907,Z907⟩,⟨(R u71 Z2013 71),Z6778,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u63 Z3230 63),(R Z4688 u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5245,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1222,(R (R Z5817 u109 109) u114 114),Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),Z7215,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3691⟩,⟨⟨(R u7 Z338 7),Z5401,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1472 u61 61),Z6120,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u20 Z2675 20),Z7622,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3922⟩,⟨⟨Z621,(R (R Z5513 u93 93) u109 109),Z621,Z621⟩,⟨Z1817,Z6508,Z1817,Z1817⟩,(R u121 Z2955 121),Z4428⟩,⟨⟨(R u28 (R u20 Z972 20) 28),(R (R Z5665 u36 36) u100 100),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨Z2071,Z6822,Z2071,Z2071⟩,Z3337,Z4943⟩⟩,⟨⟨⟨Z87,(R Z5319 u109 109),Z87,Z87⟩,⟨(R u121 Z1277 121),(R Z5869 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7281,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3758⟩,⟨⟨(R u1 Z392 1),Z5436,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 Z1568 63),Z6212,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u126 Z2812 126),Z7796,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4216⟩,⟨⟨(R Z703 u94 94),(R (R Z5538 u93 93) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6632,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4492 u36 36) u100 100) u114 114)⟩,⟨⟨(R u28 (R u20 Z988 20) 28),(R (R (R Z5684 u36 36) u100 100) u109 109),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R Z2131 u109 109),Z6883,(R Z2131 u109 109),(R Z2131 u109 109)⟩,Z3412,(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5341,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1352,Z5964,Z1352,Z1352⟩,⟨Z2576,Z7387,Z2576,Z2576⟩,Z3825⟩,⟨⟨(R u76 Z479 76),Z5459,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u1 Z1674 1),Z6276,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R Z2874 u87 87) u117 117),(R Z4313 u93 93)⟩,⟨⟨(R u1 Z823 1),(R Z5584 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,Z6708,Z1975,Z1975⟩,Z3071,Z4594⟩,⟨⟨Z1078,(R Z5717 u109 109),Z1078,Z1078⟩,⟨Z2212,Z6901,Z2212,Z2212⟩,Z3519,Z5010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5022,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1100 u54 54),(R Z5741 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2232,Z6955,Z2232,Z2232⟩,Z3534⟩,⟨⟨Z247,(R (R Z5352 u36 36) u100 100),Z247,Z247⟩,⟨Z1381,Z5988,Z1381,Z1381⟩,⟨Z2613,Z7498,Z2613,Z2613⟩,Z3830⟩,⟨⟨Z493,Z5466,Z493,Z493⟩,⟨(R u65 Z1698 65),Z6356,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2888,Z4328⟩,⟨⟨(R u65 Z849 65),(R (R Z5591 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),Z6737,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3120 u92 92) u128 128),Z4616⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5208 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1141 7),(R Z5791 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2275 76),Z7139,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3635⟩,⟨⟨(R u7 Z304 7),(R Z5382 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 (R u20 Z1409 20) 28),Z6060,(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2659,Z7584,Z2659,Z2659⟩,Z3875⟩,⟨⟨(R u80 (R u76 Z585 76) 80),Z5489,(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R Z1788 u36 36),Z6448,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2940 57),(R Z4380 u93 93)⟩,⟨⟨(R Z915 u114 114),(R Z5627 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2022 71),Z6806,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3318,Z4921⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5278,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1230 u84 84) u87 87),(R Z5829 u109 109),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u126 Z2393 126),Z7223,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3715⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u62 Z1513 62),Z6144,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2697,Z7659,Z2697,Z2697⟩,(R (R Z4076 u36 36) u100 100)⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R (R Z5522 u36 36) u93 93) u100 100),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1879,Z6528,Z1879,Z1879⟩,(R u121 Z2960 121),(R Z4453 u117 117)⟩,⟨⟨(R u20 Z977 20),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R Z2081 u100 100),Z6850,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3359,Z4949⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5329 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z1302 28),Z5902,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7320,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R u65 Z422 65),(R (R Z5444 u36 36) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),Z6232,(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨Z2826,Z7840,Z2826,Z2826⟩,Z4248⟩,⟨⟨(R u7 Z723 7),(R (R Z5561 u93 93) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1951,Z6656,Z1951,Z1951⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4508 u36 36) u100 100)⟩,⟨⟨Z1034,(R (R Z5690 u36 36) u100 100),Z1034,Z1034⟩,⟨Z2183,Z6889,Z2183,Z2183⟩,Z3427,(R (R Z4979 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5045 u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z5755 u114 114),Z1108,Z1108⟩,⟨Z2238,Z6990,Z2238,Z2238⟩,Z3570⟩,⟨⟨Z269,(R (R Z5356 u36 36) u100 100),Z269,Z269⟩,⟨(R Z1390 u92 92),Z6012,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2629,Z7520,Z2629,Z2629⟩,Z3839⟩,⟨⟨(R Z518 u12 12),Z5470,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1712,Z6380,Z1712,Z1712⟩,Z2910,(R Z4340 u109 109)⟩,⟨⟨(R u65 Z856 65),(R (R Z5595 u36 36) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z6760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 Z3197 126),(R (R Z4636 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5224 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1148 7),(R Z5796 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2284 76),Z7163,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3647⟩,⟨⟨(R u71 Z322 71),(R Z5386 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1455,Z6080,Z1455,Z1455⟩,⟨Z2663,Z7599,Z2663,Z2663⟩,Z3879⟩,⟨⟨Z599,(R Z5499 u117 117),Z599,Z599⟩,⟨Z1803,Z6472,Z1803,Z1803⟩,(R u57 Z2947 57),(R (R Z4400 u93 93) u114 114)⟩,⟨⟨Z958,(R Z5648 u117 117),Z958,Z958⟩,⟨Z2044,Z6812,Z2044,Z2044⟩,Z3322,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5290 u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u57 Z1239 57),(R Z5841 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2402,Z7235,Z2402,Z2402⟩,Z3722⟩,⟨⟨(R u71 Z366 71),(R Z5426 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1519 62),Z6172,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2717 u84 84) u100 100),Z7686,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R Z4108 u117 117)⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1894,Z6584,Z1894,Z1894⟩,(R u121 Z2964 121),(R (R Z4474 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z981 20) 28),(R (R (R Z5676 u36 36) u100 100) u117 117),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u57 Z2089 57),Z6863,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3380,Z4961⟩⟩,⟨⟨⟨Z141,(R Z5333 u93 93),Z141,Z141⟩,⟨(R Z1339 u94 94),Z5926,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u80 Z2498 80),Z7330,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3782⟩,⟨⟨Z440,(R (R (R Z5448 u36 36) u100 100) u114 114),Z440,Z440⟩,⟨(R u28 Z1611 28),Z6248,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u63 Z2836 63),(R (R Z4266 u36 36) u100 100)⟩,⟨⟨(R u80 Z798 80),(R (R Z5566 u93 93) u114 114),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1963,Z6672,Z1963,Z1963⟩,(R u57 Z3034 57),(R Z4560 u109 109)⟩,⟨⟨Z1047,(R (R (R Z5695 u36 36) u100 100) u114 114),Z1047,Z1047⟩,⟨Z2188,Z6894,Z2188,Z2188⟩,Z3443,(R (R Z4992 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5054,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1124 u94 94),(R Z5761 u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2242,Z7031,Z2242,Z2242⟩,Z3593⟩,⟨⟨Z289,(R (R Z5360 u36 36) u100 100),Z289,Z289⟩,⟨(R u28 Z1395 28),Z6028,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2635,Z7557,Z2635,Z2635⟩,Z3860⟩,⟨⟨(R Z545 u79 79),(R Z5477 u117 117),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1743,Z6404,Z1743,Z1743⟩,Z2917,(R Z4353 u117 117)⟩,⟨⟨(R u20 Z879 20),Z5610,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u71 Z2007 71),Z6772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128),Z4656⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5231 u93 93) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z1195 20),(R Z5802 u114 114),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2310,Z7179,Z2310,Z2310⟩,Z3665⟩,⟨⟨Z334,(R Z5397 u114 114),Z334,Z334⟩,⟨Z1464,Z6100,Z1464,Z1464⟩,⟨Z2667,Z7604,Z2667,Z2667⟩,Z3883⟩,⟨⟨Z615,(R (R (R Z5509 u36 36) u93 93) u100 100),Z615,Z615⟩,⟨(R Z1814 u100 100),Z6488,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2951 121),(R Z4416 u93 93)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5659 u36 36) u100 100) u117 117),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R Z2055 u36 36),Z6816,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3328,(R (R Z4940 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u121 Z1270 121),(R (R Z5858 u114 114) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2417 63),Z7262,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3739⟩,⟨⟨(R u71 Z370 71),(R (R Z5431 u36 36) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u63 Z1560 63),Z6192,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2735,Z7732,Z2735,Z2735⟩,(R Z4197 u93 93)⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1919 u109 109),Z6604,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u62 (R u57 Z2972 57) 62),(R (R (R Z4484 u36 36) u100 100) u109 109)⟩,⟨⟨(R u28 (R u20 Z985 20) 28),(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u121 Z2117 121),Z6879,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386,(R (R (R Z4967 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5337 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z1346 28),Z5950,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u57 Z2518 57),Z7366,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R u76 Z469 76),(R (R Z5452 u36 36) u100 100),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u1 Z1663 1),Z6264,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2857,Z4288⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z5578 u93 93),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨Z1972,Z6692,Z1972,Z1972⟩,(R u121 Z3058 121),Z4582⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5702 u36 36) u100 100) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2198,Z6898,Z2198,Z2198⟩,Z3501,(R (R (R Z4998 u36 36) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5200 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1132 7),(R Z5777 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2254,Z7067,Z2254,Z2254⟩,Z3610⟩,⟨⟨Z295,Z5371,Z295,Z295⟩,⟨(R u28 Z1401 28),Z6040,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2648,Z7563,Z2648,Z2648⟩,Z3866⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z5483 u109 109),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6428,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R Z2928 u128 128),Z4360⟩,⟨⟨(R Z911 u84 84),(R Z5617 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2016 71),Z6793,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 Z3231 63),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5247 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1223,(R Z5820 u109 109),Z1223,Z1223⟩,⟨(R (R Z2319 u46 46) u61 61),Z7218,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3696⟩,⟨⟨(R u7 Z340 7),(R Z5405 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u62 Z1504 62),Z6124,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2677,Z7627,Z2677,Z2677⟩,Z4056⟩,⟨⟨Z623,(R (R Z5517 u93 93) u117 117),Z623,Z623⟩,⟨Z1871,Z6512,Z1871,Z1871⟩,(R u121 Z2956 121),Z4432⟩,⟨⟨(R u20 Z973 20),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2072,Z6827,Z2072,Z2072⟩,Z3341,Z4945⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5320,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1288,Z5874,Z1288,Z1288⟩,⟨(R (R Z2452 u79 79) u127 127),Z7285,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3759⟩,⟨⟨(R u1 Z398 1),(R Z5439 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 Z1569 63),Z6216,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2813 126),Z7812,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4224 u109 109)⟩,⟨⟨(R u7 Z716 7),(R Z5540 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1924,Z6636,Z1924,Z1924⟩,Z3018,(R (R Z4496 u36 36) u100 100)⟩,⟨⟨(R u20 Z989 20),(R (R (R Z5685 u36 36) u100 100) u109 109),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2136,Z6884,Z2136,Z2136⟩,Z3415,(R (R Z4973 u93 93) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5342,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1358,Z5968,Z1358,Z1358⟩,⟨(R Z2581 u54 54),Z7392,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3826⟩,⟨⟨(R u76 Z480 76),(R Z5460 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u1 Z1677 1),Z6284,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z4316 u93 93)⟩,⟨⟨(R u1 Z828 1),(R (R Z5587 u36 36) u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1976,Z6712,Z1976,Z1976⟩,(R u28 Z3091 28),(R Z4600 u114 114)⟩,⟨⟨Z1079,Z5723,Z1079,Z1079⟩,⟨Z2217,Z6904,Z2217,Z2217⟩,Z3522,Z5014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5029 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1101 u54 54),(R Z5748 u117 117),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2233,Z6957,Z2233,Z2233⟩,Z3550⟩,⟨⟨Z259,(R (R Z5353 u36 36) u100 100),Z259,Z259⟩,⟨Z1384,Z5996,Z1384,Z1384⟩,⟨Z2619,Z7499,Z2619,Z2619⟩,Z3833⟩,⟨⟨(R Z514 u12 12),(R Z5467 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1700 65),Z6360,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2899 u54 54) u64 64),Z4330⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5592 u36 36) u100 100) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),Z6751,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3121 u92 92),(R Z4624 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5209,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1143 7),(R (R Z5792 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2278 76),Z7141,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3642⟩,⟨⟨(R u7 Z315 7),Z5383,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 (R u20 Z1412 20) 28),Z6065,(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2660,Z7585,Z2660,Z2660⟩,Z3876⟩,⟨⟨(R u76 Z587 76),(R Z5490 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1789 u36 36),Z6452,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u57 Z2941 57),(R (R Z4390 u93 93) u109 109)⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z5634 u117 117),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨(R u71 Z2023 71),Z6807,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3319,Z4922⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5283,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z5832 u109 109) u117 117),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u126 Z2394 126),Z7224,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3716⟩,⟨⟨(R u71 Z363 71),(R Z5420 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u62 Z1515 62),Z6148,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2714 u84 84) u114 114),Z7674,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,(R Z4092 u109 109)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z5523 u36 36) u93 93) u100 100),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨Z1885,Z6532,Z1885,Z1885⟩,(R u121 Z2961 121),(R Z4456 u117 117)⟩,⟨⟨(R u28 (R u20 Z978 20) 28),(R (R Z5673 u36 36) u100 100),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R Z2082 u100 100),Z6852,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3372,Z4950⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5330 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1313,Z5906,Z1313,Z1313⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z7323,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3776⟩,⟨⟨(R u65 Z424 65),(R (R Z5445 u36 36) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z6240,(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u63 Z2827 63),Z7844,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4256⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1954,Z6660,Z1954,Z1954⟩,(R u63 (R u57 Z3030 57) 63),(R Z4524 u109 109)⟩,⟨⟨Z1038,(R (R Z5691 u36 36) u100 100),Z1038,Z1038⟩,⟨Z2185,Z6890,Z2185,Z2185⟩,Z3428,Z4981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5047 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,Z5756,Z1114,Z1114⟩,⟨Z2239,Z7003,Z2239,Z2239⟩,Z3575⟩,⟨⟨Z270,(R (R (R Z5357 u36 36) u100 100) u114 114),Z270,Z270⟩,⟨(R Z1391 u92 92),Z6016,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2630,Z7535,Z2630,Z2630⟩,Z3854⟩,⟨⟨Z519,(R Z5473 u109 109),Z519,Z519⟩,⟨Z1729,Z6384,Z1729,Z1729⟩,Z2911,Z4344⟩,⟨⟨Z864,(R (R Z5596 u36 36) u100 100),Z864,Z864⟩,⟨(R u7 Z1995 7),Z6761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3198 126),(R Z4640 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5227 u93 93) u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1149 7),(R Z5798 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2287 76),Z7167,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3649⟩,⟨⟨(R u71 Z326 71),Z5388,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1458,Z6084,Z1458,Z1458⟩,⟨Z2664,Z7601,Z2664,Z2664⟩,Z3880⟩,⟨⟨Z602,Z5500,Z602,Z602⟩,⟨Z1805,Z6476,Z1805,Z1805⟩,(R (R u57 Z2948 57) u61 61),(R Z4404 u93 93)⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z5650,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R Z2052 u36 36),Z6813,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3323,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5292 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u57 Z1242 57),(R Z5847 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2404 63),Z7246,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3733⟩,⟨⟨(R u71 Z367 71),(R (R Z5427 u93 93) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u62 Z1520 62),Z6180,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),Z7725,(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,Z4116⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R (R Z5527 u36 36) u93 93) u100 100),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1897,Z6592,Z1897,Z1897⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4476 u36 36) u100 100)⟩,⟨⟨(R u20 Z982 20),(R (R Z5677 u36 36) u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u57 Z2093 57),Z6866,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3382,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5334 u93 93) u114 114),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5930,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2501 u128 128),Z7334,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3783⟩,⟨⟨Z459,(R (R Z5449 u36 36) u100 100),Z459,Z459⟩,⟨(R u80 Z1640 80),Z6252,(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R u63 Z2839 63),Z4276⟩,⟨⟨(R u80 Z800 80),(R Z5570 u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1965,Z6680,Z1965,Z1965⟩,(R u121 Z3046 121),Z4562⟩,⟨⟨Z1049,(R (R (R Z5696 u36 36) u100 100) u114 114),Z1049,Z1049⟩,⟨Z2189,Z6895,Z2189,Z2189⟩,Z3445,(R (R Z4993 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5195,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u94 94),(R Z5766 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2243,Z7032,Z2243,Z2243⟩,Z3595⟩,⟨⟨Z292,(R (R Z5361 u36 36) u100 100),Z292,Z292⟩,⟨(R u28 (R u20 Z1396 20) 28),Z6030,(R u28 (R u20 Z1396 20) 28),(R u28 (R u20 Z1396 20) 28)⟩,⟨Z2643,Z7559,Z2643,Z2643⟩,Z3861⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z5478,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1756,Z6408,Z1756,Z1756⟩,Z2923,(R Z4354 u117 117)⟩,⟨⟨Z882,(R Z5611 u114 114),Z882,Z882⟩,⟨(R u71 Z2010 71),Z6775,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 Z3228 63),Z4666⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5235 u36 36) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1200 20),(R Z5805 u114 114),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2313,Z7185,Z2313,Z2313⟩,Z3689⟩,⟨⟨(R u7 Z335 7),Z5398,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1469 u61 61),Z6104,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u20 Z2670 20),Z7612,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3884⟩,⟨⟨Z618,(R Z5511 u93 93),Z618,Z618⟩,⟨(R Z1815 u100 100),Z6492,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2953 121),(R (R Z4422 u36 36) u100 100)⟩,⟨⟨(R Z969 u87 87),(R (R Z5661 u36 36) u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2059,Z6817,Z2059,Z2059⟩,Z3331,Z4941⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5315 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u121 Z1271 121),(R Z5864 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2449 u79 79) u109 109),Z7264,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3741⟩,⟨⟨Z387,Z5432,Z387,Z387⟩,⟨Z1565,Z6200,Z1565,Z1565⟩,⟨Z2738,Z7783,Z2738,Z2738⟩,(R Z4200 u93 93)⟩,⟨⟨Z683,(R (R Z5534 u93 93) u109 109),Z683,Z683⟩,⟨(R (R Z1921 u109 109) u117 117),Z6620,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4486 u36 36) u100 100)⟩,⟨⟨(R u20 Z986 20),(R (R (R Z5682 u36 36) u100 100) u109 109),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2119 121),Z6880,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5338 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1347 28),Z5956,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u121 Z2547 121),Z7367,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3806⟩,⟨⟨(R u76 Z470 76),Z5455,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u1 Z1666 1),Z6268,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2872 u117 117) u127 127),(R Z4292 u114 114)⟩,⟨⟨Z811,(R (R Z5581 u93 93) u117 117),Z811,Z811⟩,⟨Z1973,Z6694,Z1973,Z1973⟩,(R u121 Z3059 121),Z4584⟩,⟨⟨Z1076,(R (R (R Z5703 u36 36) u100 100) u117 117),Z1076,Z1076⟩,⟨Z2207,Z6899,Z2207,Z2207⟩,Z3503,(R (R Z4999 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5201,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),(R Z5784 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2269,Z7084,Z2269,Z2269⟩,Z3613⟩,⟨⟨Z296,Z5373,Z296,Z296⟩,⟨(R u28 (R u20 Z1403 20) 28),Z6048,(R u28 (R u20 Z1403 20) 28),(R u28 (R u20 Z1403 20) 28)⟩,⟨Z2649,Z7564,Z2649,Z2649⟩,Z3868⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R (R Z5484 u109 109) u117 117),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6432,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,(R Z2929 u128 128),Z4364⟩,⟨⟨(R (R Z912 u84 84) u114 114),Z5618,(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨(R u71 Z2018 71),Z6795,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z4704⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5249 u36 36) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1224,(R Z5821 u109 109),Z1224,Z1224⟩,⟨(R u126 Z2386 126),Z7219,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3708⟩,⟨⟨(R u7 Z341 7),(R Z5406 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u62 Z1507 62),Z6128,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u20 Z2679 20),Z7630,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z4064⟩,⟨⟨Z625,(R Z5518 u93 93),Z625,Z625⟩,⟨Z1873,Z6516,Z1873,Z1873⟩,(R u121 Z2957 121),(R Z4440 u109 109)⟩,⟨⟨(R u20 Z974 20),(R (R Z5667 u36 36) u100 100),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2077 u100 100),Z6835,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3351,(R Z4946 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5323 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z1290 28),Z5878,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z7287,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3760⟩,⟨⟨(R u1 Z404 1),Z5440,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1574,Z6220,Z1574,Z1574⟩,⟨(R u126 Z2818 126),Z7813,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4228⟩,⟨⟨(R u7 Z719 7),(R Z5549 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1925,Z6644,Z1925,Z1925⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4500 u36 36) u100 100) u117 117)⟩,⟨⟨(R u28 (R u20 Z990 20) 28),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R Z2157 u46 46),Z6885,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3422,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5345,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1359,Z5976,Z1359,Z1359⟩,⟨(R Z2582 u54 54),Z7393,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3827⟩,⟨⟨(R u76 Z481 76),Z5461,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u1 Z1678 1),Z6288,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R Z2876 u87 87) u127 127),Z4320⟩,⟨⟨(R u1 Z830 1),(R (R Z5588 u36 36) u100 100),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1977,Z6713,Z1977,Z1977⟩,(R Z3092 u64 64),Z4603⟩,⟨⟨Z1082,(R Z5730 u109 109),Z1082,Z1082⟩,⟨Z2223,Z6915,Z2223,Z2223⟩,Z3524,Z5016⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5032 u109 109) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,(R Z5753 u109 109),Z1103,Z1103⟩,⟨Z2236,Z6962,Z2236,Z2236⟩,Z3566⟩,⟨⟨Z267,(R (R Z5354 u36 36) u100 100),Z267,Z267⟩,⟨(R Z1388 u92 92),Z6004,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2620,Z7510,Z2620,Z2620⟩,Z3835⟩,⟨⟨(R Z515 u12 12),Z5468,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u65 Z1703 65),Z6368,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2900 u54 54) u64 64),Z4332⟩,⟨⟨(R u65 Z853 65),(R (R Z5593 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),Z6755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3123 u92 92) u128 128),(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5210 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1145 7),(R Z5793 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,Z7142,Z2280,Z2280⟩,Z3644⟩,⟨⟨(R u7 Z317 7),(R Z5384 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1449,Z6068,Z1449,Z1449⟩,⟨Z2661,Z7586,Z2661,Z2661⟩,Z3877⟩,⟨⟨(R u80 (R u76 Z590 76) 80),Z5492,(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R Z1790 u36 36),Z6460,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u57 Z2945 57),(R (R Z4392 u93 93) u109 109)⟩,⟨⟨(R u20 Z926 20),Z5636,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z2024,Z6809,Z2024,Z2024⟩,Z3320,Z4924⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5285 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R Z5833 u109 109) u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R Z2396 u109 109),Z7226,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3718⟩,⟨⟨(R u71 Z364 71),(R Z5422 u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u62 Z1516 62),Z6160,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z7683,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,Z4096⟩,⟨⟨Z652,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),Z652,Z652⟩,⟨Z1888,Z6576,Z1888,Z1888⟩,(R u121 Z2962 121),Z4464⟩,⟨⟨(R u28 (R u20 Z979 20) 28),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨Z2083,Z6854,Z2083,Z2083⟩,Z3373,(R (R Z4954 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5331 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5910,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u80 Z2487 80),Z7328,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3778⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5446 u36 36) u100 100) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,Z6244,Z1606,Z1606⟩,⟨(R u63 Z2830 63),Z7849,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4260 u93 93)⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R (R Z5563 u93 93) u109 109),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1957,Z6664,Z1957,Z1957⟩,(R u63 (R u57 Z3031 57) 63),Z4548⟩,⟨⟨Z1044,(R (R (R Z5693 u36 36) u100 100) u114 114),Z1044,Z1044⟩,⟨Z2186,Z6892,Z2186,Z2186⟩,Z3430,Z4982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5048,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1115,(R Z5757 u117 117),Z1115,Z1115⟩,⟨Z2240,Z7005,Z2240,Z2240⟩,Z3589⟩,⟨⟨Z271,(R (R Z5358 u36 36) u100 100),Z271,Z271⟩,⟨(R Z1392 u92 92),Z6020,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2632,Z7542,Z2632,Z2632⟩,Z3858⟩,⟨⟨(R u76 Z522 76),Z5474,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1734 u36 36),Z6392,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2914,(R Z4348 u114 114)⟩,⟨⟨(R u20 Z875 20),Z5606,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1996 7),Z6766,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3205 126),(R Z4644 u109 109)⟩⟩,⟨⟨⟨Z35,(R Z5228 u93 93),Z35,Z35⟩,⟨Z1182,Z5799,Z1182,Z1182⟩,⟨(R Z2289 u100 100),Z7168,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3651⟩,⟨⟨(R u71 Z329 71),(R Z5390 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1459,Z6088,Z1459,Z1459⟩,⟨Z2665,Z7602,Z2665,Z2665⟩,Z3881⟩,⟨⟨Z606,(R Z5503 u117 117),Z606,Z606⟩,⟨Z1808,Z6480,Z1808,Z1808⟩,(R u121 Z2949 121),(R (R Z4406 u93 93) u117 117)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R (R Z5657 u36 36) u100 100) u114 114),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R Z2053 u36 36),Z6814,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3324,Z4935⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5310,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u57 Z1248 57),(R Z5848 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2407 63),Z7259,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3735⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z5428 u93 93),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1553,Z6184,Z1553,Z1553⟩,⟨Z2731,Z7728,Z2731,Z2731⟩,Z4192⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1898,Z6596,Z1898,Z1898⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4478 u36 36) u100 100)⟩,⟨⟨(R u20 Z983 20),(R (R Z5678 u36 36) u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u57 Z2095 57),Z6868,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3384,Z4963⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5335 u93 93),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1341,Z5934,Z1341,Z1341⟩,⟨(R u57 Z2509 57),Z7342,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨(R Z461 u12 12),(R (R (R Z5450 u36 36) u100 100) u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6257,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R u63 Z2842 63),Z4280⟩,⟨⟨(R u80 (R u76 Z801 76) 80),(R (R Z5575 u93 93) u114 114),(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1968,Z6684,Z1968,Z1968⟩,(R u121 Z3047 121),(R Z4568 u114 114)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z5698 u36 36) u100 100) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2194,Z6896,Z2194,Z2194⟩,Z3451,(R (R Z4995 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5196 u36 36) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1127 u94 94),(R Z5768 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2245,Z7051,Z2245,Z2245⟩,Z3596⟩,⟨⟨Z293,Z5366,Z293,Z293⟩,⟨(R u28 Z1398 28),Z6032,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2645,Z7561,Z2645,Z2645⟩,Z3862⟩,⟨⟨(R u76 Z574 76),Z5479,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1759 u100 100) u114 114),Z6416,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,(R Z2925 u128 128),(R Z4355 u117 117)⟩,⟨⟨Z895,(R Z5613 u117 117),Z895,Z895⟩,⟨(R u71 Z2012 71),Z6777,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 Z3229 63),Z4668⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5239 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1206,(R Z5812 u117 117),Z1206,Z1206⟩,⟨(R (R Z2316 u46 46) u61 61),Z7186,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3690⟩,⟨⟨(R u7 Z337 7),(R Z5399 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1470 u61 61),Z6108,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u20 Z2673 20),Z7615,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3885⟩,⟨⟨Z620,(R Z5512 u93 93),Z620,Z620⟩,⟨(R Z1816 u100 100),Z6500,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R u121 Z2954 121),(R (R Z4424 u36 36) u100 100)⟩,⟨⟨(R u20 Z971 20),(R (R Z5663 u36 36) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2070,Z6820,Z2070,Z2070⟩,Z3335,Z4942⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u121 Z1276 121),Z5866,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7270,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3756⟩,⟨⟨(R u1 Z389 1),(R Z5435 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 Z1566 63),Z6208,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7792,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4208 u36 36) u100 100)⟩,⟨⟨(R u80 Z689 80),(R Z5537 u93 93),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6628,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4488 u36 36) u100 100)⟩,⟨⟨(R u28 (R u20 Z987 20) 28),(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u121 Z2123 121),Z6881,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3390,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5340 u36 36) u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1349 28),Z5960,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u121 Z2548 121),Z7384,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R u76 Z478 76),(R Z5456 u109 109),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u1 Z1672 1),Z6272,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4308⟩,⟨⟨(R u1 Z817 1),(R (R Z5582 u93 93) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1974,Z6704,Z1974,Z1974⟩,(R u121 Z3060 121),(R Z4590 u109 109)⟩,⟨⟨Z1077,(R (R Z5705 u36 36) u100 100),Z1077,Z1077⟩,⟨Z2210,Z6900,Z2210,Z2210⟩,Z3505,(R (R Z5000 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5202 u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1137 7),Z5786,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2272 76),Z7091,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3620⟩,⟨⟨Z297,Z5375,Z297,Z297⟩,⟨(R u28 (R u20 Z1405 20) 28),Z6052,(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2655,Z7569,Z2655,Z2655⟩,Z3873⟩,⟨⟨(R u76 Z581 76),(R Z5485 u109 109),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1765,Z6436,Z1765,Z1765⟩,(R Z2930 u128 128),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5619 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u71 Z2019 71),Z6803,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z4716 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5252 u36 36) u100 100) u114 114),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1228,(R (R Z5826 u109 109) u114 114),Z1228,Z1228⟩,⟨(R u126 Z2388 126),Z7220,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3710⟩,⟨⟨(R u7 Z344 7),(R Z5413 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u62 Z1509 62),Z6133,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u20 Z2681 20),Z7632,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z4072⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5519 u93 93),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨Z1874,Z6520,Z1874,Z1874⟩,(R u121 Z2958 121),Z4444⟩,⟨⟨(R u28 (R u20 Z975 20) 28),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R Z2078 u100 100),Z6837,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3352,Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5325,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z1299 28),Z5890,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2454,Z7290,Z2454,Z2454⟩,Z3762⟩,⟨⟨(R u1 Z405 1),Z5441,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),Z6224,(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R (R Z2821 u114 114) u117 117),Z7822,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z4236⟩,⟨⟨(R u7 Z720 7),(R (R Z5551 u93 93) u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1928,Z6648,Z1928,Z1928⟩,(R u57 Z3021 57),(R (R Z4504 u36 36) u100 100)⟩,⟨⟨Z1023,(R (R Z5688 u36 36) u100 100),Z1023,Z1023⟩,⟨(R Z2159 u46 46),Z6887,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3424,(R Z4976 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5348 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1367,Z5980,Z1367,Z1367⟩,⟨(R Z2585 u54 54),Z7394,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3828⟩,⟨⟨(R u76 Z482 76),Z5462,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u65 Z1689 65),Z6292,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4322 u36 36) u100 100)⟩,⟨⟨(R u65 Z840 65),(R (R Z5589 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),Z6718,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3105,Z4604⟩,⟨⟨Z1088,(R Z5732 u114 114),Z1088,Z1088⟩,⟨Z2224,Z6923,Z2224,Z2224⟩,Z3525,Z5019⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25338 ok25338)
