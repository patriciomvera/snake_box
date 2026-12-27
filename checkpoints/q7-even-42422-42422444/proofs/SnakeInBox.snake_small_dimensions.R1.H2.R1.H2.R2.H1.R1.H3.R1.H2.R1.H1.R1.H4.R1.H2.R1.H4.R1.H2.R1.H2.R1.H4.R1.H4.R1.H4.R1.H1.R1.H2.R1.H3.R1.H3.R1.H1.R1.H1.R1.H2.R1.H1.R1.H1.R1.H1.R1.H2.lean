import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35146 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080963973643681816) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 8855446060660679245876) (lf 15235113123) (lf 15235113123)) (node (lf 125907840311491) (lf 137999044706330) (lf 125907840311491) (lf 125907840311491)) (lf 7449960527)) (node (node (lf 112710479093893) (lf 7527091322972686172188) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112224777) (lf 918836585679126586) (lf 57727112224777) (lf 57727112224777)) (node (lf 1695947) (lf 1130534361910591562) (lf 1695947) (lf 1695947)) (lf 66528373178456)) (node (node (lf 117110136283283) (lf 8265105207707556298792) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452267) (lf 8412724220483030745172) (lf 16040452267) (lf 16040452267)) (node (lf 14564384981) (lf 8191327223218675843084) (lf 14564384981) (lf 14564384981)) (lf 3195163)) (node (node (lf 18143888236557) (lf 9150548925446248644652) (lf 18143888236557) (lf 18143888236557)) (node (lf 991285) (lf 1117024657037197418) (lf 991285) (lf 991285)) (node (lf 15504023779) (lf 8191237178713918963774) (lf 15504023779) (lf 15504023779)) (lf 136347495645195))) (node (node (node (lf 106663500726404) (lf 963886874261880856) (lf 106663500726404) (lf 106663500726404)) (node (lf 95119098552453) (lf 8486340043499488362550) (lf 95119098552453) (lf 95119098552453)) (node (lf 1761487) (lf 1130494776941264932) (lf 1761487) (lf 1761487)) (lf 62129789796432)) (node (node (lf 647215) (lf 8855473069064303984668) (lf 647215) (lf 647215)) (node (lf 58827831877675) (lf 1026922976736215098) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 5903633718300100444168) (lf 14295916739) (lf 14295916739)) (lf 1153058959936815324)) (node (node (lf 84023517546408279781031942) (lf 8486529186987256873000) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849709) (lf 117654858448982) (lf 132503030849709) (lf 132503030849709)) (node (lf 50033282596890) (lf 7969732112650693017622) (lf 50033282596890) (lf 50033282596890)) (lf 3162411)) (node (node (lf 1302559) (lf 8855473077860397006892) (lf 1302559) (lf 1302559)) (node (lf 137451705688234) (lf 1130534357481406472) (lf 137451705688234) (lf 137451705688234)) (node (lf 9003074083391570215076) (lf 8781650096957661364312) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 774711497837576216))) (node (node (node (lf 11074117765) (lf 125351037190168) (lf 11074117765) (lf 11074117765)) (node (lf 30239321546787) (lf 8486457137089800208438) (lf 30239321546787) (lf 30239321546787)) (node (lf 58829979607107) (lf 137999850012710) (lf 58829979607107) (lf 58829979607107)) (lf 2023669)) (node (node (lf 5435957257) (lf 8412526037910170271784) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 8412679180088710447180) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406036) (lf 7453367386077380771848) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3252619)) (node (node (lf 1677910025) (lf 810742498040643628) (lf 1677910025) (lf 1677910025)) (node (lf 3557187621) (lf 1026943867054456922) (lf 3557187621) (lf 3557187621)) (node (lf 6376087583) (lf 8191327230915257237530) (lf 6376087583) (lf 6376087583)) (lf 3244369)) (node (node (lf 12819095707) (lf 837768493851426868) (lf 12819095707) (lf 12819095707)) (node (lf 105015844192414) (lf 1130485979774369812) (lf 105015844192414) (lf 105015844192414)) (lf 66528037642343) (lf 837764092583575576))) (node (node (node (lf 9731907717) (lf 131948912394264) (lf 9731907717) (lf 9731907717)) (node (lf 1035927981531652258) (lf 8412724203990356328502) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 43985633099844) (lf 1130522265537675312) (lf 43985633099844) (lf 43985633099844)) (lf 8121147495)) (node (node (lf 10403094675) (lf 8412553059507934543912) (lf 10403094675) (lf 10403094675)) (node (lf 3288719403) (lf 1035940071595622476) (lf 3288719403) (lf 3288719403)) (node (lf 16577716439) (lf 666609716033650700) (lf 16577716439) (lf 16577716439)) (lf 3162383)) (node (node (lf 50031738707987) (lf 8265060173910305767468) (lf 50031738707987) (lf 50031738707987)) (node (lf 65425170161687) (lf 9150612004428334268512) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332622835744) (lf 7969903257133114802212) (lf 53332622835744) (lf 53332622835744)) (lf 3219847)) (node (node (lf 1008894837821505680) (lf 8855392017465150701620) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 1130496975025029142) (lf 15235326147) (lf 15235326147)) (lf 60480320978986) (lf 98962086723608)))) (node (node (node (node (lf 155659) (lf 102260621656088) (lf 155659) (lf 155659)) (node (lf 29140078370853) (lf 1035926877456089140) (lf 29140078370853) (lf 29140078370853)) (node (lf 13758931077) (lf 1130534358689366042) (lf 13758931077) (lf 13758931077)) (lf 132507192058031)) (node (node (lf 918820095555379332) (lf 837755299711893532) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7046766601) (lf 8855392020763685584954) (lf 7046766601) (lf 7046766601)) (node (lf 1958095) (lf 1130534362850115672) (lf 1958095) (lf 1958095)) (lf 136905708437720)) (node (node (lf 117110136283269) (lf 8855401018067335692328) (lf 117110136283269) (lf 117110136283269)) (node (lf 1450033) (lf 9150593983432754987092) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 7969714097152671875092) (lf 16711885015) (lf 16711885015)) (lf 3326235)) (node (node (lf 17594132414476) (lf 94565114265644) (lf 17594132414476) (lf 17594132414476)) (node (lf 335897) (lf 1130488177992351752) (lf 335897) (lf 335897)) (node (lf 15504007331) (lf 8191264200311683235902) (lf 15504007331) (lf 15504007331)) (lf 131948912394247))) (node (node (node (lf 2483101701) (lf 1035944469373550616) (lf 2483101701) (lf 2483101701)) (node (lf 125905424130181) (lf 7822338321638029361206) (lf 125905424130181) (lf 125905424130181)) (node (lf 15503909071) (lf 1130511269615927332) (lf 15503909071) (lf 15503909071)) (lf 140753663541484)) (node (node (lf 1695889) (lf 9150666010240467468316) (lf 1695889) (lf 1695889)) (node (lf 90068884478223274941366282) (lf 8855473085556978401338) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 963886882651390098) (lf 675614717875765256) (lf 963886882651390098) (lf 963886882651390098)) (lf 7919747166)) (node (node (lf 100066162565266) (lf 9150620980841263448104) (lf 100066162565266) (lf 100066162565266)) (node (lf 132503030833297) (lf 8486511197877514797142) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101304989) (lf 855766399552307222) (lf 15101304989) (lf 15101304989)) (lf 3309867)) (node (node (lf 6375612447) (lf 9150666019036560490540) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 1130488178260787212) (lf 1564735) (lf 1564735)) (lf 61029808365607) (lf 918826688060915736))) (node (node (node (lf 13221798021) (lf 136347495645208) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120685952419553286) (lf 963870381855916086) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 99740291233317385788735498) (lf 1130534359494672422) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023651)) (node (node (lf 9731940489) (lf 9150395800859894513704) (lf 9731940489) (lf 9731940489)) (node (lf 24741830492172) (lf 1008918473160212556) (lf 24741830492172) (lf 24741830492172)) (node (lf 1761367) (lf 972852293282758664) (lf 1761367) (lf 1761367)) (lf 3318163)) (node (node (lf 2214797333) (lf 7896026213243641315372) (lf 2214797333) (lf 2214797333)) (node (lf 16376045732) (lf 1117015860944044122) (lf 16376045732) (lf 16376045732)) (node (lf 1008928926440472734) (lf 7231979448788838760480) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3318163)) (node (node (lf 14966841503) (lf 918833286070501428) (lf 14966841503) (lf 14966841503)) (node (lf 516145) (lf 1130494775867523092) (lf 516145) (lf 516145)) (lf 62129454227497) (lf 94564040146968))) (node (node (node (lf 106507) (lf 8264898035527627112476) (lf 106507) (lf 106507)) (node (lf 57727112241189) (lf 1026920777712959542) (lf 57727112241189) (lf 57727112241189)) (node (lf 990904631520952460) (lf 1130511271360757822) (lf 990904631520952460) (lf 990904631520952460)) (lf 974903)) (node (node (lf 14161240211) (lf 7822338313941447966760) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 9150666036628746534988) (lf 3154468903) (lf 3154468903)) (node (lf 53332287348821) (lf 8781316788803793485836) (lf 53332287348821) (lf 53332287348821)) (lf 3293455)) (node (node (lf 85232590957988797898440714) (lf 9150503889449974857772) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 135801968320663) (lf 1080987063388291168) (lf 135801968320663) (lf 135801968320663)) (node (lf 123709890961569) (lf 792724800862027814) (lf 123709890961569) (lf 123709890961569)) (lf 1080956277062172683)) (node (node (lf 2617548835) (lf 8412679166894570913844) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 137998776270870) (lf 14161633475) (lf 14161633475)) (lf 16175177933) (lf 98963160465432)))) (node (node (node (node (lf 548899) (lf 963882476215304216) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1116991671688314932) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 1130500274231050272) (lf 125908377247941) (lf 125908377247941)) (lf 131957436039342)) (node (node (lf 253969) (lf 8486457122796149047324) (lf 253969) (lf 253969)) (node (lf 97318121808009) (lf 9150548933142830039098) (lf 97318121808009) (lf 97318121808009)) (node (lf 12396716465226540220432) (lf 5460866824533992112136) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2056429)) (node (node (lf 954862087049461892) (lf 92366091010088) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 26941055115281) (lf 8855473099850629562452) (lf 26941055115281) (lf 26941055115281)) (node (lf 16711950553) (lf 882786896194338836) (lf 16711950553) (lf 16711950553)) (lf 3277089)) (node (node (lf 86322065875085) (lf 8486511174787770613804) (lf 86322065875085) (lf 86322065875085)) (node (lf 1531963) (lf 1130496974085505032) (lf 1531963) (lf 1531963)) (node (lf 57731139018789) (lf 8781623061066245931070) (lf 57731139018789) (lf 57731139018789)) (lf 819740897712504856))) (node (node (node (lf 4630618117) (lf 117653784674328) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 8412634131997808754742) (lf 125906229436549) (lf 125906229436549)) (node (lf 1777801) (lf 1130525563267301412) (lf 1777801) (lf 1777801)) (lf 140753663541424)) (node (node (lf 113261375897744) (lf 8412490009113151242280) (lf 113261375897744) (lf 113261375897744)) (node (lf 837765199746654370) (lf 9150666026733141884986) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 46734747664404) (lf 8191075019440519381000) (lf 46734747664404) (lf 46734747664404)) (lf 17249018097)) (node (node (lf 963870386419851410) (lf 6715425585324827770924) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1080961229026328720) (lf 8486529212276024311894) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1826911) (lf 909809593470238742) (lf 1826911) (lf 1826911)) (lf 3244337)) (node (node (lf 4228112407) (lf 819754094268170292) (lf 4228112407) (lf 4228112407)) (node (lf 4228309039) (lf 1130496974353940492) (lf 4228309039) (lf 4228309039)) (lf 15504007335) (lf 1008898681950502936))) (node (node (node (lf 319495) (lf 1080987063388209176) (lf 319495) (lf 319495)) (node (lf 100617059377319) (lf 8855401025763917086774) (lf 100617059377319) (lf 100617059377319)) (node (lf 13826097355) (lf 138000118448170) (lf 13826097355) (lf 13826097355)) (lf 1859795)) (node (node (lf 11879456905) (lf 7896026211044618059816) (lf 11879456905) (lf 11879456905)) (node (lf 95119232770189) (lf 8486511192379956658252) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748119) (lf 5903624713299868942348) (lf 119311441748119) (lf 119311441748119)) (lf 3260681)) (node (node (lf 2214797321) (lf 819749697295401004) (lf 2214797321) (lf 2214797321)) (node (lf 1499191) (lf 126450951569498) (lf 1499191) (lf 1499191)) (node (lf 122609909481630) (lf 855771897110446112) (lf 122609909481630) (lf 122609909481630)) (lf 3309929)) (node (node (lf 53328528777241) (lf 8855355988668131672116) (lf 53328528777241) (lf 53328528777241)) (node (lf 4161142816) (lf 1130514567077117972) (lf 4161142816) (lf 4161142816)) (lf 13282196222757368004648) (lf 94565113888792))) (node (node (node (lf 1155085) (lf 9150359765465805717532) (lf 1155085) (lf 1155085)) (node (lf 2751782921) (lf 8855473083357955145782) (lf 2751782921) (lf 2751782921)) (node (lf 1062970472097415308) (lf 1130525565012131902) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16712130775)) (node (node (lf 29139004497941) (lf 9150503887250951602216) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 8486466160781729382484) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348761) (lf 7969687071156861091852) (lf 53332287348761) (lf 53332287348761)) (lf 3227925)) (node (node (lf 102815008776339) (lf 954857686116761644) (lf 102815008776339) (lf 102815008776339)) (node (lf 135252212498582) (lf 8855473108646722584676) (lf 135252212498582) (lf 135252212498582)) (node (lf 1153045214564941984) (lf 855777394668585002) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 918836583665713159)) (node (node (lf 6644097059) (lf 1008905279020679220) (lf 6644097059) (lf 6644097059)) (node (lf 55531042021443) (lf 1130534358420930582) (lf 55531042021443) (lf 55531042021443)) (lf 15906480301) (lf 918834384642424856)))) (node (node (node (node (lf 1597573) (lf 1035940071326973976) (lf 1597573) (lf 1597573)) (node (lf 99517413499043) (lf 7896044233139708969014) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172895966150788) (lf 1130522264463933472) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856913489)) (node (node (lf 385035) (lf 1008892084881145884) (lf 385035) (lf 385035)) (node (lf 96768365985928) (lf 1116994970223067194) (lf 96768365985928) (lf 96768365985928)) (node (lf 5839167571) (lf 7969624018563054534664) (lf 5839167571) (lf 5839167571)) (lf 2105565)) (node (node (lf 84022336846697872777953286) (lf 8486511172588747358248) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703081) (lf 9150666041026793046100) (lf 7583703081) (lf 7583703081)) (node (lf 50033349713947) (lf 7010483406417541988374) (lf 50033349713947) (lf 50033349713947)) (lf 3227943)) (node (node (lf 990879889489084564) (lf 8486529189186280128556) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 34088820293674) (lf 137997836746760) (lf 34088820293674) (lf 34088820293674)) (node (lf 57181383196708) (lf 1071964470836527172) (lf 57181383196708) (lf 57181383196708)) (lf 1035913683047514136))) (node (node (node (lf 10000343173) (lf 117654858416152) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 7896161326730020814902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 50032947060803) (lf 1130500274633703462) (lf 50032947060803) (lf 50032947060803)) (lf 974899)) (node (node (lf 3288473613) (lf 6715425583125804515368) (lf 3288473613) (lf 3288473613)) (node (lf 102266259726498) (lf 8855392030659290234956) (lf 102266259726498) (lf 102266259726498)) (node (lf 119311307530389) (lf 7969786148149640167432) (lf 119311307530389) (lf 119311307530389)) (lf 3162371)) (node (node (lf 48929945346069) (lf 810742496966901804) (lf 48929945346069) (lf 48929945346069)) (node (lf 3959857203) (lf 9150621006130030886998) (lf 3959857203) (lf 3959857203)) (node (lf 6510338127) (lf 8781650060673777647638) (lf 6510338127) (lf 6510338127)) (lf 3260747)) (node (node (lf 10805829783) (lf 8855256909476329340980) (lf 10805829783) (lf 10805829783)) (node (lf 105015911309487) (lf 137998105182220) (lf 105015911309487) (lf 105015911309487)) (lf 1108016365720846502) (lf 1080956277062172696))) (node (node (node (lf 9739988966106397196292) (lf 1117018059967332376) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875364007) (lf 1035927976699183158) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921925) (lf 1130534359763107882) (lf 44535388921925) (lf 44535388921925)) (lf 2007253)) (node (node (lf 1543675923) (lf 8855256902879259574312) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 8486529206778466173004) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384919) (lf 6493920523659648335884) (lf 14564384919) (lf 14564384919)) (lf 3195149)) (node (node (lf 1269787) (lf 8412553061706957799468) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 136347495776346) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332689952801) (lf 7969741127546529169444) (lf 53332689952801) (lf 53332689952801)) (lf 3309935)) (node (node (lf 123705863954589) (lf 8265096207105371308084) (lf 123705863954589) (lf 123705863954589)) (node (lf 6644392003) (lf 1130488178931875862) (lf 6644392003) (lf 6644392003)) (lf 61030076801067) (lf 837768490630152216))) (node (node (node (lf 81000833945388945089052676) (lf 8486313007608072929308) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26940786647049) (lf 9150666024534118629430) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449747535) (lf 138002265931850) (lf 7449747535) (lf 7449747535)) (lf 16577650871)) (node (node (lf 83417800140907063963435012) (lf 8486457129393218813992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819243183) (lf 1008922871206723668) (lf 12819243183) (lf 12819243183)) (node (lf 66526426865689) (lf 7969732107153134878732) (lf 66526426865689) (lf 66526426865689)) (lf 3277079)) (node (node (lf 102265051635858) (lf 8265105209906579554348) (lf 102265051635858) (lf 102265051635858)) (node (lf 450585) (lf 9150666049822886068324) (lf 450585) (lf 450585)) (node (lf 6913040483) (lf 972874283515314224) (lf 6913040483) (lf 6913040483)) (lf 1035940071326973963)) (node (node (lf 11476967587) (lf 1116991671688183860) (lf 11476967587) (lf 11476967587)) (node (lf 13758931139) (lf 1130496975293464602) (lf 13758931139) (lf 13758931139)) (lf 7584211051) (lf 1008906378532012056))))) (node (node (node (node (node (lf 155653) (lf 1116992771199516696) (lf 155653) (lf 155653)) (node (lf 1017906985415508131) (lf 9150593965840568942644) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 125908377182403) (lf 1130522264061280282) (lf 125908377182403) (lf 125908377182403)) (lf 7449960495)) (node (node (lf 112711552835717) (lf 9150404801462079504412) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288670217) (lf 9150503897146556252218) (lf 3288670217) (lf 3288670217)) (node (lf 14966972619) (lf 138003608223824) (lf 14966972619) (lf 14966972619)) (lf 1153058410315284696)) (node (node (lf 99516339626117) (lf 8412679160297501147176) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226791) (lf 8486511196778003169364) (lf 12819226791) (lf 12819226791)) (node (lf 136903762043093) (lf 5903633724897170210836) (lf 136903762043093) (lf 136903762043093)) (lf 3244315)) (node (node (lf 15944730714125) (lf 1008900880974168108) (lf 15944730714125) (lf 15944730714125)) (node (lf 3557105689) (lf 1130480481410842632) (lf 3557105689) (lf 3557105689)) (node (lf 15369789635) (lf 8781532989073698357310) (lf 15369789635) (lf 15369789635)) (lf 1035951066443415563))) (node (node (node (lf 1089541) (lf 116554273030168) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 837769593363054646) (lf 125905692598437) (lf 125905692598437)) (node (lf 1892559) (lf 1130496975964553252) (lf 1892559) (lf 1892559)) (lf 62129789796400)) (node (node (lf 81605370723245044590002182) (lf 9150620974244193681436) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 8855464078357723643962) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 7010438362724686807048) (lf 14295916691) (lf 14295916691)) (lf 7986864223)) (node (node (lf 100615985488019) (lf 8855464068462118993960) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030849705) (lf 1080981565830021206) (lf 132503030849705) (lf 132503030849705)) (node (lf 423388398255423514) (lf 855766397941694486) (lf 423388398255423514) (lf 423388398255423514)) (lf 3195179)) (node (node (lf 2214846491) (lf 9150620983040286703660) (lf 2214846491) (lf 2214846491)) (node (lf 137451705688218) (lf 1103463281961631756) (lf 137451705688218) (lf 137451705688218)) (lf 1099008066820014244) (lf 810740295393411096))) (node (node (node (lf 13221601413) (lf 126450683035672) (lf 13221601413) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 954863183674900534) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 1130522264866586662) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2056437)) (node (node (lf 3288604689) (lf 8486313014205142695976) (lf 3288604689) (lf 3288604689)) (node (lf 26941055082509) (lf 963882477557563468) (lf 26941055082509) (lf 26941055082509)) (node (lf 9002984002601856041108) (lf 882780299124572168) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260675)) (node (node (lf 48929945346057) (lf 8855247897879028072492) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187605) (lf 1035951066443415642) (lf 3557187605) (lf 3557187605)) (node (lf 123710025162959) (lf 7969786161343779700768) (lf 123710025162959) (lf 123710025162959)) (lf 3293521)) (node (node (lf 14966579355) (lf 9150422829054728552500) (lf 14966579355) (lf 14966579355)) (node (lf 105015844126878) (lf 1130488178797658132) (lf 105015844126878) (lf 105015844126878)) (lf 62129454243881) (lf 918828887084204056))) (node (node (node (lf 11342520453) (lf 136347495776280) (lf 11342520453) (lf 11342520453)) (node (lf 1384489) (lf 1008906379203444790) (lf 1384489) (lf 1384489)) (node (lf 42336164282380) (lf 1130525564072607792) (lf 42336164282380) (lf 42336164282380)) (lf 8121147479)) (node (node (lf 14161191059) (lf 837761896781660200) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 8855473095452583051340) (lf 3288719399) (lf 3288719399)) (node (lf 14967038103) (lf 7969660049559096819724) (lf 14967038103) (lf 14967038103)) (lf 3211535)) (node (node (lf 85231410240267290920763402) (lf 8412634126500250615852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642742935) (lf 1035951066711900256) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332220182560) (lf 972867685371740196) (lf 53332220182560) (lf 53332220182560)) (lf 92361661284363)) (node (node (lf 123156108132496) (lf 9150539922645040398388) (lf 123156108132496) (lf 123156108132496)) (node (lf 1663171) (lf 1130500273559961622) (lf 1663171) (lf 1663171)) (lf 60480320782378) (lf 1008905279020367896)))) (node (node (node (node (lf 286731) (lf 1008908577555300376) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 8855473082258443518004) (lf 55528357437477) (lf 55528357437477)) (node (lf 15369674949) (lf 1130493677161185312) (lf 15369674949) (lf 15369674949)) (lf 131957436235982)) (node (node (lf 918828891648401540) (lf 918820093004709916) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318121824421) (lf 9150539925943575281722) (lf 97318121824421) (lf 97318121824421)) (node (lf 16040845519) (lf 138003608305758) (lf 16040845519) (lf 16040845519)) (lf 140754200461528)) (node (node (lf 810733704834072708) (lf 9150548923247225389096) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 62125695688749) (lf 1026937270387376212) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101272277) (lf 720657311219318804) (lf 15101272277) (lf 15101272277)) (lf 3178785)) (node (node (lf 17594132365324) (lf 1080958476085837868) (lf 17594132365324) (lf 17594132365324)) (node (lf 991273) (lf 1130491476527284232) (lf 991273) (lf 991273)) (node (lf 1035953273856082082) (lf 909831585313407038) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 756690501989793816))) (node (node (node (lf 4630585349) (lf 116555346771992) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 7896125297933001785398) (lf 99517413499013) (lf 99517413499013)) (node (lf 126458200178882) (lf 1130514568150859812) (lf 126458200178882) (lf 126458200178882)) (lf 1153054011731837104)) (node (node (lf 1433759) (lf 6715389554328785485864) (lf 1433759) (lf 1433759)) (node (lf 90068884532267570048622602) (lf 9150620990736868098106) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 46734814781461) (lf 7969687068957837836296) (lf 46734814781461) (lf 46734814781461)) (lf 7919747134)) (node (node (lf 117658348609682) (lf 1080956277062713384) (lf 117658348609682) (lf 117658348609682)) (node (lf 132503030800529) (lf 1008923971389489238) (lf 132503030800529) (lf 132503030800529)) (node (lf 14832804045) (lf 8781505945485701529622) (lf 14832804045) (lf 14832804045)) (lf 3326251)) (node (node (lf 2080595991) (lf 7527091336166825705524) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 1130491476795719692) (lf 4228341815) (lf 4228341815)) (lf 65428391780391) (lf 954855485616750616))) (node (node (node (lf 7231862348606289805445) (lf 1026943867054456856) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88859811120685952352403462) (lf 8265105215404137693238) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113813212455107) (lf 1130500274902138922) (lf 113813212455107) (lf 113813212455107)) (lf 2023635)) (node (node (lf 10805715085) (lf 6863008542915004121128) (lf 10805715085) (lf 10805715085)) (node (lf 26391299260428) (lf 1035940071327088716) (lf 26391299260428) (lf 26391299260428)) (node (lf 52232775720983) (lf 8781623031379431981064) (lf 52232775720983) (lf 52232775720983)) (lf 3178761)) (node (node (lf 1677893641) (lf 819749696221659180) (lf 1677893641) (lf 1677893641)) (node (lf 16376045716) (lf 1035953265466703962) (lf 16376045716) (lf 16376045716)) (node (lf 123160269340830) (lf 855771895499833376) (lf 123160269340830) (lf 123160269340830)) (lf 3178857)) (node (node (lf 8191210140627843104918) (lf 8265060178308352278580) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 516129) (lf 1130496974890811412) (lf 516129) (lf 516129)) (lf 66527500738601) (lf 1008900880973791256))) (node (node (node (lf 221195) (lf 9150341751067296202780) (lf 221195) (lf 221195)) (node (lf 3288670247) (lf 8855464076158700388406) (lf 3288670247) (lf 3288670247)) (node (lf 1062962225558880396) (lf 1130514569895690302) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 7986798647)) (node (node (lf 945840594210685075) (lf 918826689000734760) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 4228243499) (lf 963886874530332756) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 7231799293808627335180) (lf 66526426882133) (lf 66526426882133)) (lf 3326223)) (node (node (lf 85232590957989897410068490) (lf 7896161321232462676012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104465886920854) (lf 1117015860944126048) (lf 104465886920854) (lf 104465886920854)) (node (lf 141302345441441) (lf 8781442903887011250214) (lf 141302345441441) (lf 141302345441441)) (lf 94564040146951)) (node (node (lf 2885984291) (lf 963869283418030132) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 1130522263792844822) (lf 15235375299) (lf 15235375299)) (lf 16175177901) (lf 1080962874132037656)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112156226453528) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119098552483) (lf 9150666023434607001652) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289221) (lf 1130507970812559392) (lf 117111747289221) (lf 117111747289221)) (lf 1080995317645164718)) (node (node (lf 385041) (lf 954848890023739420) (lf 385041) (lf 385041)) (node (lf 96768366002340) (lf 1008908577555562554) (lf 96768366002340) (lf 96768366002340)) (node (lf 101553901350691461298487312) (lf 7231754255613330292744) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2056413)) (node (node (lf 954862087519248516) (lf 1080956277062582312) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 62125695672361) (lf 9150621005030519259220) (lf 62125695672361) (lf 62125695672361)) (node (lf 1117015867454570708) (lf 909808493958610964) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3178789)) (node (node (lf 121506572230805) (lf 1008900881645305900) (lf 121506572230805) (lf 121506572230805)) (node (lf 34638576115739) (lf 1130500272620437512) (lf 34638576115739) (lf 34638576115739)) (node (lf 57181383442500) (lf 999903577860980798) (lf 57181383442500) (lf 57181383442500)) (lf 963856087935844376))) (node (node (node (lf 2483200005) (lf 1008923970718318616) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 8486421108292781178934) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564237449) (lf 137999715991588) (lf 14564237449) (lf 14564237449)) (lf 140753663525040)) (node (node (lf 1187857) (lf 774711501998358568) (lf 1187857) (lf 1187857)) (node (lf 95669055742114) (lf 8265096220299510841420) (lf 95669055742114) (lf 95669055742114)) (node (lf 48384216432660) (lf 720650714149552136) (lf 48384216432660) (lf 48384216432660)) (lf 17249018081)) (node (node (lf 18143619768341) (lf 6862999537914772619308) (lf 18143619768341) (lf 18143619768341)) (node (lf 1080961229026295952) (lf 1026938369899003990) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 53332690034775) (lf 8191327228716233981974) (lf 53332690034775) (lf 53332690034775)) (lf 3309873)) (node (node (lf 6375596055) (lf 8264961099116549947444) (lf 6375596055) (lf 6375596055)) (node (lf 516151) (lf 1130500272888872972) (lf 516151) (lf 516151)) (lf 16577847527) (lf 1026913080728420376))) (node (node (node (lf 1122313) (lf 1117015860944044056) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 9150548930943806783542) (lf 127005338443943) (lf 127005338443943)) (node (lf 13691871426) (lf 1130522265135022122) (lf 13691871426) (lf 13691871426)) (lf 1126035163149254866)) (node (node (lf 11879587985) (lf 8264961092519480180776) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1008918473831350348) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967054551) (lf 6051198665889813790732) (lf 14967054551) (lf 14967054551)) (lf 3293449)) (node (node (lf 48930482233353) (lf 9150404810258172526636) (lf 48930482233353) (lf 48930482233353)) (node (lf 4228309031) (lf 1080990361923141722) (lf 4228309031) (lf 4228309031)) (node (lf 1843297) (lf 8781505950983259668512) (lf 1843297) (lf 1843297)) (lf 3342697)) (node (node (lf 6509830173) (lf 9150503893848021368884) (lf 6509830173) (lf 6509830173)) (node (lf 1597507) (lf 137998642053140) (lf 1597507) (lf 1597507)) (lf 13282196226605860044840) (lf 1080958476085461016))) (node (node (node (lf 24740152582149) (lf 810733700873879580) (lf 24740152582149) (lf 24740152582149)) (node (lf 7046766631) (lf 9150620988537844842550) (lf 7046766631) (lf 7046766631)) (node (lf 1695823) (lf 138001460822078) (lf 1695823) (lf 1695823)) (lf 16712130743)) (node (node (lf 46731190542357) (lf 7896161319033439420456) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449600047) (lf 963886875604074580) (lf 7449600047) (lf 7449600047)) (node (lf 66526426882073) (lf 7969714092754625363980) (lf 66526426882073) (lf 66526426882073)) (lf 3162391)) (node (node (lf 837756402579759250) (lf 8855392013067104190508) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1107989974220062870) (lf 9150621013826612281444) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1153045214564909216) (lf 8781505956480817807402) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 102260621656071)) (node (node (lf 3422904355) (lf 1026919677798596660) (lf 3422904355) (lf 3422904355)) (node (lf 55531042086981) (lf 1130491477735243802) (lf 55531042086981) (lf 55531042086981)) (lf 1080994217999302828) (lf 954863182198259736)))) (node (node (node (node (lf 1335443) (lf 112157300195352) (lf 1335443) (lf 1335443)) (node (lf 125905692565667) (lf 837769592289312822) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695939) (lf 1130525562998865952) (lf 1695939) (lf 1695939)) (lf 62129856913457)) (node (node (lf 253959) (lf 1116978477548650524) (lf 253959) (lf 253959)) (node (lf 1400875) (lf 8412724206189379584058) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 5534689829625983565832) (lf 6107603027) (lf 6107603027)) (lf 2007277)) (node (node (lf 84023517438318590189256710) (lf 1008898682622050344) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 62125695639569) (lf 1008923970718351446) (lf 62125695639569) (lf 62125695639569)) (node (lf 51683154083914) (lf 7969714098252183502870) (lf 51683154083914) (lf 51683154083914)) (lf 3260711)) (node (node (lf 990879889489084556) (lf 1026915280154820652) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34088820293658) (lf 1130522262853320712) (lf 34088820293658) (lf 34088820293658)) (node (lf 1099008066820260036) (lf 8191327257303536304202) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 85769020735512))) (node (node (node (lf 11074084997) (lf 1080981565829988376) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 954863182601158710) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829040083011) (lf 1130507971215212582) (lf 58829040083011) (lf 58829040083011)) (lf 811091)) (node (node (lf 5435957261) (lf 7822230227550390878248) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 9150539935839179931724) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 792708308187611144) (lf 117112149942421) (lf 117112149942421)) (lf 3187075)) (node (node (lf 18143619768329) (lf 8264952087519248678956) (lf 18143619768329) (lf 18143619768329)) (node (lf 3959873587) (lf 1080981565830152278) (lf 3959873587) (lf 3959873587)) (node (lf 6510338079) (lf 7969714100451206758426) (lf 6510338079) (lf 6510338079)) (lf 3342667)) (node (node (lf 12819112095) (lf 9150404814656219037748) (lf 12819112095) (lf 12819112095)) (node (lf 105015911309471) (lf 1130525561656688652) (lf 105015911309471) (lf 105015911309471)) (lf 62129454243941) (lf 1116985074618007576))) (node (node (node (lf 9740061023700435124228) (lf 126450951569432) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 819750800968704162) (lf 100062672404534) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 44535388921869) (lf 1130507971886301232) (lf 44535388921869) (lf 44535388921869)) (lf 2007221)) (node (node (lf 1812111379) (lf 9150404808059149271080) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 1026932872340865100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804250415255) (lf 7010429357724455305228) (lf 135804250415255) (lf 135804250415255)) (lf 3244301)) (node (node (lf 50029725442067) (lf 837764095804915756) (lf 50029725442067) (lf 50029725442067)) (node (lf 34638307680279) (lf 1117024657037197402) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332287299617) (lf 7969759141945038684196) (lf 53332287299617) (lf 53332287299617)) (lf 3342703)) (node (node (lf 123705863938193) (lf 8412670159695316156468) (lf 123705863938193) (lf 123705863938193)) (node (lf 1614019) (lf 1130491477466808342) (lf 1614019) (lf 1614019)) (lf 61030076604459) (lf 918833285130780696))) (node (node (node (lf 81000834017446539126980612) (lf 810733701947621404) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 57727649128485) (lf 918836584605384762) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989323) (lf 1130522267282505802) (lf 6375989323) (lf 6375989323)) (lf 1117028512710705334)) (node (node (lf 83418980840616371454885892) (lf 954855487093506088) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16040468655) (lf 116555346821204) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769369) (lf 7231979437793722482700) (lf 66526963769369) (lf 66526963769369)) (lf 3293463)) (node (node (lf 102265185853586) (lf 8412679162496524402732) (lf 102265185853586) (lf 102265185853586)) (node (lf 991287) (lf 1080990361923174502) (lf 991287) (lf 991287)) (node (lf 7181475939) (lf 8781650074967428808752) (lf 7181475939) (lf 7181475939)) (lf 1035944469373550603)) (node (node (lf 15235063971) (lf 8412724202890844700724) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 1130500273828397082) (lf 14295802051) (lf 14295802051)) (lf 7584211047) (lf 1026920777309929496))))) (node (node (node (node (node (lf 286725) (lf 954865381221548056) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1026919678201331764) (lf 1351717) (lf 1351717)) (node (lf 14295867589) (lf 1130525562596212762) (lf 14295867589) (lf 14295867589)) (lf 110620845065368920025317422)) (node (node (lf 112711552966797) (lf 7527109337371195686940) (lf 112711552966797) (lf 112711552966797)) (node (lf 7046832169) (lf 7896161328929044070458) (lf 7046832169) (lf 7046832169)) (node (lf 16040714443) (lf 16845176912) (lf 16040714443) (lf 16040714443)) (lf 140754200477940)) (node (node (lf 117108525670533) (lf 8486466136592473571368) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452263) (lf 1008922871877861460) (lf 16040452263) (lf 16040452263)) (node (lf 15101272279) (lf 7969669061156398088212) (lf 15101272279) (lf 15101272279)) (lf 3277083)) (node (node (lf 18143888187405) (lf 1026915279752085548) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120606761) (lf 1130484879457419272) (lf 8120606761) (lf 8120606761)) (node (lf 15369789603) (lf 909831583702794302) (lf 15369789603) (lf 15369789603)) (lf 1117015860944044043))) (node (node (node (lf 872488965) (lf 1008922871206674456) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 8855274924974350483510) (lf 99517145063557) (lf 99517145063557)) (node (lf 1892567) (lf 1130500274499485732) (lf 1892567) (lf 1892567)) (lf 62129789599792)) (node (node (lf 1302673) (lf 1080949679992946716) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 9150611983537613340730) (lf 58827831861283) (lf 58827831861283)) (node (lf 14430134467) (lf 7969669054559328321544) (lf 14430134467) (lf 14430134467)) (lf 7986864191)) (node (node (lf 118209782145171) (lf 9150611973642008690728) (lf 118209782145171) (lf 118209782145171)) (node (lf 97318390276241) (lf 1117010363385856086) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101305045) (lf 7969849206241004863510) (lf 15101305045) (lf 15101305045)) (lf 3244331)) (node (node (lf 2214846487) (lf 1080958476085968940) (lf 2214846487) (lf 2214846487)) (node (lf 1126004372998013082) (lf 1130484879725854732) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1892455) (lf 819747494782369816))) (node (node (node (lf 11074183301) (lf 7114276888) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 8855392018564662329398) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 1130525563401519142) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2007251)) (node (node (lf 5436088337) (lf 810740299017388072) (lf 5436088337) (lf 5436088337)) (node (lf 26391299309604) (lf 8855401037858544992332) (lf 26391299309604) (lf 26391299309604)) (node (lf 9003002017000365523092) (lf 909801896888844296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3285391)) (node (node (lf 5972893719) (lf 9150395803058917769260) (lf 5972893719) (lf 5972893719)) (node (lf 3557072917) (lf 123152416637018) (lf 3557072917) (lf 3557072917)) (node (lf 123710025162911) (lf 8191147090228696973344) (lf 123710025162911) (lf 123710025162911)) (lf 3342673)) (node (node (lf 12819095703) (lf 7822338320538517733428) (lf 12819095703) (lf 12819095703)) (node (lf 105015575691422) (lf 1130491477332590612) (lf 105015575691422) (lf 105015575691422)) (lf 66527500754985) (lf 954857684640038936))) (node (node (node (lf 11342585993) (lf 1117024657037197336) (lf 11342585993) (lf 11342585993)) (node (lf 2751782949) (lf 8855446061760190873654) (lf 2751782949) (lf 2751782949)) (node (lf 112713566560397) (lf 138000521297968) (lf 112713566560397) (lf 112713566560397)) (lf 974951)) (node (node (lf 10403111059) (lf 8855274917277769089064) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 9150621000632472748108) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571222) (lf 8191020978444014092300) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 8486421102795223040044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802505322663) (lf 8855473106447699329120) (lf 135802505322663) (lf 135802505322663)) (node (lf 123710025179297) (lf 8191327236412815376420) (lf 123710025179297) (lf 123710025179297)) (lf 126450682494987)) (node (node (lf 123156108116112) (lf 963869282344288308) (lf 123156108116112) (lf 123156108116112)) (node (lf 1728707) (lf 1130507970141470742) (lf 1728707) (lf 1728707)) (lf 58830449360938) (lf 1026919677798285336)))) (node (node (node (node (lf 286739) (lf 1116994970222805016) (lf 286739) (lf 286739)) (node (lf 55528894308389) (lf 9150620987438333214772) (lf 55528894308389) (lf 55528894308389)) (node (lf 14295801989) (lf 1130494776672829472) (lf 14295801989) (lf 14295801989)) (lf 131957436235950)) (node (node (lf 918828892453732493) (lf 954848888949997596) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 92919941079177) (lf 963872580879171642) (lf 92919941079177) (lf 92919941079177)) (node (lf 62128917192781) (lf 1130534363252768862) (lf 62128917192781) (lf 62128917192781)) (lf 2056379)) (node (node (lf 954848892909928580) (lf 1008898681950912552) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3288719401) (lf 9150611997831264501844) (lf 3288719401) (lf 3288719401)) (node (lf 136904298930389) (lf 8781370836397368541204) (lf 136904298930389) (lf 136904298930389)) (lf 3211553)) (node (node (lf 88521223397525) (lf 1116987273641672748) (lf 88521223397525) (lf 88521223397525)) (node (lf 991257) (lf 1130493675550572552) (lf 991257) (lf 991257)) (node (lf 1876069) (lf 999903577189777470) (lf 1876069) (lf 1876069)) (lf 774704900767711256))) (node (node (node (lf 1409392645) (lf 1080980466318344216) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 918834385582129206) (lf 125906229502117) (lf 125906229502117)) (node (lf 1777861) (lf 1103500666968145956) (lf 1777861) (lf 1777861)) (lf 132507124990128)) (node (node (lf 1695903) (lf 774711500924616744) (lf 1695903) (lf 1695903)) (node (lf 90068884532267569981440010) (lf 1080966172667363386) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48384216547396) (lf 7010483398720960593928) (lf 48384216547396) (lf 48384216547396)) (lf 7919616062)) (node (node (lf 117659959222418) (lf 1116985074618548264) (lf 117659959222418) (lf 117659959222418)) (node (lf 797232803100295312) (lf 8855446079352376918102) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14832803997) (lf 7453367393773962166294) (lf 14832803997) (lf 14832803997)) (lf 3178801)) (node (node (lf 4228112411) (lf 7822239241346715402292) (lf 4228112411) (lf 4228112411)) (node (lf 4228341807) (lf 1130493675819008012) (lf 4228341807) (lf 4228341807)) (lf 4353927054535982596134) (lf 963862685005709336))) (node (node (node (lf 73735) (lf 1035951066443415576) (lf 73735) (lf 73735)) (node (lf 100616656707747) (lf 8486466144289054965814) (lf 100616656707747) (lf 100616656707747)) (node (lf 113263389532354) (lf 1130507971483648042) (lf 113263389532354) (lf 113263389532354)) (lf 2056419)) (node (node (lf 11879456909) (lf 7527091329569755938856) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 112157300310092) (lf 97318390292645) (lf 97318390292645)) (node (lf 4353854988144777773078) (lf 5534689831825006821388) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3211529)) (node (node (lf 48929945329673) (lf 8264961094718503436332) (lf 48929945329673) (lf 48929945329673)) (node (lf 134152566636692) (lf 125351439925338) (lf 134152566636692) (lf 134152566636692)) (node (lf 123160269275294) (lf 7969849211738563002400) (lf 123160269275294) (lf 123160269275294)) (lf 3211625)) (node (node (lf 1318945) (lf 8486421107193269551156) (lf 1318945) (lf 1318945)) (node (lf 4228259873) (lf 1130500273425743892) (lf 4228259873) (lf 4228259873)) (lf 66528037642281) (lf 1026915279751708696))) (node (node (node (lf 352267) (lf 6641602571436743295004) (lf 352267) (lf 352267)) (node (lf 26940786663433) (lf 9150611981338590085174) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464460) (lf 138001460625470) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 7986667575)) (node (node (lf 1220629) (lf 8265060171711282511912) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 8265105231896812109908) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603545) (lf 7453160222693544607756) (lf 48934106603545) (lf 48934106603545)) (lf 3178773)) (node (node (lf 102815008792731) (lf 8265096202707324796972) (lf 102815008792731) (lf 102815008792731)) (node (lf 135252682399910) (lf 9150666047623862812768) (lf 135252682399910) (lf 135252682399910)) (node (lf 1153045214564942040) (lf 7969849217236121141290) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 837769590141796359)) (node (node (lf 2886000675) (lf 8855401024664405458996) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1130525562327777302) (lf 1613893) (lf 1613893)) (lf 15906676941) (lf 1116991671687872536)))) (node (node (node (node (lf 1204357) (lf 1008918473160097816) (lf 1204357) (lf 1204357)) (node (lf 99517145063587) (lf 7527109351664846848054) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311429) (lf 1130514567882424352) (lf 125907840311429) (lf 125907840311429)) (lf 131407076245678)) (node (node (lf 647185) (lf 9150539909450900865052) (lf 647185) (lf 647185)) (node (lf 92919873962120) (lf 102261695660090) (lf 92919873962120) (lf 92919873962120)) (node (lf 12396716473473078771728) (lf 7453115184498247565320) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2105589)) (node (node (lf 1237015) (lf 1116985074618417192) (lf 1237015) (lf 1237015)) (node (lf 7583703085) (lf 1080980466318524500) (lf 7583703085) (lf 7583703085)) (node (lf 52232909905947) (lf 8191327227616722354196) (lf 52232909905947) (lf 52232909905947)) (lf 3162407)) (node (node (lf 88521223348365) (lf 8855446056262632734764) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 1130507969201946632) (lf 34638576050203) (lf 34638576050203)) (node (lf 57181383442468) (lf 8781650082664010203198) (lf 57181383442468) (lf 57181383442468)) (lf 85767946993688))) (node (node (node (lf 4630814725) (lf 1026938369496236056) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 918834386655871030) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14497120392) (lf 1130534359360454692) (lf 14497120392) (lf 14497120392)) (lf 974947)) (node (node (lf 1140957193) (lf 8855211866882985787432) (lf 1140957193) (lf 1140957193)) (node (lf 102266259734699) (lf 8486457149184428113996) (lf 102266259734699) (lf 102266259734699)) (node (lf 121510599237843) (lf 6494001586253917896712) (lf 121510599237843) (lf 121510599237843)) (lf 17248952545)) (node (node (lf 13745439023113) (lf 7822230229749414133804) (lf 13745439023113) (lf 13745439023113)) (node (lf 1080961228892078224) (lf 9150611998930776129622) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 6510338139) (lf 972859989864153110) (lf 6510338139) (lf 6510338139)) (lf 3350935)) (node (node (lf 6375858207) (lf 8486322028001467220020) (lf 6375858207) (lf 6375858207)) (node (lf 4228341815) (lf 1130507969470382092) (lf 4228341815) (lf 4228341815)) (lf 16040911015) (lf 1035920280117379096))) (node (node (node (lf 22541666230281) (lf 1035953265466703896) (lf 22541666230281) (lf 22541666230281)) (node (lf 127005875314855) (lf 1008906378532306998) (lf 127005875314855) (lf 127005875314855)) (node (lf 13826089154) (lf 1130525563669954602) (lf 13826089154) (lf 13826089154)) (lf 2040053)) (node (node (lf 792721505079361672) (lf 8486322021404397453352) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 792728653582860428) (lf 8855446073854818779212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881943) (lf 6124985642184786214924) (lf 122610110881943) (lf 122610110881943)) (lf 3326217)) (node (node (lf 5972959257) (lf 7527109346167288709164) (lf 5972959257) (lf 5972959257)) (node (lf 4228309015) (lf 1117019159478976602) (lf 4228309015) (lf 4228309015)) (node (lf 53332690018385) (lf 8781650066171335786528) (lf 53332690018385) (lf 53332690018385)) (lf 3244399)) (node (node (lf 6509830169) (lf 7896161325630509187124) (lf 6509830169) (lf 6509830169)) (node (lf 5033730115) (lf 1130525562193559572) (lf 5033730115) (lf 5033730115)) (lf 13282196226605860028456) (lf 1116987273641295896))) (node (node (node (lf 42334217805837) (lf 8264952078723155656732) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241161) (lf 1080963973644107830) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 1130534361105285182) (lf 5436465227) (lf 5436465227)) (lf 16577781975)) (node (node (lf 46732801155093) (lf 8265096200508301541416) (lf 46732801155093) (lf 46732801155093)) (node (lf 11879702699) (lf 8855401042256591503444) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 8191075021639542636556) (lf 66526963769429) (lf 66526963769429)) (lf 3211543)) (node (node (lf 86871888846994) (lf 9150539918246993887276) (lf 86871888846994) (lf 86871888846994)) (node (lf 450613) (lf 1080989262411546724) (lf 450613) (lf 450613)) (node (lf 1153045214430691488) (lf 7969849220534656024624) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 102261695397895)) (node (node (lf 6644129827) (lf 98963160776756) (lf 6644129827) (lf 6644129827)) (node (lf 46734412128261) (lf 1130493676758532122) (lf 46734412128261) (lf 46734412128261)) (lf 1957999) (lf 963870381587218456)))) (node (node (node (node (lf 1597587) (lf 1080976068271767576) (lf 1597587) (lf 1597587)) (node (lf 125906229436579) (lf 8264979114614571089974) (lf 125906229436579) (lf 125906229436579)) (node (lf 1761475) (lf 137999447556128) (lf 1761475) (lf 1761475)) (lf 62129856716849)) (node (node (lf 385055) (lf 8412724189696705167388) (lf 385055) (lf 385055)) (node (lf 32438747504683) (lf 8855446063959214129210) (lf 32438747504683) (lf 32438747504683)) (node (lf 6107619411) (lf 5903624711100845686792) (lf 6107619411) (lf 6107619411)) (lf 2007261)) (node (node (lf 84023517546404981246148614) (lf 8855446054063609479208) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 1026938369496268886) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 51683154083866) (lf 8191075027137100775446) (lf 51683154083866) (lf 51683154083866)) (lf 3309863)) (node (node (lf 990878240020267148) (lf 8855464070661142249516) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34088820228122) (lf 1130525561388253192) (lf 34088820228122) (lf 34088820228122)) (node (lf 1099008066820260004) (lf 999917870841004112) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1080949679992307736))) (node (node (node (lf 13221568645) (lf 1117010363385823256) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113757855876) (lf 8265096208204882935862) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 58829979623499) (lf 1130511269750145062) (lf 58829979623499) (lf 58829979623499)) (lf 679987)) (node (node (lf 2214731785) (lf 7896017203845363302440) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 963882476483821644) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311307415701) (lf 7969849198544423469064) (lf 119311307415701) (lf 119311307415701)) (lf 3195139)) (node (node (lf 2214797335) (lf 8412526040109193527340) (lf 2214797335) (lf 2214797335)) (node (lf 3959840787) (lf 1117010363385987158) (lf 3959840787) (lf 3959840787)) (node (lf 6376087639) (lf 7969732114849716273178) (lf 6376087639) (lf 6376087639)) (lf 3178833)) (node (node (lf 14966595743) (lf 837768492777685044) (lf 14966595743) (lf 14966595743)) (node (lf 860289795624386718) (lf 137998105378828) (lf 860289795624386718) (lf 860289795624386718)) (lf 66527500755045) (lf 810742494416699416))) (node (node (node (lf 9740061028098481635332) (lf 1080990361923141656) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1035923583082487970) (lf 1080963973643976758) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 42336231399437) (lf 1130514568956166192) (lf 42336231399437) (lf 42336231399437)) (lf 2023543)) (node (node (lf 1812127763) (lf 837761895707918376) (lf 1812127763) (lf 1812127763)) (node (lf 1062946280693858444) (lf 8855464088253328293964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14967038163) (lf 7231790286609372577804) (lf 14967038163) (lf 14967038163)) (lf 3260685)) (node (node (lf 50031738724379) (lf 7896125292435443646508) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 8486529217773582450784) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332622901328) (lf 7969786163542802956324) (lf 53332622901328) (lf 53332622901328)) (lf 3252619)) (node (node (lf 88521290514576) (lf 8486457135990288580660) (lf 88521290514576) (lf 88521290514576)) (node (lf 13624713411) (lf 1130493676490096662) (lf 13624713411) (lf 13624713411)) (lf 58830516477995) (lf 954862082686615576))) (node (node (node (lf 112710479126669) (lf 9150395794262824747036) (lf 112710479126669) (lf 112710479126669)) (node (lf 2751766537) (lf 8412634134196832010298) (lf 2751766537) (lf 2751766537)) (node (lf 7449731147) (lf 1130525565817438282) (lf 7449731147) (lf 7449731147)) (lf 2039929)) (node (node (lf 99516339626131) (lf 8855392010868080934952) (lf 99516339626131) (lf 99516339626131)) (node (lf 11745452199) (lf 1080980466318393428) (lf 11745452199) (lf 11745452199)) (node (lf 12691900407449987498008) (lf 7453340366678639755276) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3326231)) (node (node (lf 1286173) (lf 963864885371519020) (lf 1286173) (lf 1286173)) (node (lf 434217) (lf 1117019159479009382) (lf 434217) (lf 434217)) (node (lf 7181492323) (lf 1071953475720249392) (lf 7181492323) (lf 7181492323)) (lf 126450683035659)) (node (node (lf 11476983971) (lf 8486511179185817124916) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 1130507970409906202) (lf 15369543875) (lf 15369543875)) (lf 7449960551) (lf 1035927976698888216))))) (node (node (node (node (node (lf 548869) (lf 963872580610506776) (lf 548869) (lf 548869)) (node (lf 55528088969251) (lf 9150611980239078457396) (lf 55528088969251) (lf 55528088969251)) (node (lf 15369609413) (lf 137999044902938) (lf 15369609413) (lf 15369609413)) (lf 132507192058063)) (node (node (lf 774704907479523460) (lf 837755298638151708) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 57727649128457) (lf 954865381624414266) (lf 57727649128457) (lf 57727649128457)) (node (lf 1827023) (lf 138004682096720) (lf 1827023) (lf 1827023)) (lf 1153058410315284696)) (node (node (lf 117110136348821) (lf 963862686348263464) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 8855446078252865290324) (lf 16040583343) (lf 16040583343)) (node (lf 136904298930391) (lf 7969687075554907602964) (lf 136904298930391) (lf 136904298930391)) (lf 3293467)) (node (node (lf 17594132414484) (lf 1035922479141044268) (lf 17594132414484) (lf 17594132414484)) (node (lf 8120606745) (lf 1130485978969063432) (lf 8120606745) (lf 8120606745)) (node (lf 15504007363) (lf 7969903271426765963326) (lf 15504007363) (lf 15504007363)) (lf 1117019159478976523))) (node (node (node (lf 1409359877) (lf 1026937269984591896) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 9150422830154240180278) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909059) (lf 1130507971080994852) (lf 15503909059) (lf 15503909059)) (lf 62129386946608)) (node (node (lf 1433745) (lf 1116978477548781596) (lf 1433745) (lf 1433745)) (node (lf 90067113590792198824411146) (lf 1035930175990972474) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134419) (lf 8191029983444245594120) (lf 14430134419) (lf 14430134419)) (lf 7449862207)) (node (node (lf 118209782210711) (lf 8855473075661373751336) (lf 118209782210711) (lf 118209782210711)) (node (lf 132503030833321) (lf 8412724221582542372950) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101305037) (lf 8191210135125922136086) (lf 15101305037) (lf 15101305037)) (lf 3260715)) (node (node (lf 4228128799) (lf 1116987273641803820) (lf 4228128799) (lf 4228128799)) (node (lf 137451504222362) (lf 1130485979237498892) (lf 137451504222362) (lf 137451504222362)) (lf 61029942616103) (lf 837761893560287256))) (node (node (node (lf 13221666949) (lf 131948912263192) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 9150539923744552026166) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233317385855918090) (lf 137999850209318) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056439)) (node (node (lf 5436219409) (lf 8855247895680004816936) (lf 5436219409) (lf 5436219409)) (node (lf 26391299309580) (lf 9150548943038434689100) (lf 26391299309580) (lf 26391299309580)) (node (lf 9003002018649834291348) (lf 8191327221019652587528) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3293443)) (node (node (lf 18143619751945) (lf 7822239236948668891180) (lf 18143619751945) (lf 18143619751945)) (node (lf 29140413874196) (lf 1080987063388209242) (lf 29140413874196) (lf 29140413874196)) (node (lf 123160269340878) (lf 792721502327144480) (lf 123160269340878) (lf 123160269340878)) (lf 3342681)) (node (node (lf 14966579351) (lf 7896125296833490157620) (lf 14966579351) (lf 14966579351)) (node (lf 860289795624386718) (lf 1130493676355878932) (lf 860289795624386718) (lf 860289795624386718)) (lf 66528037642341) (lf 963864884028997656))) (node (node (node (lf 92368641532036) (lf 7527028272577902870556) (lf 92368641532036) (lf 92368641532036)) (node (lf 22542605918217) (lf 9150593966940080570422) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970472097464516) (lf 1130534360165761072) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 974935)) (node (node (lf 14161207443) (lf 9150422822457658785832) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 1117004865827848268) (lf 7449485359) (lf 7449485359)) (node (lf 1777753) (lf 666609717644263436) (lf 1777753) (lf 1777753)) (lf 3260687)) (node (node (lf 85232590957989897477251082) (lf 918828889097732140) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 135802505322647) (lf 9150621011627589025888) (lf 135802505322647) (lf 135802505322647)) (node (lf 141302345490593) (lf 8781623046772594769956) (lf 141302345490593) (lf 141302345490593)) (lf 1035913683047514123)) (node (node (lf 1335331) (lf 8265105214304626065460) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 1130514567211335702) (lf 1859779) (lf 1859779)) (lf 16175177957) (lf 1035926877187244056)))) (node (node (node (node (lf 548883) (lf 954875276826345496) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 1080962874132480052) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543813) (lf 1130496975696117792) (lf 15369543813) (lf 15369543813)) (lf 1080995317645164718)) (node (node (lf 918828892453707908) (lf 8412670146501176623132) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318121824393) (lf 8855401027962940342330) (lf 97318121824393) (lf 97318121824393)) (node (lf 12396644407632502292496) (lf 138004682096744) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2105595)) (node (node (lf 954862087519248530) (lf 1026913080728829992) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3288703017) (lf 1035944469642133588) (lf 3288703017) (lf 3288703017)) (node (lf 16711885013) (lf 7453367392674450538516) (lf 16711885013) (lf 16711885013)) (lf 3244321)) (node (node (lf 88521223397517) (lf 8412724198492798189612) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120508441) (lf 1130494775062216712) (lf 8120508441) (lf 8120508441)) (node (lf 57731139264581) (lf 8191327250706466537534) (lf 57731139264581) (lf 57731139264581)) (lf 810733698323546136))) (node (node (node (lf 2483134469) (lf 1117009263874179096) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 8265060179407863906358) (lf 125905692565637) (lf 125905692565637)) (node (lf 1613961) (lf 1103503965503078436) (lf 1613961) (lf 1613961)) (lf 1153054011731837104)) (node (node (lf 1695919) (lf 8264916056523206393896) (lf 1695919) (lf 1695919)) (node (lf 102816082649251) (lf 1116994970223198266) (lf 102816082649251) (lf 102816082649251)) (node (lf 48384216547348) (lf 7969714090555602108424) (lf 48384216547348) (lf 48384216547348)) (lf 7382745150)) (node (node (lf 117659959279767) (lf 9150666016837537234984) (lf 117659959279767) (lf 117659959279767)) (node (lf 1080961229026328744) (lf 9150593984532266614870) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14832738461) (lf 882787995705966614) (lf 14832738461) (lf 14832738461)) (lf 3211569)) (node (node (lf 6375596059) (lf 7896026217641687826484) (lf 6375596059) (lf 6375596059)) (node (lf 516155) (lf 1130494775330652172) (lf 516155) (lf 516155)) (lf 16040911075) (lf 92365016858648))) (node (node (node (lf 188423) (lf 123152416636952) (lf 188423) (lf 188423)) (node (lf 127004935774371) (lf 963870382929657910) (lf 127004935774371) (lf 127004935774371)) (node (lf 113263389532354) (lf 1130514568553513002) (lf 113263389532354) (lf 113263389532354)) (lf 2056403)) (node (node (lf 10805715081) (lf 7822239234749645635624) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 1117004865827717196) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564384979) (lf 5682263784414951669772) (lf 14564384979) (lf 14564384979)) (lf 3227913)) (node (node (lf 5972893717) (lf 8412535047308448284716) (lf 5972893717) (lf 5972893717)) (node (lf 134152566636692) (lf 1117018059967332442) (lf 134152566636692) (lf 134152566636692)) (node (lf 1008928926440472734) (lf 8191210140623480274976) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3228009)) (node (node (lf 2214830105) (lf 918833287144243252) (lf 2214830105) (lf 2214830105)) (node (lf 401441) (lf 1130507970007253012) (lf 401441) (lf 401441)) (lf 13282160193960349040680) (lf 1035922479140667416))) (node (node (node (lf 614411) (lf 7822194192156302082076) (lf 614411) (lf 614411)) (node (lf 57727649128487) (lf 1035927976967716918) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 1130522266477199422) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16712130791)) (node (node (lf 46732801122323) (lf 8412634124301227360296) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 8412679184486756958292) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 675616915288408076) (lf 66526963769431) (lf 66526963769431)) (lf 3195157)) (node (node (lf 102814874558611) (lf 8412670155297269645356) (lf 102814874558611) (lf 102814874558611)) (node (lf 135252682399894) (lf 1035953265735155812) (lf 135252682399894) (lf 135252682399894)) (node (lf 1013431976714764448) (lf 8191210146121038413866) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1080963973643681803)) (node (node (lf 3422871587) (lf 9150548929844295155764) (lf 3422871587) (lf 3422871587)) (node (lf 46734412128323) (lf 137998776467478) (lf 46734412128323) (lf 46734412128323)) (lf 15906676909) (lf 837769590141796376)))) (node (node (node (node (lf 1335429) (lf 1026932871938015256) (lf 1335429) (lf 1335429)) (node (lf 125905424130211) (lf 7822257256844736544822) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377182341) (lf 137999447359520) (lf 125908377182341) (lf 125908377182341)) (lf 1974385)) (node (node (lf 253963) (lf 9150548916650155622428) (lf 253963) (lf 253963)) (node (lf 96768366002312) (lf 1080966172667232314) (lf 96768366002312) (lf 96768366002312)) (node (lf 1728595) (lf 630578719991365640) (lf 1728595) (lf 1728595)) (lf 2105581)) (node (node (lf 47832447000599) (lf 8412724196293774934056) (lf 47832447000599) (lf 47832447000599)) (node (lf 62125695672337) (lf 1117009263874359380) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232909840411) (lf 8781623037976501747732) (lf 52232909840411) (lf 52232909840411)) (lf 3211559)) (node (node (lf 720662262378037388) (lf 9150593961442522431532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 32439015923739) (lf 1130514566271811592) (lf 32439015923739) (lf 32439015923739)) (node (lf 55531914428452) (lf 1071961172301643838) (lf 55531914428452) (lf 55531914428452)) (lf 1026906483658555416))) (node (node (node (lf 9463472261) (lf 1035945568885194776) (lf 9463472261) (lf 9463472261)) (node (lf 8412490009117514285188) (lf 9150503894947532996662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663051) (lf 1130496976098770982) (lf 1663051) (lf 1663051)) (lf 974931)) (node (node (lf 2214731789) (lf 9150359772062875484200) (lf 2214731789) (lf 2214731789)) (node (lf 102266125508770) (lf 954875278302806092) (lf 102266125508770) (lf 102266125508770)) (node (lf 119311307530437) (lf 747672311913824264) (lf 119311307530437) (lf 119311307530437)) (lf 141303889133792)) (node (node (lf 1677910037) (lf 7896017206044386557996) (lf 1677910037) (lf 1677910037)) (node (lf 3691421747) (lf 1035945569153761366) (lf 3691421747) (lf 3691421747)) (node (lf 6510338135) (lf 8781623039076013375510) (lf 6510338135) (lf 6510338135)) (lf 3195211)) (node (node (lf 10805829787) (lf 819754095341912116) (lf 10805829787) (lf 10805829787)) (node (lf 4228341807) (lf 1130514566540247052) (lf 4228341807) (lf 4228341807)) (lf 16577781927) (lf 92366090600472))) (node (node (node (lf 79790579942186610048679940) (lf 1080989262411497496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 127005875298467) (lf 1026920777310224438) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 138000118644778) (lf 1679437) (lf 1679437)) (lf 2007269)) (node (node (lf 1204243) (lf 819747498272145448) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 9150593979034708475980) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16577667287) (lf 6272559594774731063308) (lf 16577667287) (lf 16577667287)) (lf 3178765)) (node (node (lf 5972893705) (lf 837764094731173932) (lf 5972893705) (lf 5972893705)) (node (lf 3691307031) (lf 131948912394330) (lf 3691307031) (lf 3691307031)) (node (lf 53332690018337) (lf 1071944679627227168) (lf 53332690018337) (lf 53332690018337)) (lf 3285391)) (node (node (lf 87046200935750735069642768) (lf 954862083089530932) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5570650179) (lf 1130534358286712852) (lf 5570650179) (lf 5570650179)) (lf 61030076801099) (lf 819754091852234776))) (node (node (node (lf 80999653353768227677749252) (lf 8412526031313100505116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670245) (lf 1116992771199942710) (lf 3288670245) (lf 3288670245)) (node (lf 6376005711) (lf 1130534361507938372) (lf 6376005711) (lf 6376005711)) (lf 16577781943)) (node (node (lf 46732801187861) (lf 8412670153098246389800) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 9150548947436481200212) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332377) (lf 720652913172807692) (lf 53332287332377) (lf 53332287332377)) (lf 3227927)) (node (node (lf 102265185861787) (lf 963864884297777196) (lf 102265185861787) (lf 102265185861787)) (node (lf 450601) (lf 1117018059967381604) (lf 450601) (lf 450601)) (node (lf 1859683) (lf 8191210149419573297200) (lf 1859683) (lf 1859683)) (lf 102261695397899)) (node (node (lf 11208532131) (lf 1080962874132348980) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021381) (lf 1130494776270176282) (lf 55531042021381) (lf 55531042021381)) (lf 62129856929895) (lf 100061598367768)))) (node (node (node (node (lf 1597603) (lf 1117004865827602456) (lf 1597603) (lf 1597603)) (node (lf 99517413531813) (lf 8412553067204515938358) (lf 99517413531813) (lf 99517413531813)) (node (lf 1892547) (lf 1130534359092019232) (lf 1892547) (lf 1892547)) (lf 62129454063665)) (node (node (lf 647199) (lf 9150593952646429409308) (lf 647199) (lf 647199)) (node (lf 58827026571307) (lf 9150593969139103825978) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430150867) (lf 7969660047360073564168) (lf 14430150867) (lf 14430150867)) (lf 1941725)) (node (node (lf 84023517546408279848181766) (lf 9150593959243499175976) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 97318524526761) (lf 1035945568885227606) (lf 97318524526761) (lf 97318524526761)) (node (lf 51683154018330) (lf 720658410730946582) (lf 51683154018330) (lf 51683154018330)) (lf 3326247)) (node (node (lf 990879889489035404) (lf 9150611975841031946284) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 105015911211163) (lf 137997836943368) (lf 105015911211163) (lf 105015911211163)) (node (lf 1099004218327990436) (lf 999917871512141912) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1116978477548142616))) (node (node (node (lf 10000375941) (lf 123151745499160) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 8412670160794827784246) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1130514568285077542) (lf 58829979639883) (lf 58829979639883)) (lf 64877763379250)) (node (node (lf 3288473609) (lf 8264952085320225423400) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 8265105227498765598796) (lf 26941055131661) (lf 26941055131661)) (node (lf 9003002018649834406084) (lf 8191210127429340741640) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3219847)) (node (node (lf 48930482233367) (lf 8486313016404165951532) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 9150666042126304673878) (lf 1482805) (lf 1482805)) (node (lf 6376087631) (lf 7231979445490303877146) (lf 6376087631) (lf 6376087631)) (lf 3211601)) (node (node (lf 10671579287) (lf 8486340042399976734772) (lf 10671579287) (lf 10671579287)) (node (lf 105015844192430) (lf 1130534357749841932) (lf 105015844192430) (lf 105015844192430)) (lf 57731273498665) (lf 819749693805658136))) (node (node (node (lf 9740061028098951421958) (lf 1117019159478976536) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1035927981531660455) (lf 1116992771199811638) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 44535388872717) (lf 138000521101360) (lf 44535388872717) (lf 44535388872717)) (lf 991351)) (node (node (lf 10134659219) (lf 8264979106917989695528) (lf 10134659219) (lf 10134659219)) (node (lf 1433647) (lf 9150611993433217990732) (lf 1433647) (lf 1433647)) (node (lf 14430134423) (lf 7453151215494289850380) (lf 14430134423) (lf 14430134423)) (lf 3293453)) (node (node (lf 50031738740763) (lf 918828888023990316) (lf 50031738740763) (lf 50031738740763)) (node (lf 65425170161703) (lf 1026943867457142880) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332622901280) (lf 792723701350400036) (lf 53332622901280) (lf 53332622901280)) (lf 3187075)) (node (node (lf 123156108132508) (lf 954862084163272756) (lf 123156108132508) (lf 123156108132508)) (node (lf 14161584323) (lf 1130494776001740822) (lf 14161584323) (lf 14161584323)) (lf 60480320979018) (lf 963869282075574296))) (node (node (node (lf 95118293049477) (lf 6863008536317934354460) (lf 95118293049477) (lf 95118293049477)) (node (lf 7046766629) (lf 8486421110491804434490) (lf 7046766629) (lf 7046766629)) (node (lf 7449862223) (lf 138002266128458) (lf 7449862223) (lf 7449862223)) (lf 8121032793)) (node (node (lf 117108525670547) (lf 9150539916047970631720) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226795) (lf 1117009263874228308) (lf 12819226795) (lf 12819226795)) (node (lf 123709622509781) (lf 855760900383555596) (lf 123709622509781) (lf 123709622509781)) (lf 3162395)) (node (node (lf 18143888236565) (lf 8855401020266358947884) (lf 18143888236565) (lf 18143888236565)) (node (lf 434201) (lf 9150666050922397696102) (lf 434201) (lf 434201)) (node (lf 7181459491) (lf 882809985938522174) (lf 7181459491) (lf 7181459491)) (lf 136347495645191)) (node (node (lf 15235080355) (lf 1008905279691817012) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1130514567479771162) (lf 117111747289283) (lf 117111747289283)) (lf 61030076833871) (lf 100062672109592))))))
set_option maxRecDepth 524288 in
private def p35146 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11d473587390d8a1c140b482a1062a2d5a735c06d0d1a111c15088089cd306ec733c68d1ccb0be41e14e639c7e06ec34683c305f2394c6334e619c7e06ec346835106ae0f1c1818c489c7f026c07d8c59183e392473080a5039207140e08c8d17e2302471c813d1c7a38fc06e804f00da1a3472a80a3053a0a7c0b18a950dfe14d435d870b03ad395606e804f1ca9394672886e89cc3307c1e78e5f05f2319a72fc68d07851bc632386f09cbb0c0c1e14e5b8d1a05da72cc6bb0d96015a72bc0dd0146395637086e30dca1aec35f86c10e161c0437b81d702ca14cc08d4e418382387a70ec0df025124f637c87570e351dae08c8057069b1bcc152c75f0d95026e152868d01360f0a152c93d1c81026e04d830305f231241358c668137026c07d8c5900da1a3c34686470c860d343b5898912ae0a941518e41077e0f0c1a880a7015e0c0c17c8c4918ce090c38c86c10dca0f3c60f8e5512ee1f240f1838d1c3a263272ac76b0992154472a4e418ed6026c07d8c59014a07240e281c1037632345f88c0901ba390471b4e29930a0efa1a6ce29127a026c34683a9077e0f0c1a8836305be0be417f8c4918ce316402881ed048601b438c86c10dca0d3272acc8d1c7239521a6cc4900a20d3472ac0a31ca7031c6434e29927a026c3468bf11caa32341e180af05fe154462c84c91ca6035c06e8e289cab2fc449e809b0d1a14f471b8517181205ec07d80d718b2394e027868d077e0f0c1a882df0606048462486fb03da39461218e4f8d921c72725c57b0bbd266605783c2927b07240e08c8d181224ce28b8e368de30f0c1f8c30306e10d3671c86ae847b1c7405186c90dd108d61e78c6682731a3472340fb8d1a0bfc15a409b9c96392460f809b181206ac5f881a1133224f4131813901f604a41b18c4904ca09c461a8ba1008a389207dc2630c8603ec1a58207846a005c11e40fb8d1a190c07d413984c606ac5f8868d0c86005400d80df046e03ee61a834d041a24e40af89328137392460f81a10136025c0488999127a1a340bb817b031a05f40c780150036035c0728bd7177e2fc401680770dae1b6c35d86c10d721bc47258263046e30d4106820701f203ec0098139026a0fc46448ba1086631da725c1a10d1a392c1e14e4983421a340d181a51c9139360f682429c97068404e809b012e1a34057830305fe392c6248c59191a07b42a8854d09920efc1a882430e2e1c6c35f86c50e461be41538e4d181205ec06b80e501c22fc45eb81a5023a307c09c85651911393634786470c8606ac0af8bf109aa1a1c3e4838d1319392e34681b3035e39265f88c091c8f03940bd4e4581461cb4721c75f0dc139066048c1f1c7a38e4035868d0a2e26244ab82a302ca1c0435f86e3014638fe0628c869c7b05f40bf818117ae2efc71dc03f010d38e623d8e3795ba320271ac1f704b538ce34786470c861a12718c3031c5f07dc12e4e2d814e0f0a715c65f0d5526664cc86430d221934216859a9c4f19343238e2a933326647134e2b84aa16e2714ce1f1811389e348868f0c9a191c321859b0d06101c1fe89a7131a25a4229843d19013886349864f0c863882712c0cf00cd388e20384669c43102c25f4e1f8d1a05ea4bdc4870aa124f61e0893d12f6267a4cccc890cfe323a4c2c64706e125ee3268647133216e412a88b1071e1f3249ec93d07521abc4c2868f0c8e190c29e897b1c3b141c343493d930a263c29a893d19190f0634683bf878202ac1df4e1b8d1a0c1c30a80ad078526661d489990cca266c2fe86aa9c331964202852b097d385e0ff86529c2b195428786829c2707442af418782ba061a708c65f0d59383e32d834a8d13195428486889c0f19cc6fb4e018a1225be3398e0a927b0ea42988e01129e381c33c86ad0d5e18dc32f899f1c1e25bc70884e7127a1f32708ce01129e0ea429886ad0cbe267c3578e070cf238344ce85f91335383632a8e0c9c1f1954281899b0bf22674706c6b10d0524f632a84af01da03d41a5893c9c1719543444e099bb20082703c3a90a6225ec702c6670d59380e0ea84f10abd380629883a91bfd37f632a849f0a0637f26ffc6690d5937f608384c09bf7195433786849bf3034c1964df78caa1a0a1d1c68d074537d61d486ae9be7006c00e858a9be3080418082b2899b045c2664def85fe0ac26f6c2fd056537ae29585ed0822119a6f4c6570b361a7c25f4de787460e9c0fc8de585fe0aca6f1c4e309ba03aa6f0c0d10522019a6efc3e31b792b7624083e308a92b6656c8add0b76171c5724add95d216f45714ad995be2b742e08ad88d171acc3454ddd863a1c543af872c874f1a341d34ddb8eae1be26ecc1fb0ca5375e24184549bab1a0c33786710855374e06781b903b93746314863305f6373e24580b09b9b038c2544dcb8a4e11b26e4c6490ca213926e3c66f0d11124e23a849287c30f7c1f086529b8b037c08641e58a4e11c20efc1e5014a077a6e1c5110d15370632a868a9b7f1d7c39e4dbd890211326ddcb970a2e2e722a5c65b044e168a2a3c54b015a151a322c4a5094e19141a48db9846208740104db78a5e1a826dac43d0a3536ce29386a09b6310f42904daf8b6a36926d6c0e301d206626d5c0e902e936a66d48b0709d62cb26d4c4ef09ea2bd26d3c4a1094600826d2c1fd05fa09826d1c3150589) (ReplayFast.packedGroup 6 0x312c05c806905ce0c0c3468c0f077e0f0c1b181a1039207045f08c550e662fe2751c09b07823984181868d00da0bb47528eb1077e0f0c1a88363014a06840e481c11d6a3a8423f80b9057e3a5c02782ed00da028c37286c10dee392409b813d178a24ac7514e49809e046400680dd1c923ade56e8bfe9d6b2eac5d38bbb1752030c027813d08fe3ace06e8e949d630c0c757c68d1c4d3ab602780bf0506050405186e10dca1aec36086cb0dee3aae02b800302313aa63b0872e9d4b026c1e083030d1a2ecc39c8e2783760f0a495c03900cd1ce6176806d06061a3460883bf078602dc1b181a1039207045f18c6317f61cce09e847f0302395a1e0c3c1060608d404d868d0e72389c0d081c9038a07040dd83bf06a21ccc146892b17b60f3c5f1492b925611fc746804f1d4a30445fd8c4b172604f406e82ed017a3a52753ce9b01453a9674682e7079e3a8e0278bf31716037405f81411d2b3a540514e858eba1bda495cea118c51cce742823512561cca750c3cf183524ae34786910c562b741e78c0f183a305430d85db12553a7e5f7813d18393a76348868f0c553a6e37b8e998eba1b92742c23500823a143994e97879e2f6a74ac6e71bb60462742c26300ce0a0c1428b9e8e673a346088bfb18962f8c63182ed009e037409e847f02321bdc36086e51d0a028a364c6c90e653a4e1418b889d233a4460281b317b13a460d581af17d93a3e2ed8be69d1b01ac0368bf887830c0c34683c107853a2e5fd81ab17c53a1e0ca8e3a9cf31fa42fc87ea91bf1d7c37943c18d220c0c11a82d7013602940d081c9038a07040dd83c100da0bb47438e7904c6237c744c03700cd3a1e6128bdd17ea302c61880c308fe3a1c09e8e569d0f05f40bf8087007e2f1a73cc09b060608d41e082ed00da06ec0e081c503920684052869105ae39e46088bfb17c6318c23f8e83172600dc043817d027a395c742c0c518bd395e0278e569d07013c01480bd02763a0602b8e7f8146390e72186ca9cf3026c1818235078207ac0dd81c1038a07240d0869105ae0af41e78bdb009e392473bcadd18290f060dd81c1038a07240d0868d18962fe45f08c55181e0b9c03580dd009e11fc06180a30dca1b0437b83c1077d1c163ab87049c930bb4036847d0bb6262415487230d7e1b8c05180c317e6145c60d48df84ee09f45c947398d1a02941e142358d1a237a04dc6910d1a026c11a8e5306061ce416b88df83fa0ae239cc68d077e39dc7298e69183e392411a8c3506a20d8c5f8804f027a39e408c86f30d761b2c39c828f174200a405e80568e73321c1a88e5306c62fc40278e69183e392409e8e7902321bdc36086e51cee026c39c82cf18b201b418186930d1e1a3406283c3039232342b88e390ab2028c48d82a311bd39f63468e7b83820f0a73cc0d701ba39046044e77846a30d413f8c8e9ca708d461a8c4904ca08d404d86910d1a394c0d08e49183e39a416b8e7585fe0f0a729ce5318ce1a3473381c51c51394e11a8c35189207a404d86910d1a0c2416b82ff0572006c7208c0900d639d47298e729ceb0bfc71f84731c7202c40e48c8c9ce70b8c028868d01461b9436083bf0e320d441214e7186a20efa1e0c351027a046211ac3c1037608d2152c2a50e290f061e0817d1c7e077411ac235183d389e3468e5c933306ac08c43c187820d4439c809b05a6319c4cc8ba1009a08d460f82d118b20b8471f868d07860c0c624826d1c9a1c5435d8e269cc7063c72d4e27850602fc02686cb03ba06545eb80270296015a4ccc68d077e1ce404d82d318ce010411a8c1f1cc6312413582d118b207b402882e100da38fc15d86910d1e191c321835106e204e41218c0900ce1c5438b82230d761afc64786850c56389c39687010e460aa44cc8dd3032a02145eb845115b2036c640843d02ca024418e861f190d266634689989cc738fc18181f7051a02c4211825c846b1ce404d82d3046939563af87148e732efc04d8e611cd2307c05b82f900d21a447318c5905b61ce473981c9038a07046468bf11812060472a813b026639c272ac0dd009e38e47248e5501460ba4624828b04b60d4408c86f30dea1aec35f870b0e02075c29a81649ce7026c7338e609ce32f5c5d080451bc11ce604d8e6105f2397c5df809b1cc239a460f801b1c8230240c08e6318b21a4416d81f718920ba4028801f016e392403480ad0392071422a8c8d17e2320471c80dd0a2e1ce2737c7610e01398e5df809b1cc239a460f80b71c920be403482bb0d1a0b3415c8c350036007c0178e411812060403b86d70d761bfc1e180ad0392071422a8c8d17e2320406e851702c93986348868d05b20b7417f81689c7f1a34716c0a51c5905a60fc82b8813703ec62c809b1c7e39a463382bf177e032c07d8c591c7e39a4633809b057e2efc15e8c350082021c0ca8bd7031e3024730817d02d139860a7814b191210c45d04169813603ec62c8e3f1cd2319c15f8bbf057a30d40208087032a2f5c170806d01b6398c0b48bf1009e06ac73081190dee1b0437280a31cdb2b746408e6b88ea321a0b4c09b01f6316471f8e6918ce0afc5df82bd186a0104043808b02d22b746408517191a138c0dd868d133215420b4c1691c6d1ce60b286c581461c043b086e282d3319c15f8bbf032a2f5c06d845700da1a443478c870c5e)) (q (ReplayFast.packedGroup 6 0x288c1b6828b06921a144e08381155d3cb632186470d1e1a3409c836f14460dec3428aae9e5304cc7968f291e612a861078aa09e530aec37681390c8e1a341b78a230766316c7948c4c9e633cb419cc33917f93cbe1d98e4c9e5b1afc78f86470d1a0efc1e18f09038a0dc2795c6670a6e1ab2794c2bf176a0f3c14e8c129e4731ac23e8c748ddb1a343764eaf8d0a2842377c1c1078d1bb615b82b5003602ac70f433d83ce0ada099c3af02650ce61e48bfa853b06dc731413387360e7419e833b06720a7415d86ef026639f45c48eaf0dda2ea416082bf17ea0a445fd4eaf9e3e3abc5f98f11034207145ec804f02321be43ab871b1c9a0f3c5fb828f17f53c4678f8e5e8ddb3c7c34686ed1e222f62376c13717863a1c09e8bf282670aec5fe8b9502722f9438a8bb501923b0c792818f179e304c099813917ca0324761818f182606947928bcf009e046437986f90ebe1d5c376871b1e5239340198c3b051a309a38ac2c1057e309c1488c5a8ddf1a347918bfd02722f9438a8c13036e05ec73180e1176a2f3c05a81350ddd1c5609c8be5017a04ec3774139837e04e2377cf27009a0aec02b86cb0d9a1d7c3b087150dde393461d8f29176a0b0415f8c270516316a794c68d1e4a2f3c07c817d02ee05e40528015010d3c963468f249e4f1a340128027176a2f3c792c0e1032205e2791c04d00da1a3478f8e7d078606840e281c903762f646028bf3017a04ec08c86f90eae1b9c0518f2188f63ada73ece7d1e3f0c1c17c86be9e3b0c1c1e14f1986760ed41cd4e8781963a1a714c6ef0ec21b3245ac3091e1638a404d8f19116617e474e88b49e372fe42ed8bfe9e330c2471483c104d60a146234e298d1a0c1c71483c29b7736ec5c4454182be15046024f178d1e1a442458ef89c530c1c05681c50c2a16d47144f15850a322a785c68d077e3c2c18486bf060e3c4e323868d06e23c460e283c29e1f0b841718c369e1b001402d4f0b86121afc784c68d077e095470d4efb80723bea783c47b1c893c1613c8c209e0703247614f0181c2390277fc0a51c753bf677e8eff174a05fc5d44eff830a06045e14efd978a2fcc0c18baa9df71a3c348806701523be631986109def30540d28be69dbf3b7c5ec81a317b53b760d08c0f034606945fc813917c11c863af872085870b0c76e8bb09deb03240334ef395ba313a739c1ed1ce53bc617f868d0572079c7394eef8eba1c62776cbe117962e44775c13502310b0e16182bf18453ba63ae86ce9dcf2b745cb4ed780a209b476b4ee5809e028c74d81209dc7031c0514ee186ae29ba5dec0c3017e2e2a5bdc6910d1e1934323862b0b720c545bd85a7177a398c6034edf834a06ac5f94ea98e463aa418e4edd857a2eb275dca750bf629ba35fc6bf1d753b5e01380569d331a3432381bb06e20f1a35fc68d038a39d435f4e4595ba30fa4c2c7610db11b06722831c8d7f026c1e086c10d7e26141318e988eab0d4472646c1838a04e43aa83c101361b045fb85a7180d1b0604d86bf0bb607143aa83c11dae1b043998c449daf026c3aa83a90b563b5c3564edb8e66320a76cc73317753b5e3aa809b0d7e176c360c6910d1e145c2fd862b16ad1afe0e281391d1a1d5404d898505ce098c1e0868d186e2fe40288add0e663b5c6278c5508fa06bc28b80a30dc61b9435f86c10e6e1c6476c8e7104853b6656e8c4f08fa00442fe84489d9b01040434755838a04e404d898505ce098c1e08add0e661d547668c3718aa2fe4627847f00de3b5c02881c50e66315434681af01461b9436083bf0e320d441244ed7818e3142766c68d05fe0ad415c821305251d560e287330272026c4c282e704c60f043aa8e990bb63b545fb8ecd18893b56036805103da3ac4769c2a90e2e3b3e3b087229d9b026c1e08263130a3a642ed864d0c8e145c2dc8b509d3301b40e2873315ba04e45ff8c3f18fa06bc0f6847f1d9a39ca3aac3150ea91e2674c87188eab1ccc09c82e704c63b3c23e85db0c0a1d5436087190f123114768c0511d611e2613186910d1e18ac3c48b571d62145c5fb4ecf80da1ccc56e813905ce2ffc61f8c7d00a23ac423f81af0e321b0437280a31d9b031c63c4ecb987e2e5c75880bf1bb93b260d181811d8f028c03c8ec58dc21d7c36b4ec3806e021a760c68d0bf22a9a75fc693006e00e40ce4ebd8dca028a75ac1e705713ac60f68244930b0f0404d89851d76071409c8eb117f6312c75e8c6318723ad4326864715ba31742dc85db0a2e2d4275ec1c50e653aee1e08e298d1a38a275ac5a718c93ac634682ff056a0b441494ea380360ae2750c2ff05713a7e7318c10930b1a341df83c10136261462f4e9788fa392656e8c5c930b30e473080fb189607b4178826300a20d4412187190d821b945d98069017611e405181a1130a04e45fd81af18c60144034847905e21c6436086e50176028c0d08733890e1aee271855087831a341818ebb01361ccc75183c106061a3471386ba8e73050474046bb9cc20c0c34683bf07860d441b181c903821aec39c8bb28d770bb403682631d6a0afc05c8ea11d2e11fc02780a30dc21b9435d86c10e5a1bdc18e8e490c363a7a399c3c11cc203ec04d8bb11d621cca75dc1a107853a8e1e08e6101f60c0c04d868d1d462ec471387329d731bdc08c4ea581ae03747208bf88e67) (ReplayFast.packedGroup 6 0x1347b88f670eae3dec0db81c3183a1c446454f7b8d1a0ebc50d47118e221be40d0804d0d1a04ec08c811f01ae14cc7bcc17902fa075a7b8cc331832315a397cc0f1832302a21dc0bd1839051e0e0814706ba3dc4120c27518e5051e0db81c102722f6c5f28147079a3da20a3c13903862fb47b981c117ca0bbc0db8bdb017a068405680ab009a1a347bb80a30dc21d7c36b8147174e009412088a5178203840bc817d00f2115c2288be708b62fa2120c139028e2e9c01281c317da3dcc0e08be505de06dc5ed80bd034201340558f7701461b8c3b086bd0dc21d7c36586d702b204cc052868d00ae098c120843b02f205f403b82bb065910ee09c81b717b602b400e80d701c211540098bc117ce10ec0c28078828f04e40e18bed1ee607045f282ef036e2f6c05e81a1009a02ac7bb80a30dc21d7c3658f251782009c0a3805704c6099c5ee872f1d993dde036806917c23dd61678ba69ee711ec56e8be69ee306dc0e080ab009a1a341ae8f27182602f409d80570d961b343af87610dc21b647b8809905c60ba462d8c4d0dda0b3c15c82bb176a006c03b817d02f13dc60e081b7182602f40e18c710342013456e8c6b00de3dbe23d80a29edb11ec7b5cadd18d53da662d835d17c51cbe09c872f17b93d9e17481ed00da1b9c38d80a3049616942ff86151c7232327b2c68d05f21bba7b1c0dd035601b41ca835d02c63d3c74287028e531d2439441698d1a30940b48c4a9ec30bec30a4f5f9ebe302260cc1f918313d7e1ca8c58859f1a3416782b49ebb3b140514f5b8dc6028a6dfc0a31b7e123a7acc0a3092a36fe6df86e09c530bec31440f99c5203e214ec0bd016a303414e8bae9eaf312c1ca8c5a9eab0ff46dc4c198d1a0b3415b48a5826a22925bdcc1916f52a86326864715413d4602680b51ea13d4e052832c9ea301dc02c86db9dd21b6a7a7c0dd02313d361ca82a69e971274299851c9e93181c7a3c68f0d2218a27a2c6930d1a0bdc19680a5019a05dc70f80e1033d05360a6814317813cfe17b832c9e6f1a4434682dd05b63bee17a82b89d5f1a3443d4e938dd2028c5e1c47b1ced22960a38bda826704cc09c83410c8e1a341b7837103823972099c1331e7e2fec7498f3717e63cfc5fd8eaf178604cc13186930d1e1a4401c80671dea029c0cd8efb18023024317861d10c2073c4524f379d5e2f0c09982631e6e2e247a1c0391c493cfe7578bc30266098c79f80391e8303440334f3f9e6e2e2279ec64706d93cde79b8c068dbf1d2436f4f3b97ea3ce606682d306593cde14481329d9b03341698ecc9e6b39a45fd4eaf81da190c79a834b1d5d3cd61be813291271a4c0ce8ebf1de921ee0fe82fd05711e6e3cd87e913be03cc43d479b8f3603c407a88928f3720ac07b879a9d5f04cc32186470d1e1fa41c78eae9e671a9c5f84f3185ee096a796c0a31c87390c02c4f29802a00dc0cf8178983330645ed8153170d30660a1813f17152dee5f58c1902762e6a4e0c0a51255231617b8e348e5f1a4c05580a5036e0cb4169819e86830d0409946f19d0a1c921a0c37707121ffa099c6430d1a04cc1a089c1036e05ec07086f111ae0dd41a588c48de31cbc08a864706de1a341a089c1036e1cbc08a86f0938304cc34688e3075e0d045fe8e6903760efc1e18bfb06a20b7c17f8303060e2fe45fb809b13820afc5bd47778dd2028a397c1330e5e2314321834b01da0d0434688e3075e390473481bb0eee0efc1e18f0106c60d4405382df05fe2fec5fb81dd17f227040ca82bf175139065fe813917c91cbe099837f0f6d0d06346813311c60ebc34681330d260d043978bf302723c040e08e4102ee2f6c5e28015033e1edc77a813517151cbe099872f0f6d3b4e24e853d0a391cbe3978341026605240a8877702722f0c5c480391c7e019a3bbcbd91e022f02397c133027a1eda1a0cbfd02721a3409988e30c8e3c641b788d6826704cc11a83410eee3b4c3978f1f98260f3c62d472f9da604e462d868d036e05ec0bb8e63003603840be8bb5179e01a405c802d00ee1b643b0872f1e3e0ae416f8301063a31d430e8c6c9e3f190c323869105b20dbc1a5895106ea2502785c2b918993b4e09c86471cfb0dbc553c68d075e3cca4e0c05117f23a340f68ed31c991dde11a8bfb06820f245fe4341846a39f47858bfa846b04cc34683411e3e39ec09983410d1a0efc09983411e3e191c34683c3038a0dc43468f1f0786072460281c517b206847348bf305160a3c784823517ea2e2404d8bf91d1a11fc1768e8286830d045fe83af0eed0d0609c864706de1ddc1a0832712a20ebc4e08be486831ddc1d7864706de1ddc321868f17ca27044a8834104461a146398a6914ee171c53a43418c860d2461389b706820e6a4e0c6430c8e1a3c1ab837506f630ec14583491d5d1dde32186470d1a256c193831f0eee3cc409c836f14460ecc5f2835706ea30ec4e0828b06912a862dc84890c211dde3468aad077e0f0c05681c1038a184404d8f350bf6095455341338d1a3cb478f8e7b1e5a3c7c15d80fb1e521a3409987770eea2fe45508bf71e6a0ba40f681c5055a0f1c39283510eba1c647264aa18c861934348868d05162fd41a4859d1542270279acbd90c8e1a345fb837106ae288a796cf2902663cb47984f338766288a798cbfd0c86191c347868d0766))) (q (q (ReplayFast.packedGroup 6 0x30f609d80bd04da0b8c3b545ff809a04ec0d08f4f0df21d5c38d86f30ebe1b2c05e80ad015617fc61e876b00ae0bc400280290dba091e1238e938b4a185261ec26704ea3dc25dec18100ed1b7662c8c19186917fe026813b03423d3c37c87570e4e1c6c373806b017a02b405280ab03da0ba4051876b0496098c2d2832d0c2a0aec15482a71ece17fc1ca81c918e90ec609d80bd034202ac02683b100d63d3c37986f90ebe1d5c36586e70e361b74131826d04ce09d414f8f3918650a7e0d080ad015605a40f682e90146092c74b85a50c2a319a14ec1cd028e1a4c0cd829d076201ac34981cd028e066c026813b03420ec47a786f30ebe1b2c37c87570e361b74133826d04c61bdc3ae870301ba05f4055829f02ca058c28b871102d2318c14d81c91ead1c4605582cf1e7230c461181c91ec6309a36ec13b017a068405680ab009a1dac02b82e305d20bc4002802902d2091c16785a50c2a31621d8c13b017a051c0d080ab07621dac17182e917f60b3c5fc43b1828e02ac131826d04ce0ec214fc13b028e0684026829f0eae1be47a78eb6853f04ec05e86d1053e0eb21d8cf3b17f50a7e38d8693039a051c0cd8add005200140558c2b0762098c136829e876304ec05e81a1015a02ac026876b048e0bbc17885a518d6185472943ad809a016214fcf3918b90a7634981cd028e066c0be813b017a04540d080ad009a2fdc03580dd1e9e1bcc37c86f70ebe1d5c3ae86cb0dce1c0c0b18165053a30fc22884651f1a30f214ec06b0342191c28b8c4503920dcc61d8aa7075a10fc0514147815a02ac323868d027207040e181b7028e3a4c1d8829f06e60a7461d8c45181a3e447c98c370dda0ae415d801b003e05e422a817d187e01bc1e68f7b18721c441678757175e1b7403b429f815a02ac7578f99177a3e2c14f4bbd80da01bc779429f9d5e0ec474981b703820684026829f189a303c05e813b1f3e028c3728bbd0eba000c75c4f9f9d5e02b405582f31eee31625dece93036e3abc607813b017a07046268f990762068405280ab009a1a3437086e50ebe1d7436b86cb0dee015c08c826301ae0f340bc8c4b02fa0cb47d082bb00ed0a7e74981411f3e0ec474981c10342013414f80031e4e04641758ea6853f3e7c1d88e9303820684055804d0d1a0a7c0bc801b01ae046437986f90ebe1d5c36586e700ae028c13182eb05da09742da8c74853f06dc029829f177a070414f8fa702fa3e641d88e93036e068402680a30dc21b947d0875f0eba3d4438586f7057e047c7d18c109f4f0bac1708c5a853f05f47cc81c1034202b4055804d053e3e7c7d080a31f4b0bac1768f7718e93e861d88e93036e068402686e10dca1d7c3ae870b0dee046408f80d91f423e8e29b81d69f432eac7928bc49f3f06dc7cec0bd1f37030460b429f82fa056409981b70342013405a8f5105760a7c05186e10ebe1b2c02b82631e893e660db81c3038231c41e58c1a87633a4c0e181c107620d546384f97815a02ac23e8f7719193ad62ed8c7c8763051c0db81c1034202b4055804d0d1a3ad414e8c3b181a3c1c7c88f93186e1bb415c82bb0036007c0bc845502fa30fc03783b10ec21b6403b8baf059e3e561e68c3887631b8c1d880a29f27051c7c88f071d2606dc606813b038230ec14e81a1009a01b41758f2c9f2300940138baf1e4a2f227c7c04d1f1b00ac02c4eb5815a02ac75a8f8b88fe3ddc71c4f8985e631627c3c6111f0b1a3c34886329d6b3a4c0e08eb506aa3daa7bccadd18553ad67578e9302b204cc0e08eb50bb63cce1aa8c4c9d6b0d4474981c11d6a3ccc7bc85b51f030d5463a4f79815a02ac130861503ee30d2799c06f1d5e3a4c0db81c1034202b40558f331eef16d430a4f3398ea307c62c82eb1d053ad6055826304b6097c0fb85b5186a0a046474e93827207045f281b7114b0f2c5ed443b8ab212520a3c1b70386070409c81a1015a02ac026814708762f6c5f28bed017a0bbc7b988a51eee028c372875d0e323a4c1338bdd18322f840f6824b0b4a18547994e9381561a3472682431d6a2f82452c139038210ec5f281b717b60f345f1443b836e014c21d88a5177b02f45de8c10914b10ec0a381390382191c11f837302b204cc0db81c3034202b4055804d114a09b41338c5b18c630440b48f670eae1c447bd48a5828e06dc0e18139034201347bc82ef0ed6229409d8bc518363c945d580691efa1c743a48e929efb02ac3468e4d04863ad4607476b809a3aac3a4871d04860034002876a8877051c0db81c3034202ac026868d08763de41778f811efa306c09d8eab0e921c7472682431f073ad462a4eab809a1b4c37d8eaa9f0310ec7bc82ef028e06dc0d080ab009a02f405a8bab1e4a0b3c5e28c0f026a0364726893d02313df621d8f7905de051c0d080ad015601347be87570dce1c6c12182490016169405186151eff11fc71c4f7d88763de40a38f7d0e223dfa3c4c78904913dfe0a381390382191c11f8373036e070c05680ab0d261a3c353853d0a6a307c30a8571084a292a7bec43b1ef2051c09c81c10c8e08fc1b98f7a9ef3051c0e081b703860684026868d1e4e304c63880bd0276015c36586cf0ebe1d74379870f0232047c06b85371ef110ee0e0827518e602ac0db826704ea10ec0a381390382191c11f837302b204cc0e181a1015a) (ReplayFast.packedGroup 6 0x156443443b197de07141d88e399c720bc41798c3a9c7331241778c7487633a645f781b9038a3ae40a381a10156013434683b11892302460f8c75191a38e403580a30dc21d7c3658f6318b20ae40fc8c3502a20a727b1c147181201ac0d0804d1c72028c37187610e461c04052839503da0a9c15d8e3d1266059a1d8ce9917de071475c8147076231146388c051ec631541ca8f7508fa3d9a7bacf6318aa07b40a38c0500d6068402680a30dc61d8439182ad0bb63d9e56e8c7c9ec7051c602806b034202b4055804d0d1a0ae400f81f908aa30c463e8267005211f47b943b19d322fbc0dc81c507623d8c7ba8f671ef630347ca8c3a9ef702ac7c68f7b04da099c0b44f8d838a06e4055868d03ce07a438682b902d23df61e68c0e9ef711fc0d0804d00d6028c372875d0e321b843af872d038a06e411e824306a23df47bd8c151f17145c1864f7d81561a346268c5b056a0aec2fd831c9ef70f34186851718b93dd65f781c50372051c7ba4f6397de07140dc83b1028e3d8c7bacbfd17e60f345fd43b188fe3a640a383b102662fdc7ba8add1e353dd60a381a1015601341678c1917522fd4034802504ce3dce0518f718dc21d7c365805a87632fbc0dc81c507621a9c60943b188fe3a640d0804d00d6028c7b186e10ebe1b5c5f781c50d4e01ac055868d189a0ad416782bb07622ed27b3c0ad01561a3421b8455003e0ae47794f639d322fbc0e2847f0342013403580a30dc61d8439b8add00d611fc34686a718d6145c2ed8a9508923cee1cb8f0b8d463c2a79cc35f06b30d6431f4e778d1a39dc6094f0f8bb62a5274ccbef03723e7273bcc15072a176c28b8a9497df3ae40eb8147034202ac026868d17b22f7c5f6806b1cee3dcc7878be1057207e45ee82671d322fc41788bef047a02fc05a8f7517c52fbe2d38bee9d33075c0a38bd91d722fb4056868d01563c3c5f082b9003e11545f3851717be07e45ee8267056a3dcc73b806b03420134349868f0c2a18442d28f3b047a0bbc1718be517c63a641938bdb17d215c42ac890c847b08f41224f0f83ae3ae45f68f7317be39dc0a38bd900d6068405680ab009a0ba47878bf10c2a169479c82450e3a1d2437480a31e7703045f44f3984ea2fba787c1d717be0ba475c8bed1ee6051c5ec806b034202ac026868d15ba2f9c28b85db152a1a8c353839717ca3a645ed80bd01461b8c3b0873708923c2e1eb83d90c7d3ae60eb81c703922f940de88a49d6f11d40514e7781561a340f381ed05722f82388c47d1ced1ae615c8c0e83af075c08a814701561c4439786b917fa3a645f9472f837a072460946b98d7209c4055811503ae1c4439786b90c8e3adc1b983570e1a01ac0d0804d1d72090c38e87490dd22b74635847b014603046364eb9815a02ac34986910d1a0b8c17482f118b6313463a82b9056a0b3c308801f176a0c9c22a8c6d08da31ac22d88cc9d6f1ae40eb8115015a02ac34986910d1a3a641df835115ba305428b8eb705c60ba41788c11181e307c07d82cf0c222eac1938c1708da116c4754eb7809a2b7460a847b00d606847be871d0e921ba47cd80a28e5f31c474c8c1a8e231ae40eb8115028e191c1d4835d06e63dec553871114321cbc5bd835d05de068405680ab009a3adc3a4871d049216942fe861519193ade02686fb02823d3a36fc0770dbe1c7273fc68d177b0ebc4654b7b84ea322a397c06b06ba0bbc08a81a1014a02ac0268053037a2ef45bd8f4f0df21d5c38d87271efa098c136826718221cbc19681ed072a391615d82a6977b06f403581a1009a2b742698c150a8e10fc21e8553182e03046df4a19980a06f45f9471186ba3dec1d78531022a191c346864f0a6a14f450e8a190a0a139235cc1d7022a051c055864717ee303474c81bd06e630ec622830d0a2e3912232c3b314310c361d98f7a853b0134133802900ad091e06e806b061a058a0ebc13b017a04540a381a1014a0134346824706a20efc14e835d17fa01ac0eb870d18da1ae40118025005200ac5da8c2718d2022476684651ed231ac13682e308ea1c3e73f805e8d73051c5fe80dd00d6073408a81cb027602f40d080ad009a1a4c34780590d961d7c35c86f30026046c1e984c908aa151c635857507aa10b4634470d81561a340f381ed1e15075e09d80bd034205f438881d70e1e1d74367870c8e2307340a3868d06a20efc1ae8bfd01ba04540e5813b034201342a985470992046c379875f0d961c3634981cd028e066c0be868d06a20efc1ae8bfd022a072c298813b017a013402c805f0052098c13687111ed10c3638187010eba1d8437b870d02360a7e0eb84c90aa6151a14ec68d048e0d441df83551875091e09d80bd022a051c0d0804d053a091c5fb806b1e9e1bcc37c875f0eae1b5c36586e7053e028c1868c210bff00a413e8056861b02f4052804d061a015c0118025175e3b340438c3905a23c3a186c14717ee01ac05e80a50156098c1868c391d9a0cb45d782bb076300945de429f8c8e3c1c62281c906e630ec7bd8aa7087e3912123c13b017a051c0d08c3d053e2fec1238bf518322fe4174876b04ea301a123c13b017a051c0d080ad0156013413381e90ed63aac178874918121c74123429f834230f41d8813b017a01340358f4f0de61be43af87570d961b9c38d85ff17660a7c012826700ad)) (q (ReplayFast.packedGroup 6 0x222722c68d072a2a5456e86a71d6938f660f8c751c7a0e5415d816b001a0a9a61acf9f18991bae37580a282c3051c0eb8eaf1d1a068405680ab009a05840dd81bd1f5a0a7c7d58f9701461b8c3b087231f5e2b741ad86cf12671a9c63e46cf872a07ce2ed81f286c32fb428b8be686b724cc646416183ae068405680ab186a07240e3835b053e05843678add1eee3c8c1ca87110e160d82388cbf108fa2f9a385c04d0e211b3e7578f770e5d0a7e7d28eaf189a3ddc74b416186b630d40e3814703ae3abc74681a1015a02ac02680a30dc61d84380872315ba3ddc123816102c6003406e82ad1d1e2fc20b0cc3506b6091c372875d0dee1b843af870b039214c40d08161072a0a7c60942478dca1d7437b81c903ae3abc6268247181d0d6e61a81c706b63ebc367836186c2307a367c1d71d5e1cbc050815d02fa07d40a38e8d009a05fc0c08e6d08fa2b745f38bd1176e04ec7668eff18560aec01481eb054e1c943ae86cf00b11cbe779847d18b10d6e61a81c903ae3abc7d7835b0bb33a5c7d1435b986a07240e38faf02ba05f40a381d71d5e3a340d080a5009a028c37086e30dca1d7c3b0875d0d961c0439187370dee395c56e835b183e1cbc60a80110bb61114155845700ea0aec0468baa86b7056c0ae817d038e07240fa814703ae3abc74681a1009a05fc0c08e4502763e547a7849d1cee3ccc2ec85db06b631aa799c13b028e075c7578e8d009a0ab400280589cef0d4463a8e37154e17741ad4e4597822e9c7668e449caf051c0eb8eaf1d1a068402680a30dca1d7437b8c0f17c204ec7998f4e986b051c0eb8eaf1d1a0684026868d1f563e5c73b81cb1f5e026c17680a30dca1d7437b8c3517da3e8460d4c35986a075c7578fab028e39dc0e58faf01360bb47cb8e8d0342145c56e8c1517ce04ec72b4c35828e075c7578e8d1f2e06840268fab1cee072c7d7809b05da028c37187610e4605f40ae8fb102ba05f40a381d71d5e3a340fa8f97034201347d58e7703963ebc04d82ed01461b8c3b087230a2e2b7460a817f03022f445db8ecd1dfe0aec61a4e7783ae3e5c7578fab028e3a340d0804d038a3eb41ca82eb014639dc37187610e021c8c0b18003001a0a9c15d814703ae3abc74681a1009a028c370875f0d9607d405280ab1f260cb27cbc0ad01563ddc7bf8f971ecd39de0be81d71d5e3eac0e28fad05d60e540a38e8d0342013405186e30ec21c8c7d78e77191a3ec660d8add02fe060463e8bd51776176c77f82bb055539de7d685171c6e0f2c56e8e769f5f075c05680ab1eed3eb66388add0a2e31aa7d5cef30a2e31527d4c5db18d53e8e62682ed18e90a7e5e1813b053e3e527d0c13b1ce339c47a74f7984fa3a0a2ffc04d174e054476685ff17b930d60a381d71d5e3a3415382ab03d630d42ed8f789f3f3db462c4f9b8086021a7ccc13500b139165f08ba717ba3bfc0f58e449f2b013409d811a9f27098c02d4f8d83ae3abc0a38f8982663c6c6044f838bb611227bdc5171eeb1a9c6404247828e075c7578bf9034201340e38be102763d3c1d582469edb1a9c62a4e9785d63e22388c13b048d1a962ac8f5883eb075c05680ab0e2207d462d8f77078107d638880ad01561a3c34881f51d2e3be463341f583ae3abc3888c4b05d6051c5fd83951d1a068405680ab009a1a3405186e30ec21c8c56e8c5d1eee319c2ed8a9503e70ab4352851903ea07cc31f401185d60e54007801102d611041564eb987963042388c0ad01561a3c3488ef90e210d8623e83608e2301340a381d7079e0f0475783b107923ae21b0c71108fe3db21adc36106b618fa7b6c1bd1ecd3ae67578e8d03421cbc6098bfd18ea313463881b91eda2f9405180dd0dc61d8438087371ed6176c28b844907ae05ac1ec8c218d460e5c31f4bef82763d3a5e1cc71038e2f925bdc6e10145017e026805e87633e9c1728c4c83af2fbc0dc81d7181a02f40a38bf700d630840d0804d1d72311478380a30dc21d7c39e80ad01560ec43088617087631020ebcc21015a02ac1d886150b4a2fbc0dc8eb9028e01340eb8c05183601ac05e8b7b17863d8e6418c1d95ba11d463e4b7b83ae3ae45bd4bc38342028c372875d0e3202ac346823d1d623e0a0ebcc21015a02ac1d886150b4a2fbc0dc8147034201343468c1d03ae2fcc05e8f210d720ae400f81e708aa08f40378bfe8d733a345fc81ed0479075e60e8c21015a02ac1d886150b4a2fbc0dc81a1009a01ac0eb86b91f362f0c11e46b981561a340f381ed0d71075e0358c1d03ae308405680ab076218542d281a1009a1a3405e8add1ec6079c00681ed05723bcc23d851701461b8c37287610eba1c0438c816b076a09227b1c23d08ee30ce23d8c78983b075c5f781b91d72051c136826704ea30746038c650d261a3c3468c330ae2321456e8c190ab231fc62b85171d330e5454941d7984202b405583b10c2a16945f781b9038a3ae40eb81a1009a3904609870d18e201ac05e8f6d048208f2610c0ad01560ec43088bef0372071475c81d7028e1a4c347868d18420bbc17182e91c82304c6388c4d18b60ad4167832718e6066c5da857118da09d474c4c21815a02ac1d8861117de06e40e28eb9028e1a4c347868d17ee303461d8c4505d60b9461b8c39056a0b3c60c8327188e066c5d78c210ae231041408e998302) (q (ReplayFast.packedGroup 6 0x11f403581ad009a0bcc0518519004a318c136815b0c36322a0adc2f301461b943ae87190d1a1b0415d82b703ce08f412185ab0b520d62012c6e30ec21af4370875f0dae0584035804d0d1a0bd416782b505722eec15d81e7004a177403b843902b6004a752c3c918cd3a3e014805a9cef1a9c6434e6d817a02fc0608c6d18be395e7348c1698eb0d441e34bef87ba0334238470b813631d20b0cadd02c11776012807a82c3145c0eb8f7f035e01ac0b0870b189e2fbc635830305f2177473b4bef83ae3dea385c16103ae145c72b435f8b4e31fa0f8c0a30dca1d7438c823d049207c41af863e8bbb02f405f8e6d182905860eb85171902058462782ed1efe06bc035804d0bba028c05e80bf182a31747348bee8bbb075c28b8c8102c2313c17681af00b2013434686e50eba1bdc38c8f7518d60f1c1a885dd187e1c2c1e04e7d879231720b0c1d70a2e32047bf81af00d6058405f80b518ba0b3c5db4e77987e3174738c26d1ce5395e64082ff17df1a9c635470b86c639a41b08bef18290586026868d1d5e0ae461f81f905e205822eec04d04e239321cbc353187d075e56e81d718fa14641cb806b009a320c06084750e160b7c17d8305060e0c046318c4518e2315413681ed035a028c37186e50ec21d743918719055a39342ee8f388e17075c64180590d1a12243858c551ce206b472b4e718c2a16940eb8c7d08ea0304035804d1eee311464582e903da1cbe13a823c8e17184402c868f0d221a3415a80b1065218ca0a3c04d0d1a3abc15c8c4503f20bbc0a38c308a2b02fc05a8bb283af1c2c1838fad0e160c1417d82df0a2a145c0d7839700d6075c56e872e986b028c370875f0e7a1242397c04d18f2317461f80c108ee07b413680a3047a1b8c37287610eba1c8c38c82ad048615f479c470b80b21a4c34786910912184438584510e5e1152385c70b186939b67348c5c8e5f0f7439780b09ca30f3460a470b80b21a4c347869103ae0bac385848508a21154058861107ba1cbe39784708e17145c0d7806b009a31e4060847701461b943ae8719091218542d28f77187e31fc13a8eb083af145c0d7806b03ae1c2c77941d798f211dc0eb439782be0e5c73683071ca231c2736c0590d1a394472bc3c318e130d628b80590d1a0f0c6354397872e30d41838fac986b1a4472b848508a21a4c22a83dd186a11c272bc3970a2e01643468f1d18d53946035868d072a315475783010e160ae46228c7d03ce07e41778c3104ce320c02680c108ea08f471ec5a50912185261ac0590d1e1844058872f819a18ca388c1ed04e2394405143978a2e057c035868d072a3eac75783010572079c0fc83970e171a3418082b9003e17fe2428454872f013463c8c3f18561224060847705de099c30a85a50479075e026868d189e31e4757830101820ae461f81f905de058661581478146099c0148f7080b3051c02c80c11802075c05680ab0d1a05840dd81bd15ba0e5c7bb85ff0e1631c463e8c8d072a3c3a385c5ff072e2b740b081bb0d1a1c2c54a87110d4e3ea2388c0ab015a075c02c80c11eee321a385c1610376016406085ff072a31b22ffc0ab015a075c7bb8161037a06ec7578c34872f02b456e8161037a06ec0eb80ab1f5a3ddc1ad893302c206f405580ad03ae3ddc1ad8eaf1f5606ec7d681b90c8e176c73e4247990e1a9c64141f5926632020b0cf9d00b3075c05680ab00b22b747bb8f8c80b3051c0eb8eaf1d1a068405680ab009a058402c81b9037606f414f8f9701461b8c3b087010e461cdc7bb8add186a07d472280dd02d60e541cb8c7118d63c2c7c141f597e231d406e839502d501660b0814703ae3abc74681a1015a02ac026868d03ea07240e3829f1f5e016456e82470bfe1c043b086e301461c447918395152a1c2c3008c1e8bff05940b380dd072a2f92123c0ab015a075c0e4829f028e3abc74681a1009a1cbc12380a280b33ebc0fa81c7039205840a381d71d5e3a340d0804d0d1a17fc02c8add0e223c8c06e8395152a05ac3008703183e1d7409d86f71f023d3a02cc5ff1f5e02ac05681d703ea072414f81c702c2051c7578e8d0342029402680a30dc21b8c3af87610d961c0439187371c7a2b7472280dd02d60e546098c6b027601647c14e4597ca2f9c0088f828bff3ebc05580ad03ae07d40e4829f038e3abc3978e5683eb05840a381d71d5e3a340d080ad015601343468faf0bfe0a7c0e2809b05da303c5f08ea5027607d40b287030eba1bdc73841f583ae3abc2ff8faf015602b414f809b05da303c0e28be1027607d40d0804d0d1a05f40c08bb11d9a308c014827d00ae1b2c3af86f31ce117fe7d781d71f2e05840a38eaf1d1a068402680a30dc61d8438087371c8a071404d85ff02ca003c06e8be115ba3e0c5f345ff95ba07d4736814703ae3abc74681a1009a028c37187610e6e1b843af86cb02c217fc5ed8c15028239dc7c145ff95ba05f40a381d71d5e3a340d0804d01461b8c3b087370dc21d7c365816103ea06042ff813b1cee3e0c5db8ecd1ef230aa73bc04d00b3001c02c4e6d82fa051c0eb8eaf1d1a06846078be103022ec47668f791845391637187610e6e1c8c3808e8d034239140b38165001e30d41ca8c7515ba3e0c6354e45834202940be8c351c7a39146098add02fe06046358bcf176a176c01f844708ae) (ReplayFast.packedGroup 6 0x1b8c3b087230e0206b40358e370dba004463b4f7b988a1a9c624414795ba1b8c3b087371d3231dc35381ad08e602bc012806b028d31de37187610e6e1c040d68473015200940358e370dba110c1ca845708b2116c0b38c77177e05f4760c0430111051e0a38c7d1f06315274cc6e10ebe1b2c02680071ce709c402d4e6d986e075c5d748e58d1e1a4c2b880250d1a323460f86dd0ab23a620f7cbb503ae31320afc64706da04ba012c1ef1cda016434680251cba2392012c15f004a14c47bd8f931d8201ac02c8c4118be3ccc1368add035631e423e8e731de23142760cf93004a01647608f969f273dec2fa81ef1f3a2b747914f7b83de1c2c7c088e49eb33e0438548e583de31b40afcec103de057c471870b08f223941e08c5b05ce3e4a472cec1004a01642a8854d02be1a4c34782f711ca39a4269857491cb07bc760815f11c61c2c23c829f1f25057e01280591d8215342a98551099207bc34786910d1a3dec38584791f3a3e5c3178f4f0d7e1ccc7d0861d1eb206ac0af8bdf04da23927acc61d08f201ac0268f589f4301ac0ac8c391d162f8c06e83571dc93e7671c8f929f2f15342a886930c8e1a3c34682f91cd20f1c2ba84d506e13e4e01280591d82154426481ef00d60134637c73309a62f9463780dd0356050c7c6c0a31d36046a7bdcec1004a1a3c3488f791ef60b7c77c4f7b804a07bc7608f791f023dec56e847518d53e0602c868d1e393dee01280591d8215440f7806b009a30ec62d826d0e66134c5f28c6f0356050c3874f7980b210e2747c68f0d223a3a76fc1590d1a068c76f8c1306c60f1a7bac5050ae92aa630b85fb15513b06243802495531a347608aa89e9f0b9c1788c3895031a4c348807108b611b43468a810bfa29fa0f7c02500b207bc05980bf016a030462f8eff072a121c79c8add1e9d3dc61ae85db14453d3e1d485310c8e1a3463c8edb1e6631041b9835d0a82288c2ed8c869e730bdc0584eff9772075c6284eb598b2075c5df41f38e4607ca0f7cadd03dd3216347869108f23a3c71b4c7b88aa0f74228869105ee02c406681e483df07bc1ca81ad004a01ac02c804d190a11cc2a884c91d6a1ccc2698be718f603740a1811b0df21d5c3938eff11c6320423c8c789dff2f9c1758059187e07b41ae82ad0ed618041368c810a82317275ac025190a11cc23e8475087e3ad44718c869d6b0ea402c86471d6932160f782eb035a00940358059009a028c37186e50ec21d7439186f7190a07cc399848717ce154406e84c909a6046c0a18c7a990b07bc175806b035a013405186e50eba1bdc0128059090e15442648c891dfe07c464281610e662f9a77fc3051e723c5a644c059090e1544264804d1dfe134c06e811b0286322279cc2f71eed32160128059090e15342a98551099207bc175806b035a013405186e50eba1bdc37187610e461b843af873d072a14c40f881ed055a10f40b08eff190a3cbc305861709263cce76d8be89e5f01342d2823d04da3c2e13a8c64990b0bec6424eff8e662fc20b0c1ad00d60582642c05906b11cbe02686150b4a1cbc64241f3872a0bac03581f29d2301040474e8f860a3be2621c26d1e5d1c462a984948db7122c64341ef95ba07ba28cc6db00f507be38881ef08f211f463c41ef8e220bcc0d6802500d6016402680a30dca1d7437b81ef1d5e1ccc2438be10aa2037426484d30236050c62941ef8e220bcc03581ad009a028c372875d0dee009402c8eb31dfe07c40f78733090e3a445f341ef804a06b4179806b009a028c372875d0dee07c428c81ee83e301640268733090e2f7c2a880dd0992134c08d8143188507be179804d01461b943ae86f70dc21d7c39683a900b2191c3468f0b015e1544264873309a60dcc630826d1d1e0adc15d831d154e17dc11e81ef03e13a3e372875d0e321b843af86cb009a079c0fc824306ba3a3c5ee4c61809a3da46308be30286047a785c0590d261a3c348868d056a0ae40fc82dd090e15442a680b109a6032c2ba4eff804a016417a83598d261a3c243855106b21532759c2f300d606b402c8c370e66121c7488be08e23009438883a900b2191c62c8c811d5e3acc21f8eb58e660dcc5534eb398b23abc62483a91c7206b403580590e66121c5f88e918aa203741ae84c91dc91b76372875d0e3231647578c49075238e402c804d0d1a1b7417a826703d20ae4121801b06a20d740948bf08e23122c38888e3860a3dda388c059091615440d685410bba1ccc26985a9186e314c6258be1028609b4367c35d0ed5177617282ef187116ae2458551099206b403587330b5230dc0b08be08b531a3c34883011df1150624584398aa21534349868f05f60d662698575059f034c058416181ba0d74772402595ba058401280c11905075e17a82ce804b075c0b08c8d18fa11f4035815900b20134346802518e2056c62a82ed0bb60d64622830307820f1c734835106c6306c0a88e911d660d821acc1d702c232340ad8c5505da01ac0ac868d06b2318c35f826d1ce61504471435980d60164026868d05f239a41e38c1b06a2068c388415b80b21a3473a402583ae0584646847d00d601340d682f301461b8c3b08723004a3abc3678c54804b075c0b08c8d08fa01ac0d6804d05e6028c37187610e4631140128c550bb60e540f682ac804b058462281d7191a))))) (q (q (q (ReplayFast.packedGroup 6 0x1640268c3902d2028c0d78e8b0e66318a0b4c059009a1a34372875d0e32111c62582ff05720f1c0b481e706a2099c121444795ba317401285db1e16244219ec0070d1e1a4435d862f004a01ac02c804d0d1a1cdc546833d1d5e176461981ad01461b943ae86f7088e18743538a97053e0e544728550888f1aec19e8eaf0bb201ac0268025000e1a3c348862f0e6e30cc0d680a30dc61d8439187010dc21d7c365815918410cf65468059088e1aec71c8737000e1a3c348862f004a01ac026868d18a61c2c61d8c330c3a31ec13685a50d8208f415d833c98a71aec39b80070d1e1a4431780250d1a314c30e83af152d314e35d8e3900d6013405186e10ebe1b2c39b8c4904da016c0028c52951b1cdc003868f0d221aec3178025151a3abc2ec8c33035a3182619c70b189a187456e8c3298c301ac02680a30dc61d8439187010dc21d7c3658eaf000e1a3c34886bb0c5e00940ac8487053e1a9c610cc591ebe3082546c487076e009435d80070d1e1a44317873715ba38e4057806b009a1a34546870b187631ac30e826d16ae1b042ed82bb056a3132546c6bb090e02bc3468a8d0572079c7bd8c5380d6013405186e50eba1c64012826d04860d441864a8d80d6013405186e30ec21c8c38086e10ebe1b2c35d802502b20a7c3538c591ebe31ba39bc0070d1e1a4435d862f004a01ac0268c5b18ce2a340d682f31d5e028c61c86e50eba1bdc39b8c7700b2154427184c909a6318239bc007090e31da35dcf8102cf001c0b384891d1d059e02c848902ce111e0d681ab076e1aec5f241679c8a1224003802500d601346298c3b15ba16a413682e318d6313405181ed0dc63cbc3b086150c161c0439b80a70c2e1b0415d82bf057a2ed461380410116021c22b817d088e0a840b34c539c8a01ac02682e501461b84371875f0ec21b2c380872318a60e546374c53800e391417284890b52314a722c00700d61a3c3488c5b035a12242d488e3189630e42ee81ed1e5e3226319860a98f718741674c778d4e318a637c0070d1e1a443198c2098a701ac02680a30dca1d7438c86e30ec21c04370875f0d96009461b8c4d04da016c001800502d60eac1214c3398d6176c5ab4c21804a01ac026868d02d62a5c001800d00b60c4c1534a8d8d1a3d5c6338a950f1317e454b42cf96ae17f45a942418c3a0a0c48940119c723d3c729400780b2001c75782f7002211cc1208f771efe1e24385847d059d1e267bf8a8c859f320c63c8c7b0a990906239847908ea238c71b4011800e0bdc02c868d0786004400382f71d5e00941208f7718da39dc6104241890e12241208c6d0d4e0a7a120c489190d004600382f700b2004412081ad059e3b7a120c7890022001c17b80590482238c610835918e1308617b8eaf151b009402c8359053d2396264804d09c6134c5f08c5301ba050c08d429f8d1a31546468add072a3c3c63e424180d60134008800705ee0a7c05186e30ec21cdc75780250d1a2a344728c4d0e162b741208c6a951b0044471800691cb004400382f700b20b3c29886a711c90a8e29882a30d49004600382f700b21a341e180108f13001c02c82f71cbd110e3468a930a6e2a32008c011090e0eda008c0071d5e12242ec802500d6013434680a30dc61d8439b8011189a1c2c56e848718d631c4120c5db0482110a008c0071d5e12242ec806b009a028c012868f0d221a3400886a70f120e5454a85f90c522a5a3c4c48718a90ede0d681af18e10a8e349868f039a15642b8868d15262d1415183b718991cbe34682f900b20f0a003c0591cce001a21cc789014507c61748e4c800f001c0f88c6c84833cec54a41f1800e009402c864703e21cbc56e8c33190507c60d6806b00b201341208487087238e405186e50eba1bdc0f88241000e121c02c84391c721544264853102c23cca397c73306e60c32120c1ad00d6001c120824700b20bec30881471882314417781ed0e5d09060038489048d001e003824108e611e423a8f791c6d0906120800700d6016402684870aa23de42648e3918dd30763b087368483001c02c824108e611e423a84391c6d09060d68007004a01ac02c804d0d261a3c12085510a9a132421c8e3901461b8c37287610eba1c0439187370dee32240f88add0e66134c0b08e450aea308475943d985ea02c2120c487000f0094035804d000e1b741ec8c71187606bc56e8c6b183a38e438580a30dc21b8c3af87610d961cdc1208442983b016417d86110c2a051c2d28c4d05d20f5a36ec47718390f6600383d91c721b747bd4c2185ea0b3a36ec06b035a013405186e30ec21c04370875f0d9606b4012806b009a3a6436e839502d6000c73946dd95ba1b8c3b08737004a01ac36e86a718ed0f660d6802500d60164026868d05f6184430a86170b4a051c1ec8c45186e0bac1ca80a30dc210943af8a8d0e7a14dc24a43d9835a01ac17783d784e20ca602680a30dc21d7c365805b000a08f20a3c68d056a003e19480b0800f0094035804d015e11cc0a38c71035e2b742448c6b1c721c2c05186e10dc61d7c3b086d70e021cdc2218007001e0f5c1ec816b1f0630846264f838d1a075c15a8bb50576116c03d44439f06110c626845b03ae2ed2120c04d000e090402d414788e601ac02681ad091238e405181471ef531de63e8c550886075c22d8bba8023) (ReplayFast.packedGroup 6 0xaec18e861d180116a602c804d02520d4478682428a8324445f8444798ba312c2ed8c6682cf01542448e8f0912015400380590d1a111c09c8e5b02f605f40708f870602059c04b81b1034e056c5f18bc117c22f6c2a884d3004e398c5f58ba7029a0afc7a8416780aa1224223813900b21454346817b01c23e1c18080d70bba01340b385510992150461b8bdf179230fc036813502361be43ab86e70b52028a2a0c48900aa1a3c3488c89091201640b385510992015422381390a2a1a340bd80e11f0e0c0406b85dd009a16942a0826d0db63ac403681ed0e3a3cbc3a486fb0b522f9c1ae81208b53191c1b98007026610fc186454180aa3da45f18bcd18ca04d413a876a82cf015424484470272016428a868d02f603847c383010bba01340b38c39186e3e445ef8bc9188a01b409a8f070146311c37082871cb1059e02a8489088e04e402c85150d1a05ec0708f870602035c00e85dd02ce09b436d87890b522f9c2a08bd08f133e1430545a983da01b402685a51e5e3ac423d871d17da2f543a4835d026a3aaa0b3c05518ba3da45f1816700de3b942d484c908551b6e5e5854117c116a6625816703da3cba223c5dd000e01645fd8bff17ee02fc13684470aa2138c2698bd9180606c41ae81430ed5111e00385a917f201bc5fd80bf02b6301479084468d7730fc5f38bd104da15061ae81350ed5145602c80bd017e3a7c28a42478d1a01640bd80e10272312c5e58be1048e30da1d8c26306a2096a1afcfa70762312a133c0271f31091e09a8ed680ab001c0998059009a1a3402a824717fa3904385817b1e4e00740708bcf026a099c03682ed0bb631ac22a847309061e2463881b31e59099e123826705ea3132123c05500b21a4c348824706be3abc17b8541067a114422a8bef1e710d7e56e80551c72091c003813300b2013434686db027205ec2a080d701c20bd435d855109922a5c61085db187e2f9c5e881ed06ba04d408e86f90eae1c6c1af824a984304e46278be1036202d254bc04d17e2316462481b106ba2a6437c87570e36393413a8c8e8d770bd4003815b0d7602d446ec6a71ecd02d6346805902f6038406b8139000e04cc026806f08fa176c61b8bcb17c204d41ae81190df21d5c37380a3017a02d46078e6317611aee003815b0d1a01640bd80e101ae04e40268c59191a2a640368f7f0df21d5c37386bb01451b6e003805918120cf417a83d786b20f5a35dc0bd016a1aea2a0c6930d1a150219ec0071f11091e19e8247015e001c09980590d1a1b6c2418c0118f205ec2ed801b05723142123c055048e0cf60578055000e0164346848702b60cf47578e97152e04e40bd801b0846237219ec007090e056c02a8e39018202bc02c868d152e04e40bd801b01ae038415c8add08e6001c099804d067a01b405186e50eba1bdc54c85db187e2f9c4728bd0953301345f88bd711ca312219ec473015e0134029833d186e2f84037835d01463a6c7764a97818211cc0578007026601343468c0915ba3c6c5ff8c1903ae0ad40378bf517520aec051802908b63b1403d4a8d86de3cc24dec1b117e22f9c488c5db17c123961ae8eea8d77307c7318bbe87af1a9c6024055800e0164349868d05f60f5c17d800700b21a4c34684890d76122417d805911c601541ac86dc80ab0bec24486110c2a169402a8789000e0164026864706b2051c0ad830d06e604e45fb8c0705de09d435c48dd8c8e0dbc130480985de30da02ac2fb000e0164349868d00aa0f5e5fe8e5b02f6038424483d680ab0bec00380590d261a3424480550d7730042a0ce5b02f603841ebc6bb0161015624488e30f12122456e82fb0c2218542d2805505d601b40038059009a15040ad86dd01461b843af873d10120f5c61f48098c2e1e240038133087a12423c4c00700b202f405a80c1182e2ee47318c0080ab001c02c86930d1a01547578bf91cb605ec07084891e721aee06680d3033d099e00380590d1a2ff41338c4c80ab015417d800700b2122430a86110b4a051c7798c51186e01bc23a82ef06b2056c1eb433d800e01643468bff189e099e751817a82b706c40da8bed02723012012cc4f183230aa003c007017e030462f8025000e030405e8e5680ab02d40608efe804b001c06080b5017e009432186470d1e1a3462f8c6d1dfe0e540ad805511ba0a2c1a4868502d326f454c83871011015600380250d1a0154404415b98da191c3468c4106da0d4c50d400782b63e04003416798ba11ec6314007800e056a008cf3d0619001e19e801108e605a4003802500b2191c3468c6d1d1e0e546208add18f211ec7998edb06ba0dcc50d415b802205a4643847d15ba31e2008c007004a099c0b386bb01360f0435f801102b60a0c02680530d1a237448885fd0542176c2fc8add1d95056e0b3816902b631420b3c16918da0cf40b38169000e00941ca868d152a1a3c348862f0f12321a19ec267067a3abc1e48c4c8e6f0adc15d86c0888f013405186e50eba1c64621433d82d200943238c6d06da0c32133c169000e317a0b4c0070d1e1a440b4847308f211d471b8c851f0218cc23c84751c6e1b74239802500b2191c346861106023bcc56e873318d630fc1b98be704830e541ae8a1a82d3001c012868f0d221aec317833d0782394c35f8241000e1aec19e83c11ca61afc008806b02b2)) (q (ReplayFast.packedGroup 6 0x6b40d583b702bf1ccc5f2407381363a34323815f06e6059c7c4824100e631ac61d870b17ca176c1ab86f88e373eb43aa46f981ba07b40288a5b1f5a121c2a884c902421be43ab871b0496169c63940738c8e0dcc04d868d072a01cc61f8be7190201440f680dd06ba288c35385fd18fa092c24385510e3a132437bc7490df60482039c64706e6026c1ca844301a201cc379c3530a291b0e35d829f0d4e1bca35dc51706c20d746224073872a1a343b68a1b144610fc28b85410bb6110406e8c49191a121c0f685510992058409086f90dee1d5c3ae86c30e4e1c0c00982a702c6008c03982bb02fa021c5df4519876621fa28ac35517bd110e003868d171e2e1c7b88ba08483059c7c4815f013631346278c3717c2316423e8f6d090e15442648161090e1544269854d000e2e44349868f0d2231442ba80bb17620d64120833d885e119a120c03701a2022c044831f032a224a0b3c00705f6145417d815f02ce122430a8241084a1542120c2fb072e191c1b980070d1a2e3c5c38b951b7609020b3c2fb000e110c5c8415f8d261a3c0b3833d1f121aec06887330e6e057c26c85188e6f059c19e8f890e66026c39b8c6b1f5a1c2c2ed875598e2304c349868f0ae231b42ac8b448e6f1ccc7c48e8d0e6e23741ca8733022a1a3423e85db0eea2a5428b81f318361d8437180a3018a3cca39bc73306b61b3664686930d1e15c43668c868e5f176c5548aac8de70d4c62446d986da04a2366c68d072a1a9c5498559183d1aee003868d172a2e5c5d083950bb62a543998dba867b0bec19e80d3016916a628281e28a3315b40f1433d85f6001c19e85159712110e06880b4867b0bec0b3809b1d1a122430a87330b4a0cf46228c7d1836320c645805103da11d41d8c273018a08f219ec73305f6001c19e83971b750cf634786930e6615c417d8007067a0e545ca839781a202c219ec2fb000e1a345498443016213640688b9b0aaa2e62168cc79018a305214ecc6d018a304a123c007171603145cc41678e662fe46278c4d029b3154099c517002103e630c8a70816b1224058409b81360bac1748c3a81372024626405986a20c341cb851706a6311202acaa10c19001e346805900aa397456e805500b21a3414e817b00363a84346829d00b205ec00a801b0272059c02a80070266053404d86bf088e0b447318e61116a0b0c119833f016a176c15f8bb6816b1a3402c817b01ae396c0be80551e0204e40b380b501222f2c1238be1004e04d407c42d1816a001c0998edd0bb63bda14ec05500b21a3473a805500b21a3478e833c82cf02d402a800700b2191c34682f91cd20f1c1b8813917e606a43998c04816b2b7402a80590d1a397402a8647016a059c09c851506e23d920b3c0bf017a01540038f3517e502d602a80590c8e1a3405a82df078e059c09c837082cf015404c800717fe2fdc17182e917f62fe47348c1903ae03ec5f98bf517520aec600815100520a7422d8518816b02d402a800702660534300809a829b1a3402c8f1d00a902d602a816705fe02d4036806f189d02d60038133016a01540a6816705fe0c1c223809b009a028c370875f0d96091c2ed8e71187d059e3468059078601520a6c0b500aa0ea40038bfb17fe2fdc0a6847d1eb10536136800717fe01bc02a8059009a1a340518ef10dca0cf45fc875d060e1c643aa83c6816b1cbc02ac0b51ed6001c05a8e4117fa1a3402c817b01c22f3c09a80d70036015428a8f27026601bc0a68c3b1d5e31341af85db0e160c140b3815b036631c4133c48b1d1d056e026815b0145059e23988e282b7013437086e50ebe1d7436586f700ae0ec408c414d80de001c05a8e4117fa1a3402c817b01c22f3c09a8e5b02fa015428a8f2718b63b5c36687610db205340d28c1318da398c5da845b00f1053602a80b518b6001c7208bfd0d1a01640bd80e1179e04d428a8ed70d961d7c37986e105c601bc06b804d0146046c239847b0992154463840b595ba001c0998167016a3abc19e8139137a059c05a8eaf067a1a3402c817b01c2015428a81391d2e01340a68be717a2313c013813500da056c0518473190a31e20adc04d1c8505360b380b51d5e0cf4346805902f6038402a851502723a5c026806f029a1cb4051414d800e04cc7578541009a1b843af86cb029a176c1338bca829b1b843af86cb009a099c5eb40b582ce015400380590d261a3c348868d1c7216a409c817b01c202d40d881a702b62f8c5f88be717b6121c2a88e6309a618bc5f4846d174e2fac30e845b029a207205ac05502ce38e42d4868d00b205ec0708515027202d435d8e48816b059c71c80550b5204e43238373016a0b44396c47d1cd50b4637682bb00de1a3402c817b01c2035c72d817d0a2a04e402680a30dc21b943af875d0dae1b2c37b8a990e6e1cb47c88bdf179201dc09a8baf00ae0b44782472d80de013405186e50eba1c64370875f0e5a1b5c15d8007026609b418e85f7061a08f4124843d000a07a41ae807b17ba0b445d34737809a2f8c5e688e5187102d6346805902f6038406b8139016a2a5a2d4c00700b2302419e8bfb17fe2fdc037847d0b521b6e0d8815b0e662f622d4c26d017e001c099804d0d1a028c37086e50ebe1d74365872d0e3216a45ec835d0872090c2fb81e70e6d16a613680bf000e1a342d4801b056e) (q (ReplayFast.packedGroup 6 0x28c06380c51821059e01b8147819203e63498691067a022a03dc68f004a1a4c323869108da066c03d848b0a9a15442ba84d506e6110a03dc69105b21a4c347868d0ae201cc1ca87370a2e221c53d8a9312ae01d40e98baa80e73df462540418bba06b40358007171e2e645c88b9300a2031c23a839503da028c37187610e021c8c15382bb057e0af45c18b8d008201cc74380cb170a021c06d817d02c501ce0038059879a2e2a012c68d00e602ac0d0802517fa2ffc5fb806f00a20bbc02c8f89181230640eb82b508fa2fd45d482bb005e03e403d80b70d4e286207cc45b180101665fb82ef00a22ffc03781a1015a02ac3468615180e30042d2847500b230640eb82b917ea2ea40f38269028d01665ff8c0108ea02ac05686150b4a301c5fb800717120684326864f00b202ec0628ba917e600dc0b381b903e90166177805104e61ae2012c073034201ac0128c3b00a21c3402c8e390e163c8c07c8c4d03de30646138c730b4e09a46368147817608f207cc02500b21c2c0398c3b18d6193432385db01f20dcc5f285b918e6169c77040f98372071c38d4059804a30ec6358007172a01cc05680ab0d26190c32686910d1a18446368c7300b20a6c60c81d7056a07bc613859d08da0c9c22d826911de10bc2c88c6880b300946358c6d08ea01cc05580ad0c2a16946398c3b0e1a014403581a1013601640de829d01f1016604d802500b201cc05580ad0c2a16946398c6d187631ac0038b950c9a193c0e58147176a00dc0b381f5832a3784075841f040600820b3c037014a1a4c3488892828f11d4386805100d6068405d80f984e608f202cc02518d631b423a8073015a02ac308861718e630ec03586930d221a3408a81b9038e2f0c609829d1f5a016414d8c1903ae0ad40f78c2708da066c193845b030209a44334059987601440d082a2804b01cc055864d0c8e051c02c8c3f1902059c1b98be706ba07d42dc8c7f0b4e009407c8c7883eb320432686470d1a0e5451185fd0b7228820b3c14700b23204167807280b31a3403980ab03ea0ad415d8693053e06f40eb819b18320a6c323805906e6051c03581a10c861934347869102ce11b431485b90b3a10c4341835b0e4e0ed443f835d18822a04736435b8d1e1a443148c87177e323c22d8ad883eb01cc14f864700b20dcc0a38e3903ea06f432686470d1e1a4434684430c5216e41ad83950e5e1a443498c4917e20d741d8435b98b230dc40485a718ad0a7e323805906e6051c14f829b03ae193432385b90ea90a7e7cf83950d861a345118a1b0bb60d6a02cc073038e06e40a38e3903421a4c3488f3d053e075c236819b00b21b6214fc06b0d1a1db41ca82d1191a0a7c60d8c8308fa176c0f980c50ec21b8c3ba80a285a3145c35386cc828f01ac03981a1015a02ac32386150c22169430b8147187e31fc02882ef05a20dcc5f380dd06ba00941ca81ed0a2a092c63e871d037a1d2460a86fb0e0e04640e78162804b1a346278025056a09a41938e7e8a2b0d7406e82ef00a21a341ca81ed1436092c29e86f70e390b4663c81a10372071c60a82d118fa1b74352414780e61a4c3238691028e0dcc3c48c1903ae11b418686bb037a066c36c851506ba0eac43f46d9861a0f5c0ae86f88d77145c05580ad0c2a169403581a118621b645dd86bb1ec631146418c8b04d2013c17780bb08711e26323814706e601cc05580ad0c2a169403581a1014a001c349869101361e240de844310120e544408bdf171e3104606804f01ba00dc23a80c501461b8c3b0870102c605f4449c33d011122060de835303da014405580ad0c2a16940d086930d221a341eb8a231436092c233843f0e3a1d2437480a3085e091a404c1bd00d606840528007172231446078c3717c200dc23a80c500a20d7421c826300cd110e34986910d1a11b40cd8809072a0f5c43f835d188230342218bae90ff1a345ed8be908862e9a404cc51181e30dc5d88be108b606041ae88808f13191c0a38373000e1a4c348830d1b763eac35d839507630cf41eb414780e602b40558611014a1a340dc81c7076230640eb82b505720c9c00b806700d6001c5c78b83173a2e645c58247171a0144177847b08b6051a1d8c073038e06e4035809b1e7a1db47c58c4503da01440e381b9015602b430a85a503423d8c60d8c830762322a3b6c68f0d2615c43468c51181e3eac62a855914aa0ed454947378d1a2eec60d8c830887060422d888487af1a345118a1b087a2852167c1c7126509061d78a2083eb001c5c883950885051e0178ec880e701cc17a814703ea2ff41eb8c0883eb051c03982f5000e1a3c34881f5172a1c2c06880b106b2108c7d68c6d0c5231cc30c82ce83eb01ac0a3868d00e60bd415a82bb03ae306414d8647035a0d6439b80d1048202c41b9842303ea1d5634786910c521a4c23686d90eaa1c9c35d835d059e310430c8c468e4f1c9c3abc5fd1d751d56624835d190e3ad41ad845b14591cde0038b9702cf001c5d0847d171e01440b34733893a36d2393ca5914de10f451946f98d1a0ebc43f42418d1a01cc17a824105711b6e3538b9c828f01cc24482f5028e184236cc6910d2611b4346836117d22e9c22d8a7b076a28b2120c01b0c8e1b620b3c007171e2e645c68b8305de00bc22d80bb00f73d7403d407380e6059c36d8bfc82cf) (ReplayFast.packedGroup 6 0xa7a017c011027201040ac8007005e39045ca8c6b1876304c0d2806f0066098c1488c2718e60d5c0f4812f05361bb417a81ef064e02dc02a8e390e163c8c2d3823c825f01bc61d809b189a393438e87490dd231b414e8eb68067001c0978b94805f004409c864706e600bc0eb86930d2211b4099814c805f004409c864706e600bc0b0829104c600ca0b0c0110272191c1b9802f025f3d0401c86930d1a3ca2051c541053e0d7461b85db189100ce00881390c8e0dcc04d814d0c9a080c1868139008205641a086930d2201bc21f8441025e22940d88355053e11b42338f25006e05840f68e4d0e3a1d2436380a307f2008406b8013027a2f140198c0a82c30f2c60640a38dd21bec051811901b22f140628bd28267229403bc355053d016601d8de08083013c0288bde805f05641a08139000e1a345c78b9717162e1c17781a706ba00bc5d085db17220bd415c801b1c3e070c36d402f80de0144003868d05f62e64123847501461b943ae8719005e092c0f381ed05722e42017c2fb1c79004601780111d5e00947c4402f80223abc00386430c8e1a3c348802f00822e546358c4d00b2316c099828d0d0a309c16b8349057a051c28b8c7104ce1c2c2ed8076828f24e41c0898c82670104008802f00b2316c7578c4d18d6001c5ca86470d2205a41b781330e16176c0a38c2705ae0af413b88b2828f001c06d8b948267001c5ca80cf060a096c03dc01700cd01660038b95019e3abc34881468083004475786430c8e1a3c348805902660e540208165051a1a1473e807b0c66099c1e4868d18ca111c6338c5f0c322ab203dc64306920e541e48c630a2e01ea020c133072a016401780111d5e191c0b2816906de058402041699ba63afc7124161860a191c1b7830d1e2e39f4346851702c2318c78a88ca82cb016400383c9172504ce0088eaf00b20f246254059805e0044757869101a601640998147851e051c0b28e8905b5059614780d31e7d04ce17b8007174204cc0de835882c30d541b0415f837202c20a3c28f01b700ec712407b8d1a05a203bc70b1d5e313462d8007172a1a3c348828d0c5631cc61382d70c360af44d2402f805e057c78f402f82be00bc0b0407383ee08da017c0590022057c03d8eaf0d2201cc1ca816500ee0a3416b872d028e0044757815f00e60e5434986910d1a11b401787730eea10f43b8402f80223abc0af868f00f601dc14686430c8e1a14131805900e60e540d6835f1d1a00bc12a804187920102017c64d0c861a442ce869308da0d6c554802e80ef00440af807b1d5e0164039839502ca01dc03386930d1e029405481ca80ef01cc16880db18c500be0178077182202e45d54077818602dc5d9402f81461b843af86d703e630446128bb3030200bc160807683e70b0c36041658d261a443468039006e3afc01e8efd08de221c444843d1109057e0af801100b2001c0b28b9482bf057c0038b97002201640b2415f80b200447578e8d02be059634786910c52034414782f70665057e0d68eaf0bb2001c3468ba1172211f42ed8395152a1dd40f987610dc6091c051414d87963052097c3cb181d016600880258912238a008c011004a0ce2008c025002231ac19e8c3b18b60b8c028806b025e06f402c81ab02bd01660de8c6d018e11d40038b9503ea1b843af873d05460162097cc5b1876191c638851706da09ac63883b7000e2e5406782e300a201ac636814d0dc61b943b0875d0e021c640978be501ba0d5c0b2824302fa1c340ee412f819e1a4c34781b9025e078c2d4856c867b00440128f1e859f19a431f42a786021852151c61f18e50166067871103c5004600880251d4a0f2434786910c5e191c3468c3906da0d4c55383af00b10a7e1d783d682cf1d5c5384133800e1b6a02cc5f9144901062238aa68023009402080111cf90106348802500820c04347805880231a44012804106021a3415a82b903f20b7400880cb0162122c1e48132802300940b0868f004a1a440208301002201660568ef880231a44180868d056a0ae40fc82dd000e004424580b1019201620b0ce5118b9010602080ad015618440128f84808300940208e7c829b031c23b80a281f31b9c0514011826603e400841338266318a07cc51701b70f3460d407b800e016602c8b928083009402083c918710106012804100f6036c245854d0aca05840a6816701f107d623a8ee281f300dc06780f882cf07b41ca80510bba01ac32186470d1e1a3415d82a70e4a0db4343875d06a61c64726838b144d05362ee8c4b18a2031c0a6416189161544264854d0aa614c42ee86930d221a3416c846d02ce0e540b08c5f17720afc4ad8957087a25520b0c47503ea2ecc06381611db22e9a0fac47500a206b403580bb08b636fa0b3c5dd18962ec462880b9029b11d42d540db80a217740d68167029a0e540f68133190611d4067806b18c6031c05186e30ec21c0439182a705763b0c743817d17aa036c0b141678d261a4434682d908da059c1ca829f03ea317c64182bf0a2e255a14fc133177507d6346845b12aa29ec15f851718c5059e323868d17623154628851708b629ec1da836d145901ee01280410bba1a4c347807b02ce122c0e5c54d1eea15420b3c051035a01ac039839503da072c37187610e460a9c15d81668397072c62f8c171906030c7b741cb88ea)))) (q (q (ReplayFast.packedGroup 6 0x9c46b4426b850a09ac1418cb693331074010495b8af6165a4abc45b08b233720a1cce3028633324aac0cb19c107ae2ed81ea926716d41304163835603740b14931818211d4477491185fe02c206cc0d901ba333a477c04f1f192396024802091c7161c46ec6770ca5233605480a70c2122ce17f83bc914b0e7c6f748938bc21e1e1d4829b048d0cd631a86a8865f0cd4053832e8f070a842fc8d728efb11642ae477b8af216523bcc49909d212ba3b3c3b31bfd1d962e586808e4f149435047198a4a0a8a38ac67302271ac413b410f8226005408741898bf21aaa034c7650f0e01a435988930f0501a6393876700d601a40c481cd0e2a224c3c187190ae91d8620282d08e4f224c3c185290e2a1df4035806f00d21be43bd87271c320a8c3b08778912701bc035851f0ef9222615187358ca20d0238ac77d0eca1e1c035806f0e6a1e0c2868714910f0bfc1e24881854621fe3258df690cf1ac435048098bce18ca3c4cdf70c920d223bac6711bed1dce3598df68ecb0e343b247718a6e3cac3b6c3cb0abd1d861f684628a4714f4291475f810a11c23aec22d05391d6e18286148eb319e41b7475788160b0e24f82c28eab102c168475381a615b40de8dd08ea31ad4350474f8d6a15d23a4c49f06891d1e28582a28e8b08b40fa45e38bf2178a1cec3af07391cee1d483a28e6f102c6f4473580d601bc28fc5350a3d1c9e035806f092e1c9a397c105053d1cb62c285830041003e190800e8e4f14843be472383b60764058471d844e07d238dc50b0ad91c66035806f0a4a1df438ac6f90ef51c362878e0c8e0307e415946ff8af6179237cc49b0a411bbe17f839f0ddd1bde037847d08851bce00a82328ddb114422a83dd03c9152624381b709ba36ac0ed85488dd300ac05f828700b51b9e01b808882e706fc07281728ae70d5408c456f8ae61a642b746e58ca63764010858304751b8e0d8835d023116ae33f85d283d70af40f585aa8dc3132c09046df8b5e16cc32943e587ce0f9432942a5854a091236ec27103e11b6e014805c8db31bc415646d7838a02c2366c1c702511b1e17d832c8d73072435c46c383ea044a35ec501093e38621b3c3670ca51aee17185a70c36181235cc3071b9d1a961ab83608d17376411b468785c6169c30d8ddd04891a1607e821500411a0e1ed842a8c8713242d2842a8bbb376411d45d9880e0d022d5c2e11d520aa22d4c01b1c1e08ea2d1c8df06c1168602b834d06c1167e3588dc08b3b04ec1b0459b825619e41b645419dd2016a051c1b5014508f6028823c8873014421c453f834a3a0a28ac06d1e9910ee23b843a89ab19546ea44c78d1a379a262c1a51f29130e0d28c3c89830ba476a44bf8caa370a02dc04d00b5015e026805680bb013402e416380d6058a121c05104850aa603682a882d701ac0b5444580de1112125c051049509160288244849301441244121809e048208dc04f02350476027811c823f013c08f4119809e046203cc06900f10ab603682ac889301bc22442ab80da0aaa05ac6550169111e3ae874e88871d7c5bd44418e6a1d6a1ebc7350ea50ede39a874687631cd43a243a58e921d621d0c7490ea1004e3b086bd002507c602881f086c30374027899886bf0324744435b8cde38521acc52d1bf90d3e32a868a869719546e343498cae16721a2c65909810d0632b859a867b195c2d143398cae167a186c6570b410b4632c84c68587196426142a38cb212fa14fc65909890a7632d834e84ef195434242678d1a0e92123c68d074100ce21b8032800f001c77342358cde38320fac65b069107ce0038b9c83df001c5cd41d7800e2e5a0e5c007172505a60038b9082cf001c5c54165800e2e1a0b0c007170505360038b948273001c5cf413383723872097c6b70d4102de0dc8128816b14243388682814714f429f8ee4813706f42a8407786ae1daa019c0110d1a00cc1df40418a6e25da019c01105f23c4a017c7350e7500b63af86fe802300bc0088e7d18d5004600881590c8e04e41b78341006600b47578c4d0bb60094385402d802201040db8e6300662ed472d818d179e00b40ac8e41009e00bc62d868d02f6006c0be806f0c8e04e41b7864d0d1e1a4461d835704d601dc62682b906021c2c31585b918e6186c0b3407785c602e472682bf0dbd00ce0088139005e01040db8e630c8e0dbc04d803300ed026e1e48be2808300bc78f802f07923ae2019c6930d2211b2017c01102b200bc0208263046a0a3c0194041805e004409c86470d1a01040db817b00362a32020c02f1d5e004409c81590c8e1a441b78f450682231479882db0066005c77a4033805e3abc0038b97172200942ed8ba0805f004409c8159000e190c323868d06e600bc0db8e631cb605ec0c6801b016a026c01980411c822e5461d8bb5179e313414887150696309c79b8357016d010634681b702f6006c05a80d71cb606340698e6302b20d0409c80550de61a4c348846d0082028c5f3813717a102de1a28930816b1a3477d4033802200bc0db8e6302b204e432383730d261a440198e4118d630ec5da835718da11b422d8c7304e62332019c68d036e05ec00a80d31cc604e4033803280830104349869108da028c6278c8117ce31e45db806d0362046423c80bb1d4d015617d80b48067001c3498691171e2e5c5c3835d08da) (ReplayFast.packedGroup 6 0x149c2b64e8f8bea0c5a746c5370d513a2e2238ebc9c5338a43194e899ec218ca741c1d50ac539fe33b83709cfb38f45254e0d8ce2383273bc0ab03b939d65018f2b13dd39ce19583169a0701f46814e718bfa2832736c32b064602c2735cbfd06d9399e0e981cf0fc5398e2888e0c859f0cdc16743eb87e61bfc23182c1152d0fa61f483ea9cbf19cc13b4e5d89d613d45934e5b8afa17f42ef4e598d6218a272bc6b11bf5394e5c586289ca301d41644ded9bda278a726c32704460b5a724ce4b1c8b17d43144e438b7a2ea2622c381188939061ba8a369c7b12642574e3989d237f271bc4991c3f0fcc2564e1d8d1a238a70ac1d31bfb14dc2af4def890a18526f6c375148d37a61ba8a5e9bcf05d41d34de1866e127431f4ddd87022d226eac24703820e9a6e9c65f0cca2dca6e7c5350d5918be183862e9b8f1a343504dc383a6073c4254dbf81fe00826ddc577068136ae29e851a9ae7199c29e86ac9ad302a405681dc9a930dfc42c4d3f890a0c5a69dc38d108934be2fc853d17ad341600e84548e5f14dc58e44138a56104c3974b4b8bfa2d2a681c111033933f61d486ac99e30dfc4314cef894a0082675ca13190e280a662c66907661aaa65dc37b136132de203875e99430e343f24c9f871a1fa264ec67706d92efe2e08bbe99370ea43554c97880e2e82646c1bf01ca05d24dcc37b1371322e299855e991313e44274c6198c22d62643cbaf13f132162608454990718ec2f24c8182b20e8a63fc5790b76164a63ec223067931ee33285fb0d5131e658a85fb161d31de177807698e717e42fe8b6498e317e42fe8b1095d714d429b8aea98df17e42fe8a0a98db37343294c6b87663caa634c02118cf129c3294c638d6a18a2630c49b173d2ca629e8b2898bf037c1b84c5d86ea290a62dc1d30abd30d60638c3490cf19544334c598d6a15c2550c49b15412a3e1d78a8e98af0ebc7954c558a2215b2629c5c7175131461ba8a76989f17ec50c4c4d882a11c2625c38116d531262738e0a988f07543c74c4586f626da621c4ef104131063f6837b0fad30fe27a84e913dd1a1611286848b53037c2d4407784e201da343c26f0d0d2ebe2fc8bae8c6306bc31848c9871a23225ddc65917751b860d986e0942b0be450a4573836215ca291c49d0a4530f635a8632987717a4319451585d6145221dc0c508751d1e29287468ebf14bc3af4c39837204aa499c5bb0ef512fe182893282f31acc25f41778d1a05e400e8177015a11540e080108a0f1acc2834c378d3e1a5c38d4c3385660bfc1d14c31841e0b22613c0f516f5309633386a89843140415148818a1e220260fc2f704bd306e1a683ac918b0a2c462426583d20994121431b83da0c6a60cc38d07021f6254bc3f312b505fe0bf8a971a75305e5e58ca5026e327a60ac5250689304e0a78c9a9823034c2b74c0f8ef616542bd8ae0981b14f43994c0b96260fcc5724c0989ba25ea603c1e905de090a373c0c90dcd301632983e1180716240104c0189ea1a025ffc7230a8604aa5fec1fd1bd92fee177835308710cce06981dd03c60cb41998be78a521ad45f3460d83ee0982305c60b015e18325fccc9f028234125fbc4ed09e213cc5844bf3866e18fa377c49b095906161a886ee82ff06140bf8cf097e30b8c07c4bef8682194414f44c386ba130a5f6c5fb076628625f5c1ed04792fa61748ed097cf17ac35041d78066075a5f2ccc508ba325a5f1c58106912f8632d8db697bf15e42c94bdd85de1b3a5edc52b0e912f6646f811897af197c354475f8be21d7a5eac3af1c21288e0d58a2297a7179c1a04bd1828a32825e7c13d19352f36650813719392f2e0a8814b0282340a5e4c24b127a048203bc14100ed2f161d182b8978707a417882448a8315043a047778f3e0e043c7472b8152029c30a444d87ba1132318c51702d518b60d580dd0241130625283eb87d6194a18dc2e904950c5e31686970c6104c607384df02610c460d88120855301bc2ed81ed055208f412284c10e3e0c5c220860485530c44154872b1d9e11047ad831b0c090c4618983110eee1812464c38906fe23224edc38d1001223e3918bb290ef21dc4ed879701ea223a4edc0f101ee209a43bc7e510ee03cc4ed4bc18ffa16f43fd4bbf8cc21a025ddc49f177319e43294bb78a1e38625dac57b0b252ece2948570976306ec4884baf973e18ec2ef4ba98cbe1a02255c63b0956165a5d3c69f0336066401f808a974316041a04b9f8a6a146a5cec5f70afa177a5cdc3fd081e0082021c043011d0a96152805a973303cc5bd466b8cd615f431f4b9786760ed41cc4b958af218fa5c9cb9319de11646754b9388b6117469747758a2237da283c5070ee92e461da8782971f03b42584b8d8a5e11b25c5c5f50d552e26076819c970f149427f87488eef0e943bb4b858af616525c1c4f715312dee24c84ed095d2b662bd82a1087a1792556c5310a392aa615085e0954f126c29a8db4954314d428e4a99893612ba54bc18319e52a5617e81fd04b92a4e1a68118951b0bdc0fb828b04b92a062fe8a1887330a841cc4a7b8402194a538c65304020e9a512c06d05c21dda511c0dd11dd28866a481811a7d286e22c845f19f9286633286aa942b034c0dd80b0937b034c0de80b085630bd416681f90561269600e88e31b4e0432135c26b1976)) (q (ReplayFast.packedGroup 6 0x3bb47ca40138cd20cdc3c0877f0b1a12b4257866b0c7e0fb41fa83ef01de2d542bf8ed100262d6c3a6848d0bf2189431083130ba10c2e3c0877f0b1a1a344498b551f2e125c25683ed1da22d6c24685f90ac615743128621035214e4061831306163a2c2e8430d9f3e0c343be849b18c22a9e2748aa7158e3a96449842515c9318656b843d1b6a3a942128ee08efb2dac27b8862861b3e7c24d84af01da1bbc1f6877d18c22a840ac830c98c32b5c21e85e31d4a3b445b6477d8dde2dac5738c610a6a1df27cfc12f1f3d320e4498aca8a37160419c44638bce2f8a160c43d08c2118c2aa82c11906146a7d2c49b15421bbc257815907da03b4186cf93098e30cc18680170d3e3e827d1c49b0a393e860cc819d0196022a7cfcaff16122c5c5df8aba9f3b126c6d84f999f26131c1a44f978cae160446e4c4d84520cf245cc37b071622e2040c52f0bda02046264f9596b22a045aa4f019e022c527b5c5850b063daa7c9c58518653e460888f709f1b0df43dd4c419eca31027c4c4071f1137ae00d84a91bd53e2e10182af01613e2629785ed1f032b74233412f881604ba7bec53513e93dbe2be85f70bc136ae3f68379137533ae1c687de9103041c707412f825e14b4287888105461a5c39a4c878a6e14d44f2412f8a5a312c0974c2593a227dc5078bbf887a147a097cc25025e3e040838f6f19d634bc08280ff190e36ac19c8f7b177e173476e8f7d042e3e1e20f8020990f3e04612812f020e3dbc6434f79871a1f8a697cf850fc613cc4f34c8799d6321c7c28f78990f34bc5d48c869f0b13ec27787de9f0727c44e58db113fd3e0629682d1053e128c2508651025e3dbc61283391b7233ac2738ba91ef617347be8f7f842e08a46d34f7d871a1e8a7bdc38d0fd53de64f889cb13fe178c5004f719ec20e8c0dd8198990f284c50889f913a610f46434ceb942227e44e9843d19d504be7b7812e9a5f27c44f389ff140634bc5004f6f8a5a179c1a086510b0a160c14f80ff020a00827b6c7d509e226027b5c0211ed305bc6194f67931a3d2c4c0493180de24c27b2c38106ea0dfc4014f639e96148441c843d10213d860cc819d0196078a7afcb81062a269a7abc5331b693d462f683409e9b29546d88a2e9e5317e45eb4deb8cae1a342c286529843127c2968c2099e310f45d74c4b893e3082612c40b19e20e04625852d1bd63d447a68f570bf23ca429b8c249e5314b47ab85f91ebe3ca455e8f5d12ed3d7e4c68acf1ebb12347824f5796b22b34794848d164214dc63d855d16a2139c3378ba10d2e37da7a6c52d16ae2d6c7948b230a6e3a8c7a68b529ea32b742f6852d08de02046d583409bd714b43468ed11e822d545ac88938afa17f44498a8099e30e046258add19e214d46f58f510a3e3a8c21e8f570bf21aa435786351eb318dc1d485e10a3a3a6e14d8e9a9eaf2ba47a68ae29ea314d42968f5118f63d5c24685610aba139c0aa82a30c96382c4314f5795ce3d345704f518a5a2e047948b3b1e4b3d2c75d8f2a99e314d4296868d1da23d047928cf10a3e3a8c21e8ae49e9f19dc12a85810b713c962f38f249e9b19bc5d08f458d2e09da7a0c5e710cd312e625838116923cbc79ac37514a93cbe339850f1c1536ae29686510b0a160c6df829e9897102c797838118962b7479a852d1b5617e42f18ad71e522afc79ec53d18493cee6628a2e9b572b545b6843d1e5236ac5964f358bda3c96296846f1e6606447924f33898e0cf2792c5ed17dd178e21e85e305363c941234f2f968a0e045b5840b0a5a3ca459586670a7a1d9c3568b9f14c53ca624f8503054537762fd85c10c41312e296868d0bce219c6ee8add1e5214b4625868d0bce219c797843d07022b5a797c68d0bce219c1c08ea51e5b102c7684f29867e3ca2625c68d0a5a179c4338c4a9e53179c29686570d1a1044237808106820cf43288649098e05bc3724f2783920e8a64bc5ed192d3b6632b85ed1d4d2e7e1d48f22825f195c34685ed0a5e04ba28fc5350a3e2e7c0ac863b0c6e1794356829b1db13c5e29b8bd68a47178c78b829b07523a6c2914f2587523c5a791c6731cd53c862fc86670d553c7e1ba837f0ff1148e1d98a550a46292a78dc37f10993c5e2fc85df0c6a1aaa78ac3a91d612e261d48e9e868f0d1c164807117113c4e07681cd03313c3e284834a9e1b19c47054f0b848e296c5fe867306d93c1e2fd8f05862a1892780cafb1df62c3a77fc68d1809384e29b8e129dfb0f742294e8d8cca17ec7464efb8a6a31ea6d5c49d1b553be65fe836a9b8f17ac6e34ef78bce0cf277ac68d17751cbe29a872e915f083c10688ae9de70bdc3154ef186fe2122776c3b314bd39ae73582469dd7254c773c5350ecd3b8e33b85890ca53b8629e8535165d3b7e1c688129dbb0e343f34c3398660e9a761c63d1d853b6e0ac8ed98752099a76bc53d164d3b0e1a38ec30b2d3b562c2821706913b462f38ba08437161410d83489d970dd44a94ec987da256a762c6750ca53b0e1f680ed053d3aee0ac873a9cb317a472c4eb98caa1a3433986529c9310dc7244eb786ea296a75ac49b1d6712645924eb1839a0f42757ccf114213aae1c08c9e9c8b39143544ea987022812753c68d1b6d3a9672d8b669d4717f433286a89d3f095464e4e9b82b2099a74cc20f170937be7148dee9d2f) (q (ReplayFast.packedGroup 6 0x271461948eb82b23d2a230c43d08c123a610281f4915b23dc1c4882690370c544cd4813906219161bf89e48c4b153450245618d1a30cc1d3801b0ac1175e1f2842a8aff1a3407e819318660e9c2b0c01f095229ea2a6c3f30ddd0cfe07684e7095d0c3627284870a9904460cc819b007e0442097c4a51b7103be55a8f9c810305645564013810219f400980ef067e020433e801301de0c34040812f168a260c5a385f90cbe0c543118cc50d56224c2e68a5507522d0c74f890c825f0c3409780810cfa004c2b08b05093632245a94561861a04bc2b08ab30bc62c1a2b0c30d025e020433e80130ac2126c5a984f90bc620522b0c49b16a62e3c2128da8861b020433e801301de0c3419fced9010219f435b430d810219f4009812f061a03bc19f8afb159a2d5c27a848d1d06211219fc53519062adc58a848d0ac20754415430d810219f400980ef010219f4009830d066e17e43be86570d1a0cfc4af848d1ed6377478b89870c8a25da19fcf5d1dbd0cde1c68846861b04bc040867d0026320c29a8f290bad020619f830d010227fc38e884f0712246a040c081061a0cdc00980ef061a0cdc5ac8535025e2c5c5738b81091a218c27b855c866f04bc19f833713ea2bec56680ef108a204c5ab4337867e0cdc35885e7016a03bc2ec89ea866f0cfc19b8f7d139e283c246833f141e250478285fb14121d9c56889b6866f1c7409783370afe23ec1c4882a8aff15fc27b84e90fa2206c41c848d1e0a17ec212885a866f2c5443084f70afd0c3619f830d066e27c438e883f0712243219bc081061a18940098acf131a0cdc0778b5a8c4b0cfc31289c9115a27dc35885e7016a17644f248ad8bf2123478289388c4b03bc3124813891a13dc74146258e3a158c312848d11d60e2440946258bf21c7451688ad063218922b1c9130712211a186c0810ac604bc19f830d01de1c7447485e311da0e2440a48e9923a0e2442845638102158a3c4c4f71451158e097856300261e2455d843d175e03bc58c47898ac6004c29a88e901de1e22474c5630a6a2ebc21e8aa717e51e2624d8db515d1158e19f812f0f12158c24d85350afe13a44748c250d6202d46da89c691d314d42f18767154226ac0ac8c608f131c743c480ef157223a467888fc95732ae467885d681df1df47b585e701de2f4c72d834895730e2440745d78bae2ae23c4c71d0a6a126c2bf84e709ee13a43c48ba71c8a2ebc21e87a88f131df47b586b10bce03bc5e987891cb705bc7aa4e458a6a2e9c5d785f9087a204418c84250c46170c40c4ba79b6a20722bfc5350abe07342bf8ba69bf7089c19c4ba79f3231845d380a5110d37ae0c8829c8c8b19d432286529907126c27a8b52956b056455a4bf38abe075440f4b538a3e12ba55ac4c703e928b62fc8f04945307542af477d820608c414e451f81da383a19fc33f0a3d176633385371c89175e5df8afc8a3f175c009812f0efa37ac55a866f15a2325c28f85d90bf233144a58f5d145917661ba8a5c8a3f2fcc28f853502b210f42ec8ab90cd628a255acdeb0efa175c0098081156a37ec6414a5996a62964711c5f9198937ee28f8535087a3a8c3b38a32956b04bc6308159156a320e641889316a60cdc4c34ab58a3e14d4550843d1d462ad26f5c0130d6237ec34680131e8214bc3be85d7025e1c54077815917e60dd44498a5897e7147c5508535087a1d9c514477d8bae004c097877d15a219bc5f98e23084a37aa711c1591d6e176624d85350bb21a5c34f8df709ce12bc789855e8bb317647994ad1802619bc2c0812f1d7231840b78ad08efb388c72d83750ef9396e711812f010231840ac8f0115422b345ab8b51131212347834e23825e1c5435880ef02b202d46f5cbf31542296c6358b2097e72bec7738a4295ab0e8c44380a503762e9a443c3a7110e0e8a53ac3150c45271600b801b1f211df652d8a751df629ba351ca3d1e9a126c52a45d78d46175c00989c501de04bc5f98ad50bf2318479d85e30ef931863398c331f32007c6308dea95ab03bc5a38ad5093636d429e8b2d1f32318634b80b497e72acc58385e315f12e3e5a38ad516ca2e0e21e8e5a938b175c077899316d20c540978b051f262d1424d83a705360b14163820500e20d2419c869f07da2e3c0ce46a38bae17b42038f328baf05bc0ac8013025e1a347c489c51706175c33986a311262d0c7cb8ad19e8a2e8421283fd09511a8e24d8db10a3a14f44498abf084a2b422ebcf3509361be46d8851d1e9a3cec35185d697072be45598db10bc61274583878115d927165828b45093614745a2853d16561a2633886888f031ac405a477d998a29522ecc3ed18921bba2ebc5d717e502060408f6b0bda17623b6c5ed1c4519ae2fc86690d5117462fc86a88a6717e43574337862a12342fc86248027004c19b89f907eb0e343f04337825e004c19b89e31f12274c501849b142210f46da85330df227bc0ac80ef14262e742128a0c866f3e24009812f066e0fd42b184f5025e3e240098fa50ac515fe0ac8aa08ac72efc4e243f593be3df427a83ef8eda384219bc12f061b276424d89ff13963e0c2f1815901de2802185c0f5170503be2f38f9880273e241c0830d159e2d240978aff002613dc4244013931a2d6432b868d0616297c009849709322c9407785811d8903be5ac898d0616) (ReplayFast.packedGroup 6 0x5f451a83a3048e056414d866907661bfc35681f5154201bc29d8539040a1dfc66282c9058a256c54b8603017200c47634a35875207d426381590cd22a8454086ad16aa14dc2128b24945f01045848b1715fe3c9457b8893145710945894a05870227ea4c9c01313130e3442549878ab23c124c1c5c712fb23a45c249798b8e211a4bbc381197525b6765894492cf314450849619c82274a4afcde913f1257624d8b5292a30fcc54b89510965252632d89ad074e19445fe85b892830e9c476c29b1235219e0c88468908f2e1431182bd123520561bc88629027031c30e82e70d8103be1bd80ee9023392423347f7870224d23c3cb6b1692265c1f58ad68e1b13e427588328d4713ec62145618bd23a9a1acc331019a034c0cd40ef871a1fca020c041002603bc5a0835914c2158458080ef0082004c440857e8ac3010400980ef093615842bfc9fb06fe212a2b0c67304690d66077804100260de4425414f875235ca077c04101de053c4ff837f109d053e0778041109e15845698b45029e2c141ac87f716560564769414f89360fcc377814f0961158644080ef00821a3429789c5168a2da44c9884f160a126c3c38e0f01da0554257433f92fe392a077c68901dd08d6707833f1c1505be2e48b8481df05bc02080ef0ac219cc79183a9112608d46b9897913ce2afc10785e3152e2cb43868aec846b27c44c18ac90d462d0c1078a97046a143c57c4561808203bc0b785610afe0dd45178c0d149515864f889b3108e279a0b7c04101de14bc2b08f2f02dd148e00d8f6882df1a344e2857b02de24ec4c18979102625320b7c81102de148a409c6671bc11a8e58d8f21168d15fe79a89f08ac314bc077804111da05642b0857f0936147429e89e706fe20ca2bfc82506fe27622b0c9f106fe20fa0b7c97f041e388c4d940ef808219544a080ef0a5a20540b786730afe383a0b7cab50d4503be440894100821954346881301de19cc79183bb0ac207d4707816f008a04ac1b881f710c30f94010481393062584409896c81df01044a0868d01de219c40a86a302b22b52351c6a310c23e743b3853d157d21864238aec902b2c6c57c883f159212642768e1e81df21843c380ef06f205540a48e7d147903be41f882501de20524a0c8810d1a14bc4e28041129225044a68e231329252629786550d1a19cc79183bb0ac207d4707816f008a0644095837103ee00841f082770d2e11c24a0c0410a5e1a344e2852f10c207d4102897f0a4521865328b47165a211e29e8766902725e43e584ed0a992046532837514011fde29681071ee11cee39d8dfe8ac717ec6b340418d12004c4a080410ac61cbc3fb8bbf16661d9c4bb8f2a8fef2b0433386ad07520ecc7918a308ac72c7439786670d5a0ea41d98f2314ad01062b18941008220423e1c20f061e0b122b1c0410ac61e0442345638ac601043e187670fee3c8c1d48f2b1025158e02089410ac620464088535129225745df878110c1257633881d50a6a2ab24a4c9490f0220724a4c67103aa2ab21f5c43d07d5204640889490a6a2efc41c87671e562e7c3ff494983aa14d42af84e709e21d9c5df8b3b149e1ac470348118a6a25244088667093a3d8c75d86ac929314d40ea855f09e21d9c56287151455158e02085631291254607682050539158e33881130ac5252602087c30ece1fdc33981f5098e056413b86b114a2262a3fbc7f71c0629223e1c537133628b43588e5f06f22922322c04500e501064a0864500821a243e148318a6a091c1d383a902b21ab431b851c8f8714d43e18aa712fa199c35683a9076625423e1c535062a2a9c3b38c7b0f8612342ae84e71062083c162829b12920d2c59b49499e963b6c7954831869628223e1cac3146a2e7c79540419282191402087c312be262424685f90c4216ec78789868f871f0c4fa820f126610945a847c3862a17e47828623091a16ec284834b159501064a0864500821f0c2fc89f5164214dc1ba89488f873c14662848d129214dc55e46458d122504322853510621f0c4b3897d0fa2123455b47c38a6a2ebc21e87c31c062572418cab5106119165388a050c892ade278855c8f1314d43c443358a6a0cd452a4ab3956a2a82556cc490abd211e2b189f706fe211a2b1c6710caa1a342b181f51c1e0f943424aa78a6a15ec2fc86af1eb21aa252ac5350d5e2a842f083a91d3525fe21b8315059601c44ad83ed08d12506344894092ef0ea47918a68808301044bb89e5131125264a48b21149217e46fa8f229293199c79586a9075217e4785494192820564346852f138a29544a4897f1e96262a4a4c04114e23d2c4be85f90ece1abc5cf894892a33c8c4a84a7180821f24701897694ab25040ac868d0a5e2714528c831145a1d9c52a8f4b0a3a294431b8cfd1e4529564238e03164528b629a8537164520c650287670c8a3d2c28e86370d5a1aa41d485f91e46293a322c83103aa157c3c384f10c8920c641889e5108928164cd81d50f0e0dfc6434787862a0f443c388e91b45279633385d0808314d40204347841e0d1a4cdc5350a6e20c24a0c52f1336131c0fa894093930dfc1ba837d0f4927162f48866933714bc7b88c33003e006c25484b9133526b63468a711865266e3258e0a92832edc476493984161e8a48dc57b0bc124361bc884491f71f741bc89ac91db)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x278c4e5818f10210cfe4ba8b17002614a42fc8a4f13c6083c19f4a4f92ea2c5c2fc860311fe148c00985290d1a196c7118a470cf2130670781f5098e1e240c884c107f211a2525c505002525e61bf89e28593141c0094235846a0b2452589790a9a1d945634a4b95ee1d9457f4a498ce6398a164c179002508d611a82c8945f05b479342c98592174659e876516b10b2600985d10592272a408c20f098e0e8c61781c91ba10b2635a868d0bd22f8403e82c9008214a4517881115ed28be3b282c980e21ad4294898d13f228bc10783a705360b22408c5e9095a0fb440845d1802614a42e88a3b008229243b28b3e949317e479e8847130128ee5928b5b0cce17e435583a911da091a423c33f095a16444234a358cce19a452945d195ee2c643338aff0a7a1742517c16d031e374462c49cb8bd22b746e549c58cde1dd211ac235138a004c4e5876515e527160098235138a272e4e5867309361acc2948c5513e614c40de888702b214724e2c68d002614a44e28a2f0eca2bd2517c9cb0cde17e479e896b00622bc24f9c6b30a2215d24e5c775002526160548550846b004c11a890d8ce61dd63598774846b1a340098529138a08d4337890d14b62d5c5f68b50921b224c52c4235846a243452d423580261a3429489c5130a08d41ba894b14ba083c4c9c5f9067d08d64c98a491362126411a499380261a3429489c5132618dc24c8b23076606224c9c0130d1a14a44e284af01da383c71189f6930b004c35985290d1a271472f8afd15f6388c51d497f962e387c5734979964a38dc56742c187463c540cc40418936127457b40318b7617dc42340138582004c018804113262d823b2c53d0ec9238e42584f3164d00c60098041058200c45bb8ea91102004c02082c100622ddc5858b4d19063aa2351c4ef12fd00c635180310582004c4bc898511c613ec42086bd177e205a4c2c88112f300c4160801307dd238e1c088e313e50fbe1f784f509f6209a1f7c3ef071a14d442046a380620b0400986a3070225e427789e88d472204351497f89f620d2351c0310582004c351872f07dd25e64f486ff8a6e0fba351ce5d09de2bba018c2c10082004c01886590d1a148c5a78535177e1d9456f8b3511261d9c24f8b730dfe29b2160c6a30581258633a86531293161c60143eb8bd2101423342c180820b041f587c386fe214a3b2c49d1ae60ea4640851c8d470e041f5c3eb05823de435146ff88263874771802087d7220416083eb0d460e3442743eb85821bfc49d89d90d461d944f883eb068e272c500852f06160fb433f8bb48ecb1bfc160893b13b21a8c4f883eb0dde0d1c4e583ed140214bc18546ff8eca1a8c16085230d1a07d4102838b0f862e144a4865b0b7a258427c86ff1099258632d8b030dff1bfc3c449498e1a2bb427988248f8723d43c3c4f90f611d96351865f058207d470786810eca16f41c6884d0f62107c34246a385820104501888100610fde1bd87be85831e1c16043478bf225e2160c3470d46252427d87bd0fd215ec1a3894909f6139c1fb86a30f8614b47c2849f05461af41f687db0582165a3e1c347129213d41fb86a300821f0c29a8ea3084a27724afc38d0f7925261fb834711c714d41f748318cfe3a623e1c4ef187e27521fbc3f70f0f0e041a343f7868e1a8c1fa434780620d1c24f87870cb21f0c33c89ad07ee20c23e1c0410d4618e67b28daa868f1e1c018852d00821a8c3e1853510620a6c1a381591ece147410784970c763b0a1a3c3a3075235cc35689810c720d1a3e1cf2513dd1e1e02080b90d47220401887870d451e2610a822500411e1e27a865f0d0216f42e58c830f0e07d47078685083e0e344214787871a1eba3bfc4c7031a383a351c0310cbe1a8c57d85350d5a0ea41d983a3148605647a58af30cf239aa351c0310d4603ba39dc38d10451a8e39d84fb0d46224c21288288e77197c34085bd0e751d361c687c48e770e340fa88231052131c418867707ef0e7c735433587da0c2e2f48f8080f30ea47354031802601040188b61161a2ddc4498b73169e14d419a883115421d9c2fa8bfd02b229b46198677040216e2018c0410616265c0188a03041e2dac517817d16921e1c5c28a970a5e224c4ad83ed07ee01e414d83a702b21dfa214c5e90c510c2e5178031008210a44a2898d06161f52214c041145e00c42148a1116b20c2c4314429808228bc01888930f1210a439d8acf15ca0cd455088310cee17d40ac8bfd0b7208046194429808228bc018842902b22a8405ccef113f101e610787c31862368c16285d3017201e44c2874c885301040188523074e131c6198bfd08511e265df8a97041e27e239dc95f07d62582214c57b074e0a6c2f083a307523cac1008017112614bc681873b07763e2c3c485350d5a18e41a38e75085239c23c4cb5508522c9239dc3a705360e8c443895f037614d40cd873b00e230c44dd4031808200c45b58997145e2d243c3852f03ea0814263895b02b20fb43bfc6f9086e25fc5b685e908cd1bfe25285871d89180e2e48846806328bc01880410c062d643c488628c07010434688931566196c4248b5509ee07541c4855f122a14dc59281f51c1e1a1429cc4a511c500c602080311dd62632018c041145e00c453b8a5f0af629542fa85fd1e4a2a845398a5302b219d44a44031902a) (ReplayFast.packedGroup 6 0xb3c4c98a78858301e427380130d660b0421e85290c960d145258574887b004c1fac4e70ee50b06009850705820b241fa849312e10fd600986b30a523154298862502b20fd47d1898b0cd6252a1fac9730cd6251a160c07909ce10f4009850705920b041fa849380261acc2948c550a6218940ac84831f463ada241c9eb0eca27d21fac2c100261acc29489f318aa0764298862502b2063c2a8848308d20fb41fa8fa313ee19ac4d842c18582004c359852913e631540ec8625031e1544241846907da23ec1fac20f12b50cfe1d18911074d0cde33a85b88593220403c84e700260cdc1fa82c90ade076c2988a2f110e0cfc40a8a76867f05647d1833e87eb004c5258e0e866f004c29483f50aea15bc34b8a2f110e15440578483066e37ac6e543f5802614a40ec8a4b110e0a740c78337015e15442b686970dda11b219bc3c506171c04123416392ea260427687d4817719b4185407980f2124c05d833712a205f41fa8659002614a45c3849f02c50fd632c80130d6a1a3429486a107ea07644bd8c368927124c1c080ba8927257405d833700f2124c2668c53141d133621e80130a5215ec2a6874905a213341f685c70b2515362bd85230cb2004c294868d020a153424f867905460fb460285930b7a171c505454d887a314c266c9f713da30344e8443d80260d6629484051c320b4425083590d2e11c423381950879124e05d833718a626e221ecdd70add0d6629485750ada06546eb846882fb19f41c68c40817701e432c801306b2257429480bb170e127c51581638cf215344d640bb80f2196400983590d6a1584291895d066e0fd40ec812b087a1744399873b017630542668159139502ee00986170aa605f41c88195031a131c6198d3d19f2348400f816308a61c246b18d61076202ec22d8492887b004c4ae835900f21ad443f80130d6a0fd47038a4a87eb004c35a85290ae90d664ae833700f2196400985290d1a2734515852306b22e1c24f86791776041415189ad07c23bfc2c5818d03221b943058a7b0c06114c1fa89a714222e045be820f0ac50fd621e89f907ea083c4c685e313510d664e685d100f21d844e6833712ba004c29489f90e760d6476482d086b30cdc4e68761145601e44fc873b0be6257432c80130a5204141ac856702b2272c76482a28acf14a41d1819b0776022c4c2856e86b31a3400985290d42148c0be83910ace06540c68c39098e0e8c1d38d3d1a4235946b18cf907722ff403581ab02c6013c23b80bb06b235643828bf11ab91d8603c895d002614a43b08a51002614a403c8a2b12ba293c0c88a5514ae3862527c52307460e9c1dd8bfd0256293a52bc4bb08e1295629486970ae92946009852900f228ac291895d03b204ac3b0818d074e2ff4527c3710c9638624fcca1313f2178c4e94a4b83b206344434a2b866e18e44e6c0130d66257470389cc93c3004c3598e06939f06342ba49cd802601e4359852912ba18942ba818d10ff21fc60a49cb8ba2125c1bf88491b62207a4e3cef9048d26ee3328b388e6727bc4fc853d13de27e439989d292ff23243f6495d80f2254628580129043029c05283c48e77083c4c087651319189600988871e4e07645d9454d831a1d3a266c0130a5230cc00b8fa0887b356c6b085db1acd0fd64b4820f13a50cde4408078861714f42664235893612645914079846a0c2c4a083f500f20e044fa8625139d01e619b8235061625041fa80130d6a15842f4864100261ad403c8c4487eb257469d430b846a0cdc21e873b07ea153437783ed0702390c18589cd0eca10944e3430b802614a418543f5846a0cdc21e873b07020fd203cc079101d1d9e2988766901f197c729473b80261ad432d856112a2257476f443d866e08d421e82350bcb0e04290c38d0fb910f6009873b0d6a196c2b0857b0a52203c21e85e505360e9c0ac8521093a0e347078821031a1472407c38d101d0cde11a833712fe0e044fb865f0eca27b434085bd084a282a4bfcc530469250e1c0894290cf0e044f04337846a0cdc43349538f1207d219bcc5312ba0cda433c86712830e3441548678df2314c4b946f9868e0e3441644cd893a1332260c69708cd0cd65098e2313750b0662e89de846b08d416082c9066a13045ac849b12fd1476282874e898308d416082c9066a13042a68ea4898326345678a97041e25444fc4335846a0b041648abb162e2bfc21e8e4b0bfa28aa160c2350592004c29481db066a2d6424d86ef07da12bc0768505086e0b041858f5e886f126c29481590a3a1be429884370ade063c234433583b6130400985e90d6a15843468be11396219c29483350ddd219e4c689f9041e004c29485050e9e30b40c784c689831304408c893084a268a260c1db0982004c29480b90936224c4088847884a2dfa408c5f9108d180e2b785750a861a5c34a8c851b95130629180130a521a3432d84c1131a26a42fc894102b21be421b86030cf2204445b8e0f03ea06445258788902317240b78bb5040a0fb4433829c8c0733144a944c19022257433c865b0a46004c294868d16b617e430184c11229292e1f084689023004c294833f093612b41f684af01da0a7426381590df210dc23384690d2e063c7ba433f9dda297c5ad86690311076e4ba80130a521a34525833f16321ad42f485610aea15b45f081db0a62)) (q (ReplayFast.packedGroup 6 0x26c62fb89b1173925d6184897494bb0a846d14a5b8322008252cc65906da0dc40e2866d177604aa52bc03f011d28262f7822d17c526fe11185ef069123ee24588fa934b179c314493f927e26fc1508a088a5b14b44d240c9806e03223b9c77307ba004252acb870a4a13fc02382a294a317b419e4a4f8a5a0a7a525c35314751e463cf837b0f21290e59c885f09da2c4a51dc2ef049128d612a8292945f14ac1684a2b99c6341c0c08d08924324845158925125e16ec4944921945e28d449185c1124128d62de85c7124d28be2e285cb0b9a2dc2515ca2b16f2170c5b94a2b8b7e17245bf49f9805227e2513c28700bd288e01483ac941f0c1c3084a0b827a05440aa8ca493f309e402b49f78a1630521cdc33b073527d60a481cd17962f3a119c03b047208cc2f7834093e71f8c29b87de816f02dc00a8e2493c307f417e825a93a3261401d80a700cd06667b081b903311fde07287f6939b12041f1842a87af169c5e1871f07ae173a4e5c1d503a61e4a4e3c0df025926ae1bd8381135526f623a84909377149435a871a9373171c167c6810c6a16520b1c2cf02c526c622c8620934f14ac23849a59b4e0a8a4bac57b12ea16524cdc0490fa1264e0268f729317383c1194985851a38d236ec3570db9260e05f805a92ff1b441d6497b88162f4a4bac91b040a0a6c16b49718cee0dca4b6c40b174125ae2da85d087d714ac1f549678bde31f210dc5ef0435257606f8c3892a3007c4d2446b809e3a52234c46b0d3e11a24a5c06b1445251e1a08ed51735250e1c687fe9283087c0fa493781e612ba47dc2fb137918fe7448628868712bc256834307da36ec31f48db8a6a37fa464c0ab015a184245cc67704aa22d6092837090ff0a341b848478646182418b44158bce105462640c98192022a201c58308060d0221ec43d1aea0f3c6a6463982fa18e2422ce69002120fe09287588e9b197c3a64831875e1fba415c1c9078520560db817a8ac73b842b18b48867f1144008432185b60b7419082b8866b0cd419f455d8a6e157219ac38106690e761cc8b3c82c30a841ce40fb839603ec0b048118e560c5a0a5c0af02951fde0df812a857f02ac7a941699c5a0be4196414b81520cb207dc0fb116a0afc0b4413797f2052c09b8ca48de7006c37947d187ba00823bfc11b0012110a3b9c45500211d961b8836d0ec30714095412f8cae2ee432b854d025d1d4605289848e9b199c4dd47498952038c707473b8eb21cce181825c8e130c1c30a459b8b360daa37cc4a701d501060208eb315fd1bb61d78a828c4b18946dc46d78dae0dc2372c3b317791abe1d78a8a8cdb0dc4335c0e70ca519061d78a808c4b03f470746038692160c2c2829d0be703f401044db89b6134432945e38c2a0c5a2e8c30504b9159e70d801085530bc415445638a6e2c9221bcaeb086d154e55785fd1555153633c8c668a4714b46d3802101fe0d12266c5290ea1124e3578a1916aa14d45b34483810a2e32232c3af08c9076e1d781da887b0f241e58d42886f2bb429e8af887eb266c41f853d10650d661ac83c9079e353a1accd770796351219fc97f11923e3219ac8c907161e8a160c2c106ee0de43dd42c190060e2446d42af871a0dec1c587a484d70ecc1d78a2683b72a1429e8a8683b309ac144828504e632d20c8c0e30ca5063e32f8a34831b0ebc62740ef870222e2040c77f03e901f603c84e7002614a4077852300fa1ad42f485610aea15b432081d9066a063c1d38c3317fa0abc5ff837080fb01e4273801306b201e407780810cf201f40c68971032213e43e8419189ce004c3b989a6831b01e403e818d1282064427c83810fd1064600984e7128213e42918845071607d43db84c70f120fe421b418d80f2139c077807d010219e4009818d0ee62e020c6c01300f2139c07780810cf201f40c685290d1a0c540c88a11041e368c165829b00e2091c1d483d1039a180a0c8c43d00f101f6077808100f201f40c8874d09f2076c4a186790cbe39ac1d4818883b7260c3e941918df213e40c8834707021faa0c8c4f91306224c212885c80fb03bc0408079002601f4408867907e901f60ed807901de0634040867909ce004c1fa80b900fa224c423407d8cf2004c294868d062a39ac1d483bb07a207342b786030a62150c03e819083b701e407780810cf2139c009877303b5020603c818d01020b042e883810905020603c818d01020cfc3fb84eb08970e0449b433f867e13ac418834713d90cfe1a38866810301e40778081067e28ec3b28980867f139c4f0408181de01e4160808085930b2427584f910710446279882c810317440c68a3b0082148c27380130a520fdc18a833f0102044219fc523002607340ec83d102560ea44e34081810215ba160c07909ce278407741919f46056419f418d89ce004c29481f51c1e131c0c681910aea15bc34b82c11b950fde58c886509da2cfa077c07909ce004c29480ef0d6a17a42ba856d03b2221c0c7833588da0b06376844b1bad03be16080ef110205f2077c0ef058201e419a84f907ed0cd64a383790f8903be03c82c101de0cd427c837b0ffd0cd65218379105503be07784f906f60d1c40042cf859e13ac27c87c6859f25ac27987c485932bcc279882a858301e416482c112da139c009835912ce15ec00985291bda0cd41078de90936) (q (ReplayFast.packedGroup 6 0x31c66d80cf02be33940de84871e722dc20afc26502bd09a63538ce884cb02dc2448265006a25aa132c0b7018e336c11ec28f16e1057e67480b7018e1a9c66d40b796b202dc66a80cf0912099466b82e903da08f4058815f037a06ec0db8ccd19ca336c66784cb06ba3a4c49e423d816e0c1c17d8b7119b502de2178ce719aa33a42d382f1016e098c134843119c60aec1488cd90cfe174c3a58e55149609145ab823d19b509a657f8ce6816f335467380cf016e33a41998cd900b2019c669803d04d22a1c57f83d68667339c30d826f01b610bc15dccd3150e0f5a05bc0b719b2122406786e101620c1c59040b78862335405b835119c623ec67282fb019e37e415d848904ca28541cb815f19ae336c0db8ccd03da333c26586f0816f338c47d8ce505f602dc66684cb1bf20aec2448265142a0e5c66b8cdb036e07b41ae86f1199d031e67380cf03760c0c0588ce1091233a430c848719ca11cc1998cd9050a031c5ac867f0aaa12543a084470baa16ac2d28b23085e2a1a199c1bb06062e945d1828f06651b860dd8b2084cb12240678bb10602336c058815f05de06f40db8ccd19ca0d7406c86e10df6393c1328cd316b62dc61e48cd896b70a441668df88dc31b845acc43119c52d5e0638ce084970f34668400d8362013c1ae8b571d7a3b94777800d04952d5e004800b179124f6125893d0c59288e30e8c34855311f415444dd999a0d8c66d42eb885a338a08fc0d1192200a40698cd119c202cc05381a502762d5c66a811f08ea137466f825d04c2273413183510992015c1a68ad2823f02cc0688c9101a633445ab8cd502760694014806d0152029c5d28ba314460974130826306a2015c29f86cb05d6237c66d811f06ca13242eb47118e22153a511c0b301a232440698cd1003e04ec0d2804d015210ac2648a230d963ba446f88b1023e208666d8351104113765d28ba308ea11dc66f8ce509ba27325abc1a505d201da5aac13b025233325a8c8df1b5e0d441b18ccd0282047a3bfcce31c16055c33f87ba80cb339c30f8309039a0354032843119c6156c0aa82850efd2d262718ce491670e7c0e488b2968b01dc66a477f8f721ec435a86330d3e1d3a39ec7410e7a3a143bf481386a20d8c4098ccc91cb0f2c66d48b180da0bac75e472188ea11dc23c8cdf19ca33a42d989cc8e270f2c66842d587c22392108cba5174627e402b8cd3004607dc015802107c233720ffc47919d100d60fb8cd3165607f467381ff085e0ce454382d51e72337401a843119ae079c45882bb04221c4c3908b45037606dc66d8515199d2d166708ce303fa007c668855b122e15bc2a281c3039210ac1d38cdb04ae135a458c1f703fa334c5958ce703fe10bc19c8a871e7e0b5666b8cd319b20b5415e88b0965707fc0fe8cd7040a034466c82d5057a10bc6738339150e22c613d88b0964f3344592c3cf19b12c8e0fb828d04b92c861e48cda963b030402d4b1b818e187c24a4813827a0d82398c06d17d51b061378ce68187030c0d482b488831cc466b8be90e3e110436086048e63121c0e48911073e033c66881a51c8e3332343c5a704de2fa438f84410d0e1b062ed86bb95ba337a11ec61b0b4e09bc171805103ce002c00281ed19ae0bfc15982b905760e7c18e8ccf0e623ba402d8c910d76339423f81af04791aee24381c91222338406784791026068c66846878d7614ee23c8ce0856b186c2d3826f047a01b4035800b19ae333c343839f05fe0aec15a423d85c6014411e86c103ce07b415d8de519ad130e29d8494826333842d282e3054a014c1848ba517460ca423c847719d233942d98cd101aa1ae466d84c3199a071c09842a58002002c1524b0b80de11d41944131884a16bc098812b01ce2372584c05f192116ce2d785b3174a2e8c0de8c090ca504c609886de8d9f33340a186ce960b0f3c6684b0184e6339a57fc61919c12bf6031843495f707d47078af9808a0432579c38d10a91f6e3ed837f071a274a249c6ab0cbe124a575c4f909f62c0216bc5eb064e0b5a26bc3b3075e287a120c3b30481133e26b84cf0ca5137626e84e11c2d1836306825e90df21bc65781411a3521be0ab8bd08de31454378862c8c1b183414c486d824e1f1633c84e48f1b1e343e2886f01ea21b23e2c0f101e624d23c6c7c50f1a03dc3de4ae58a5e119a3edc81f07021f6a56bc9571a212b5656a8d1308ba338256ac45f08b2337a2a0c0c10a8226f2569c13b023d2b362448acc95a3195c32d81f704712b364b585b5003e10aa565cc0b16e52b2624c84eb09592b061cf83c28e7f11644de85db088b1cfc60e8444937b11644de4abf9bb61b4402e4abd9672172c4824ab989b21d62448c47f0a7d21e63cc889101ea21e2434cab903aa073c4344ab98f62074c3c549f5979627d45e64a51880e2942515c5e708160cf21a1c499068505fe0bf8a2a956f142c3a7473588161cd43a34ab58816312a3aac5250a161d52559c67d06692abe2f88db6955b0ebc3554aa784aa0a5a543ccd30b22337216bc21f05ad29ee2e0862294f315b453bc69f0c5127ee1c683810fc924ee1a6811c915f22fc4fd820b12750826457898f0412245a44acb0309f620a23a9c4f509f2213234ec89501ea21f234dc4f509f2214234ac69d0d2a1a6c3a94a7191f618a23a9cc3d0ea61d3a52fc4f91069) (ReplayFast.packedGroup 6 0x11dc6704611891e1842353cbc519ad1a96271860e8c27169c673461199d2039466781ad07520da466a8051005a007400d8bc519ae07b41ca8611055a176c66f8dd70c1d1846035802d1d9e14ec7ad45cf8c1e33a21b4c5cf06c6336c0738ba517460da43298125003a16c42e9842b19d2121c307c6a719c9173e073801b174a2e8c130859d8b6216dc329448f818a3382222c15f1921024e1cf8cce805b111416f80d7003600342478ce905e60bb41738cdb19ae336443d8bfd073e0e441668ccf19a6024c12d8263064a0a3c0588c910052338458e86cb090e120401684fd99ca18c466f4093888a123c67482ed19ae21ec1798cdb073e333c1c880d7001a0d441b18ccd01d6302456e8ce519be18c43818e8506c2204c0a08092891f122424744c38b6a183c195825c891f111416f8f76888f1544672444585be006c0068cd505e20b8c1748ce919b2335c22282b3001e1842222ccd505e2122467443b782ae338a05ec47919be2b5405e85db07aa1112134c5a705e209d4122871f0762130a133c305001a122479c832b0b6a184a127ccd1034a15cc4108118847b06c402780c50d960034004844305de0b9466a8cd909123ce41e580d319a1070e0d8804f018a04ec00181bf0d963ba446f8ad30232132400481bb159a33a20dfc0c50759000e0d8804f018a000400180290232334c7428a8d0b6a33a40ddc47905e63af20d0c26d130501962ad806519ca11dc09fcb1b19cd01962ad8ce7163611e40328ce8817b031466f8ad508ea123a032c3cd19b6019435c40b78912003417d8396815b02f40a983ac80bb11e402e4035801a0b7c173803480bb069402780c50ab6186439e8494806b0e5c66c400d99c2003423b8890801b3384062803519aa068405680b719a20174648800d027e336c0e281c10392333406c8ce50ab204f40dd8ce3099623bc08d82f10dfa0edc71584fc837701742188c90827f02dc3894099827e338a006cce1018a00d466a806b0132333c0df81c10386333466d8ce5001a132c5ac405d816e334467080c5006a335402e806b0002002466781bf0382333466d813b18361b8a02ecce1018a02b401a8cd50342339c13a832905de336c0e281c100ba333466780db80be1b2c46f86a4816f3384062803519aa068405b81b9037632446668c7719b5031606080c5012502b62d2803519aa02b40558ce70b4e036a0dbc4571bbd036e30a8ce880f709d4673405d83760714668813b199900d602e803519a2031c0dc80dd192100d601a807b047902fe34f863280f7054402ec07b11be017466d87130372033c0db409399a2031c648405d80f6237c02e8035034207140e08ccd01b2024c08d8ce90dc212fa03dc0350d9602fc03d8c90817f339c01a80db017e336414586db19a502fe05f8a2680bb00d41278c9100ba0a2c66c8ce7017e099c3658a2684cf093c01a805d19220a2c66c835104d101761278c9106a2036c669802900ba1b2c46f826719b60d4446f8713036f06e40db8ccd06c2333a134c8df1642099e0dd81c5038233442ce8ccc84bf031c593424f806a01ee063825f19a100d62e7807b018e334406d80ad006a24f208ac141192101ee6668c91022a01ec6664115828233440dd8cdb037a339408a896b04d1045666881bb19b606dc66780db03fa335c13383950f4d01ee64880db017a04ec03d8ce912d607dc669802900ae1b2c46f88e50342070437080d9023501ee648813b017a036c0d0853b00f604540008003005211ac66982e705da239466c86f119ad045609d80db00f602f40d0811500ae00245494115849e013406d81a1017a01ec2d08e81199e0bcc0e08cda81b702ac4a58115130a036a08ac94b022a111c6664115949604544a54a4b84c602ac12d81f701b504565258257022a339c13f8a87850a3362525c0ab1646036e06d8cd29297339c1448c908b9f07140dc85ce912333940e48890927b09fc5924891837a173e4728cd0849f054466881b901bb0504666409384c603740dd8cd1012604ec11ec25f1921037666d823d01b9056e36588df0ae5037664881411922336c17988e519a206dc0de8ccf19ca11fc0ad802919a60a2c06e80bf19b1056e0db80d904c62afc2b940938382333c035825f1922024c0ad824f0b9d097e1478b2482b70724672847f0382333c06c81a10156324405e815b0127024c673407b86a20294055825b13c2097c0fb8cd719a601b4176874b049e01ec648474b86aa336a2cec59d199d173e0fb8cd2898b0f3466c40dd81ba01ac0d0835508d5024e05680a50156324404982ed05e60b9c66b8cdb19b207f45d881c5038207246688ccd199e0364672813b0de2334c014828100ae168436586d306a2237c1d08261098a16942658ce3085a2a1c57f85ce8de323141dd82b082b701ac4a5815b099600ac671842d19b91a1e058891106060be466b8cd50d0e3362261c2f104ea11cc243848119ca338466f80c109862c2a127c1bb039233444488ce480f7093c03d46e18b6a132400f85d3891210aa28dc2ed19d20b8466c85b5023d09fe068828f05ee09740338ce7007600f428d803d00762a1c6698ccd018e3344147813d04fe1eca223c0c707af3344199c36311c90aee1b18b2084cb1864673415f818e2c1206dc27f19cd033e1aa8ccc818f031c1318ce701b609fc66940c7816e)))) (q (q (ReplayFast.packedGroup 6 0x289c30f828707da1b4c36483a1063a0af433f85970ba9019600e80950856037467284d3005e017464881430992333401680d712621aea02ec01d012a10ac06e8ce509a6338c264802f199a00b406b80c70132334467381a500ba046c67486fd016e0ec40328cd881bb031400e80950856129c264802f199a013c01680d70a6206cc23b80dd1922031c218809919a2339c67184e50ade23bc39e843b0aae19c403485c10f09037600e8095085613240178ccd005a035c06e811b024223ba06ec02f01b902560028351005e333400d80af04c202461ab8cd4800b00bc666804f005a035c0028473090e12042448ce519be338467481b300de03143758ee50762132c671842d19ba339c30c89bc800b00bc0488ddb0da20454648800519aa025466c80e5028610b41948cdc81cb2d5c5138ce6812b006c00680e505ee06b479c4005822a32440488ddb0da21bec727802d01f2001466c809501c9045604886fd0762031c2188cd119c2338c0328cd901ca02dc0ff4005805a01ec002805a81f309b40d08005800a090a048c02f199a00740068ba517460aa466d81150122027c0d981a5035603946728cd1199e336406380e9192203e466a826d023a10ac12486df12aa0aae1b48ce8823b00bc66680d70992134c0a1811c8493039466c802d003a00345d28ba30856169436f824919d21c7c30e83b10e2103e6048830301f104560178ccd01ae046404c8114855300bc666802d01ae00740d883110232132421585a5013232440a1813b085a334466e8ce119ce1c8401580c501ca09d466c8cd50c3e0a1c2da8993062e1da412a876e84eb09d415284388133031c218809919a103960178ccd009e00b406b801d05520bdc17c82f519aa336c66b81b100da03942478ebc855300bc666802d01ae003405883970166034c6488cd10276069408c846b0243376c000897e81f30034058802f199a035c00e801b174a2e8c0d981a5035633946688ccf018e1524648859d04ba10ac13184c909a6050c49d805e814701b40178ccd005a035c00d800d0362028c66c812119aa0bdc07c8f39072e034c6488cd10276033c23581ad8a76130c67440cf805e033a090c0f9005e33341ae81ed014633640d8806d009e00b406b801d001a03943928ebd055a180467482fb016e02c464880d319a2339c09d87130ed5028e0178ccd036201b4027802d01ae007456e8cdf014633541ae80f901ca3af423a8ce08147028c07cc4870912173a051cba3174a028c66780e90b3a2b7466f806d003a006c2158307099211f407c8ce906a212fa07cc02f199a00b406b83110dea376c76786d1079a33440638c9101f20ab41558005061e016a07cc6010eb633a2072ce851dde0484321831a81471aec06b802f199a06c4072816b005a01b40ac80f919aa0d740518ce503da013c00e81ad08561324772862d087e1b620d6c5a5055233a42d9824a82b3121c2408ce50a2e337a07cc06d005a00bc66681b1009e056415a80f91bb628941d2801d003606b467483070b4a2b746738cdf0c36176c3024307805e33340d8802d01ae007421584c906aa3b920d6c3050b6a06b215ac02f003a11cc15a85b50df210aa072c02f199a06c4036804f005a1c0c3828e8501f2039466a8307060a0ad2194c6e919cd0c1e239802f199a007400d81ad0b6a0ad629d8ce8835b09842158351099218b2072c7070e521c0c77781ed06ba14541878242805f00b406b801d01ca333c035802f035a0ad467482fb060e0c041828cd919b6335c66a8b57072a014419486e319ca17fc66f863108f61b12194c2b519d2039c5d28ba30dbd0ad601782b519b20be417a82f719b6335c66a83290e2e0edc2d2835306350ede01782b519b2039417c8cdb015e00742158de30c1d0ca60728ccf005e0ad466c82f919b60bd466b839505ee33540f680af005a007476782ad0bb6204a15ac02f056a335417fc30316410ad636081ad005e0394667806b005a0ad4672847f0c262d5c3988cd705fe2fec66d42b58a762d5c0d682b519b60ca464880c704950ca60d680e5199e01ac016802f015e0074271842b0b4a0ca215acb57056a339a0d6c02f015e029c0728ccf035e06b46728cdb0d7233a400683698d0e339a017c02f06d2341466f43698d4e33a423e800d005e02c4059861119b60da466a805101ca333c035802d01ae0edc0928de3078e33941c881af0d8a18c21dbc6a719d211f41db800d005e02c4059861119b60da466a80e5199e00b406b801d0856169422484468d4f00bc3088cdb01ce2e945d186df0e111126028806b035e10e407c83510e0a0f1c1c88630876f00bc1b48cd50e26339a017c36919aa123c2248cd708e601440728ccf00d600b424384810912339466f8ce9035e145c37b85db0dd61b2c01783b6889303946678449035e0f52224c48101ca333c035802d08e60da466a805101f21c1406b801b19be0ae41c8863107ab121c67243b788e611241ea8cdd085e10b46488ce7076e09d402f461181ca333c06b801b0752184437087050de2122c24286a719c91bc630880e7174a2e8c36f86f09027115466f4713801a09bc13a8cd9072e3242378c6150c211a9e66f8631072a1a9a371c4e30ba51b86308848f01ca333c0d6836919aa014403580e7005a2e945d180f90db63394670847519be138c36f89cc8db7) (ReplayFast.packedGroup 6 0x3332016c069006a32440068051199a06cc0d28ce519a200b401a8c91018633540348051199a06c466d800d1222335c02786cb1caa1b72028c05102370014006812a809f00d4648804f018633541368b5700bd01460288cdb00d2003402e8ccd0366339435c82aa80bb338402e80c319aa013c01a8c9109b2138c6718ce50aaa02543a0813e80a301a40d881b500a101a608f8cd700ba013c0618cd505c600d4648826d16ae0134006811b1d7a01bc66f848101620c0467480690b4a0a92034c0c319aa184c034411f80ba013c0618cd505c600d46488b57009a01b475e811b806a324402780c319aa09b46708ee9018a33742168094818b00ac58e4065834a334202ecce10db6339402780c319aa0b8c5ab8035192209b4063806500ba336c23c86b919d1019606284d319c200d4648809f009e030c66a847519be01944e640c7800a003409584e3018b1b6c67240c381860bfc02740c399c2013c184800d19ce030c058404f99b2013c67340ad8056150202acb5519a1013e01a8c91009e1694056804f001a169c02a8ce8809f00d46488289018a33a401a8c91001a046c66a82f1018e02c424782f919b6013c66681b106ba14ec13a411b823600342118f38823700d4648811b015b33540568ce0823b385c12e411b818a33a400680c707b202c466b848f05f22fa466d8e550d9600d4648805f00b600ac0278cdd01bb10b40a140c785e200d4648848f090e12046708ce519be18645858269035e06d40f68ccf19b6335c1cf82b103d2334a062c00d00a902f666e8cd3016f07dc16a4035806a33a405b825e80a32d24666403580a2339c00280350b4a169c66a8a9519ae338406284790c3202f4669803b03ee00841e983db07c6337439f8cde817b339c01a85a719aa169402880bd014e2cac12e40bd99ce014401a85a519c2186423c80c50b4e335454a8cd705da031c668800d085e10c466e8ce30ab6125405e874309021b2479c8cd904f60af418e4035806a108c01a8ce719c218640638cd1090e33942ac80dd16ca10c42b740dd8bea00d46738ce10c32037408e80c719a2121c67285590236047c2f585e713222d7410582ca823f17d431486b107162d9a08ec0c719a2121c6728ce10ab2014421189271232046e62c80e58d6a29da06ec03519c2339c30c85f500a20c2418b80dd0846249a06ec30919c202bc673826f19aa030e21180dc806b339c01a8a87006a00340688f391602335201ac00d006a33540af8cd901a23ce201ac0c719a2046c67280c319b6131408d8ce5018e33440d4847f006a003406883d901ca335a061c47f19ce031c668800d0186336417c83968237339c01a80c719a2046c04f81a70346336c6678aff0881046e12f8035001a03441ec839719ae0be466d8be90e2e3b3c0f683af055a1804072c48f0e610146247815f19b20a3c66a805105e20392028c15f19b20144072c0b719d10146673800d02be3364072839708e60a3c66a80510522334c13180c719a2169c5e18eef02363af40d483d4823701bc2408cde81cb057c66c828f19aa098c67380c719a20b7c17d82f905ea33a466d8cd70b4e069c29d873081bb336430f8b57091212046748cdf01ba07dc0fe8cd319ae09ec0f540dd8902337c2438ce5091233a45ab800504c2097413180e501ba1112072c1b3036a137206ec04d00de0b9c2398a231326255c01180cf87b60082056c05319ca11dc0628a8d19a600a40568489090233a466f8ce70502186402d85410daa33741d884950aaa0baa029c487015a033c6718487009a003466c80dd0856138c666814301ca3ba408d80b100a6339a08dc0c506060bf41828cdb19ae33a40d8806d03750376062801f07a60f6c1f18cdd19be11d406e8263152a174466b8ce90c3a1cfa06ec3db19ba00ac1f18cdf0a82035e30f8ce6819f121c21684d319ba27340158cdf19ce02b466c82870c3e1502056c00d1e72028e0698cd102a22a34669802901a6334467080b3000a028c60f8da504c6099c66b805719d2047c36a8265199a0ec421d86cd19c9028e67380d319a2028c1998ccc814702cc5468cd30502017c36588df01a633441a8811f06c2335c66783cb152a07f466d83251149014e66c828700a6139c0538005174a2e8c30683c919b60d943bf8299049a0b5421a4099805202cc056805b19a209e40698cd8812b09b41718b57000a00347748eef00be03e40a18351025101961368b570261017666681b10d9d013e002800d0d4a04aa017c2f704b60d8c666825d0cee16940028ba5174625ac1f28ce919ce09fc29d8aff192200840a0828919c2008c06281bf0da61b541d083b10b5612446718457085a33746de8ad4805b050c2b281e2800b001401680cf19b500b60178ccd009e02545d18ba500ba026466a8091199e06ac016806b091e3d6c737806504a616dc2d8800506a2035c00e8015003600341de839118d205ac0ac8add0aa213f2048c0e90b390196002802f199a0244002835100363cc44f0825b19b2335c1818b5700ca336a04cc02f199a0d5c002409599c211d435d40658756028a02ecce1003a025421584a7000a0d440178ccd005a2e945d180dd19ca134c270805d1922050c03281a5036206ac6688cdb199e285466c8653116615dc04c8cd6822b00ac0628541092206dc66f40999922338c0628ce7086a)) (q (ReplayFast.packedGroup 6 0x3f43ae40358cb61a82017c405145d00b6324864b0e6d00ae34c84c0805317c424140238ac61aa2006c64906d9002e09b814502ae304a004c3b31061001656e8468800719dc1b7400180163334001874b00060d440268cd50056002c666803519220024668813b000200b40598005001a008c4628cd30052146c02b8cd70d96237c02780d9049d008e01a800901aa00b2001c00b199a00d4648800919a204ec000802d01660014006800319b20b841728cd719b6339c513804f0d96168c6674003809a3354000800b199a00b40018cdb0046335c28d8cd303ee0a2c01740238006336c0268cd50056002c666803519220024668813b005a02cc002800d03fa013c66785a1004600a4669828b059a262a001c02d19c2013466a802b0016333401a8c910012334409d80010142027405982f3000633a402b86cb047a2f62027c39f02f50136000802d014e003417782e919b6335c0268ac1199d01360058ccd005a00ac01a8c910012334409d80b301b500ae01a894a8013000401680351922034c66c82e305ca335466d802b04f20024669402b805a034c66c800105ca336c1708cd705ce33a41718cd5013a002c666802d016602a401a8c91000a2e945d185b51b5e0d942eb8141099208445a886ca8003000404f800b199a00b40598035192233845a28035192211dc23c8ce519d216d4029400983ee098c01a8c91050600bc66c4001806a3244027805119aa0004131828304fa336466981f7005d00060058ccd006a32440a0800b199a0004032800100a233540168955001633340d98ce50356333c01a8c91174a2e8c02985490b390006027805119aa000401680b3006a32440268e81004600ac014806919b900060058ccd005a02cc053803519220034036806b012e00040048cd7199e015c1cf86cb11be31d408c405180163334580805119a607a402a86cb1caa0d5c121405580a2334c01a8c9100522c0402d4051806a32440058ccd0282015466c8b01009e0174028805f0d961b5472a83b1005a002c66681a519a225540d98ce50356333c58080a9006a32440028ba5174615240378cdd01ae0452037c04907b600840f38dd9048a13842d2868280bf00b40598035161101465808051005901760058ccd005a02cc01a8c9100da01ac04b8cd7199e06143b540558016333401680b3006a32440698cd1034a01da028c0b3006a3244026870e809f002c666802d016600d46488cdb0362014466c80d319a204ec0278cd500f62f72027c00b199a00d4648802d00a233640698cd10276013c66d80b3118a334c01480550a7e015c004815a80ab00d464888c519a600a4016800b199a034c668813b19c206c4059804d04c6278466b88b11dd206fa028c04f006a3244028827904da017466981f719a9014601680b3006a3244026800b199a336c0d880511d7a3bbc22186cb00aa33541ae80f880ab013c0058ccd19b606c401a8c91009a00b4059805108861b2c02a8cdd00be008c014806999a607dc00280ce80bf002c6668cdb036200d4648804d005a02cc028873880ab00d4648802b00a901460278cdb0016333401a8c91000a01b403780010012335c66f805119a607e44cd8cdd00ba015436588df028215ca02ec02d014e00d4648826304da096c66a4055805a02cc01a8c91000a0034062805712aa0152028ccdb006a32440058ccd028200d46488009001633340d8802d01660d54034404f99b6013c66a805100ba3374002806d19ae07f40378cdf005a266c669800906a2002c66681b1016600d4648805f19b20374034405b805a02cc02d406982320d344fc405f8016333401680351922034c0518cd104aa04ec13e876280bb0144004800106a2002c66681b1005a02cc01a8c9100ba33640698cd102762a4c1d6405d80a200240058ccd036200b402e8955049501761a8800b199a00d4648805d11be050408c405d806a3244365828301890146670800b199a06c401a8c9106a201447568cd880a300b401a8c91001633341a880d30146334412a81c2809f002c11f836a801700b401a8c9100a2034c6688151009e3954016805102362e945d1805f06a219e40348cd500ba098c19281f119ae002c1788ce91be2137c329400b80d233540278e5500be0d4402e826303e2335c0168051012a046c33c80c701a63344059803519220134121800b08860db40d1809280bb01a466a8035192209c40348cd500be0d440278e55005a01440698cd119c202cc01a8c91009a01743b181f11dd2335c04a809919b6069c51d81bb0b4a1cac6744099823600b402880d319a20e7c7078197066a141c434409580d233540278e5500be0d440f88cd7005a01441588cd3180e38b466d406980be00b402880d307ad017e00680050251013e016805101a6334408d80b3006a3244002800d174a2e8c365805f19aa028c33a806919c6134470b80951e622d540274095805a01440698cd100be0ccc66a4069823600b401a8c9100a2017c66a80a30cea1b2c0698cd1016600145d28ba302a602647c780bc80bf1b2c01a8c9104e20176016805101a6334405980351922054402f40518236138c67284d919c600d46488cd900a2335404a874119c211dc2aa813e80a333640068005057604a2027c26300bd00b6002800d00d200b42438ce5036633340958069005a121c67281b300ba) (q (ReplayFast.packedGroup 6 0xca4675819702e60e343c94329860633aa192c38104aa14dc277838d064a0ca4199819702e61e52199cc5b0f1d0ca618187e0864317a420289a6860f071442383c280070c1c00185c70b7a0c82183c425000616f42e38321060e000c2e385cb06390c1e1c6838104aa19dc00185c7060e1faa192c67706350c861c6885c863b0e343dc400385ea1704579842500060bd217ec1010041000e00182fc8633126449b42f789322d4a0a7c4f309d6209a001c003071a20d2001c2f706321734487814f121e14f40018c8d1c0a0e8c1d788e0863714f41b683a91c090c6618889fa858f0604163430786da0c1c1b8431184aa19dc1b88e9f060f0714182c12b05ff037c70742f785ee0bf417a42f785fe0c1417b42ff8b9a0bfc182c9fb060719dc707827103ea0954342836d06e2109c3b04301870227a217fc38d0f650bf62e08af2832f07d44a0865b0d1a19dc12a8371032e07861f2895282e7107c12a867712820db41b88e2d02e607140f08e65154e0a4c78184310f120be606f817e85ef0e2c49142f5871a215a179c66d0ec90bc634f82a285df131c70782ed81c20432175cda702310ba61da88da85cf1ad42f4880e836f13fc0db42e58d6a149c2ba42e385b6131a0cfc49f12c1035614f829d0946128411582190041034e069814101aa2f9422c845f192906760cf819c85c333240a08d3483331fdc0cc42df849a0082158c5f105610b6e0ba80a1059b027414e408d819a0232160c07519e50af65f38078857715ec55442b58be2021416d42b192ea188a156c0e11c1d067e40a819e82330ffc08c42ab820617ca154c0df02550a9e335812a81ab035464942a59952054468f428f828204f4659428d810a17c416e428791d21dea141c5250ad90a062928ab684ff17b4208852b17dd09f6205850f1bee1a5c34c88888437086c310427b8c92192c287873684f3365c6c585db1ae109d62c281f7069109c600e826f9c1e1a140fa4209841222ba117cc87045e27c2136c3cb1a8d09a61878319135108e62f58c3c8467142c29282d080af017c02b421189ea23f2098c13100760a3403380a7164610bc0fb82111c1e109412d4211807608e42c082328123107c048802081a72e4c069821119d904c601d828d00ce029c59185b50261084622f8d30826304c401d828d00ce029c591867700b210bc56881f70b62107c119836f0782084470741e58be20792133c733152a091a132c4eb09ea2402130c38b0f15097e4978315116d096e06f89c10255094e7a18e0e849f0f3c6be41bd8aea06f42b6424b89763732124c3811ef50916432837f1425090e6d48b6d167e13a458c423d98e62da2088c4eb022108be29e89e6843711642ef42118072296a0ffc9a9189e268a0fec1fd03fe200c27587f483ff13b427c8a5283fb1fcc51c84f3148d07e63298e0f01c60b520f8c6b50a4e18cc23680cd03d907062f781c104362e6a0f6c46d1f36119a0f5c4a30215020e251808283d319946e741e782ba3c620f1c54510d9070e1e182f90c5d07060e08340836b30640da41c18e5a08bc19e41bf82ba0e6a0ddc3af0a3103de33c83f10eb101a6034882301ee1f820dbc49f0e3103c60db869d01e603c44f141b7905e1e7c07b87ec836b270c1bf880c83671f0c50141b196da13dc58c41af8eee06bc1c6887c835f0dfc3bb41ad835a1ee41bf88c6835b0df41c487ea8107020c08541ab835623041bf87b283570e241be87e4835327ec0d3c85906fe281a094c665025101f62c6807c80f3163403c40fb9cc203ea0d2c5010ead027e0ca809e8347127c52a403389122b745078010800f122c56e801100660bec00381c9072d06862f58320832f00542d44185855e0b020b5c0451c11056e293876c82b31ad474b415382a627fc7be8159142205ac33f818502b505ae0b581591422054c4ff84fb0fd106160a9818513fd061e3308c0082d705645d48a1082b305640b5418583aa1fa20bdc5ed0822100c5e986510b0a293c2098dbe82d71a244f5415f8d0610d20adc1530abe27fa0acc15b0a1e05644ef415b8fd20de44b789b682b3054c4ff87e903aa38e20a9cc9f02f228420a1c3c90c4504fe1118a508277149438d40978cb2025a09bc13716fe17f45c041378bf217ec5be4131851a2742094c57d0bfa16b2090c0750595047e2f5822308c60a9c726411d880e2f4a08dca710c65046629582a2822b0dbc1b88303023903e60e083c481eb073c0c340dd8a1a0d3a06dc55518f5036612b837080db01b42c58df3002e042a06bc7c5024a266206accc308b63302069cb931a59033e00b801b0219032e0538e76818f117c22e8d84818b21e406280f301ee1f9a062c82901e22772061c45508d102f61508f6e81670fcc25840a381c633ba050c0e102e9027e0658089807e022204ec01b002a08da04cc5e90d6a36ca04bc6b50e4d02565a58b4c8127251c76a872d1736313203dc3f30b2501de0fa875904560494010406f8c6e12ba036c01d0032042a035c0f301ea21d2034c069111a03c44eb406981e603d4439405f97ee017c27c84fb15d901963a9889480bf2fdc5978bf709ee2bda02ecb1f0a6e2d0a02dca2d168d015e02b8853105e13a441e405780ae1c34412405789ea310a02ac0551a3a0504658405582a204f46534053870a1faa028c0ab04b9013e505886e809b) (ReplayFast.packedGroup 6 0x19e406542ff800603a455985e7067a103c1a480478bce0bfc023430d97361cb41a041d7824a04520e4c25d0ba23bca0a5c0650b8a07240a584fb0f55072627a878682ff0724186400d8b0a097400640cd9d820334408414b9606171447a40e98006179c5d0846307fa2acc312867d000600142f38ba108c62acc1fe8db9141210bc7968043084a144c02b81df0b0219dc32b81ef1f2e064407380e9182e05fc13040c38d1e075c40440878cee182412c85b8800b101c2f38c9714a2001420a8c7d023a160c04385e708d2030c23884850d322692002c11d0b06101c5288c970bce0014118822d0296021e043817b95ba2b920a5c4690186052c69f4087810e3b344084005823a19243268651080e325c32b811502f60d5421a835f00090d5626c851282f7179c13f817b06a7037c0858045067a0d2420b872c85ff0bfc39642c183ea077c1b58a8d0879011e3248046820f36e42c1812e81970494023c37106de09d439940079be60642001c007008e0e540014047800e011c2de800311020d92001c0070582041c02380030a4a1ad4140850b037a35a47368281062e032c30a43079c7a20d20a7c14f14be2bba003c38d000d09c628e88fb0ad9001e00389fb104e19fc28f8a99108109463cb881700ea1f32003c0470b7a001c12881f5040a0d4c1c68819152e216a128c047073d046e1d58af109e620a2003c003008e041c16083a1023614a435a8303187617a417d839f0cb609c40fa8be10ac20a2c0038354823714a435a85050a3a1a542b681bd0a86046c1838e6d0d22094418b83910e12166a1d0c5bd00060b04083831b008e0e841a985bd03e20e941d5c4f909d620da1d2c38d103238dc41b43a18b7a011c1a982c10a0a011c2de80030582065c33f838d10320fcc3778842873f16f41b241f18d6a0c0c2f48def03e10e6e27d84ef106d0e466f9854c85830b044c4839105820e54160839b0d460e3441a8e150f2d0e6e1c882c1020e0e04650839783ea383c1128215020226621cac381110232821c8c2c113120b041f74373909613d441342c18b7a011c1b485bd020e011c1b9867f05810d5e1fd852285830e341ab85010d7a20641c087e703ea250444082250f9e077c3cc808f03a60b021b9c38d10520e043f38c8310850da61c6884c86cb0e0476e43578dfe20da1a9c38d10510d1674786aa820f011c08380470b7a172c19fc38d0f69041e1c68106864b13d447c42cd803e006411b417381123452083c7b30b8a215206cc8c3070e1ed206aced7168102261fa8387045d011e0018173008e0c9406a8365059a19dc08481011292041c06c8add07d6022206cc677008e0c941b281090202252406a8659014a38b43468ef5069a0a9c06c40898cb2022403384350972194c7a38025069d0b3633b81090202252432c83fb080a12ec17e8efd0ca63bfc12b86910d1e38b4319806703ad0afe0098de681ab011c32c8677059a0cfc06a84b90ca62b7400840d5808e000c06a8add07d5035633b8047064a0cfc166850102e6000c32c842308a2004432984b5096e035415f8317159a327215fc677008e1964228801102e60afc1a9433f864a011c2c4858706c10b360238425059a0c940b98677068a042419f84bb1b4e10d412b825b06e50cfe32c8e190ca6108c19f43458cee011c1928425059a1964017842308a20044329834506d2369a1a2c40d086a00ec14e42cd864a011c0b98677000616242d8834508460d5c1b9869f0d320b34319436984ae29621b2ce0f06490d8617e8e0e869f075c07d434d8cb2369c46e42db87522e2a0d0c41f09521672030c8f309de23d2023c423069a19f42128513000605cc192806104b2095c2d882db159a000c33b81731e8e0c5c20f80470cb6068401083338322383a023c65b065a011c010823703220a7216dcacd0b6219dc18b841f0cb61a3432982db06660d9216dc3a301d212a2030c0030cee0b6c3048c9d00c238b436b41a1802e0682030c425064a0b6c32d85af0cee1a3417940478cb6005c00a8061008e10d216dc0030cee0c940b98425069a16e418b82db06e20b362c482cd057e048c0d08948859b04ac00780df05990b6e33b85b90ca20c5c32d835707760ccc00782db1359011e16a8046826b36846658d371a2e04d41fa41a184560a7401f81a080930124023c04705390d360b98425069e2b341b08003069e182433b834d10560db21b0c173084a0d3c566836086cb383c0c88afa86c700644a8436180060d3c19286b50c0e1824447867706bb383c62f8afa869b1094192867706ae0eec1a6435786e61fdc1d143558ae2389c61c836a869f000c0b98c630bd60c941a78e0f0c8a07d21a9c2a706dd0d3e0018c630cee05cc21283170bd60afc192834d860a0dc21a2c6510b0e0d1417ec10905f90cce1dd800f00250c960b98ab286071ad421442e58556383a05fc0bf0ad9065e35a85e902b2046c1724173884a000c0b9819708460e04192830306530ca43ee84f313a90ca627584f90fbd0c961c0800302e6065c12a84230606148433b838d000619f43f287df0932387c3ed836d07520b9a18dc32704710c1e29487230e9d0c0e35a813b01360a020cbc2550cee065c1b8830706d905ce1928173071a20ca0b9c67f07020c94181867704aa3de40cb831b02e62262181c3031ef10c9633f8381064a))))) (q (q (q (ReplayFast.packedGroup 6 0x41e18581f481d3000c07486e481e7000c15740eb83ea383c04e8af881d3172c26b40d98006232c2e58a1e819b197c1a240cb8006253c2e588aa818b000c51f85cb119d030e0018a690b96235a060c37b11a902c61bd89da815319640cf40a7800605f2045c37b0115024635a8c3a81170e343fd4053800603ba023c2fb052d010e2008f50805b0644086400b80ca170401640058816142c3a38f7f011d000e1c680470006002c1c080050b82010a002c003000a002c1c0871d0fd5011e005800500063d3c2448a0f1d3e002a021c71d0fcd00b634d8b0709f620b2013c229042e0082005c0030016009c02187550816142c047802d086a04c412d83708087149455a8002804f00140218027000a0244021cab30006010c3488f97084a107c3a44043800a000c5598be304620874186842501161734023858106820ff42178c971412014c312804308a6029c008884501f5029e10e85810cee195c0fc408b800600145598be3084a16041a083fd192e0fb4504808b040a0a141c786250fa62074090879c8117244c47e80470ddd01a656e815a808f011c47984f30f55011e27584f9008d014e1f68053085a07ba029c0030b0219dc32b88dd0322039c4fa87ab0dde1eba013c5cd0b8a0e3c42e400b801601a4013800300a600ec098822d0182019c05480a5014e1c04215801d0b360afc716406983ea009e002800b004e022a029c0050016000c02984e700d2102c21a408f86720cf432882f080d301a404785c1064a2462047c211123901a62e685c516ca13d458840539566000c02980050016102c047822d016201a44408205018617342e28285114226840908ae2818700140058091871a0242058c501034a38840808106811f0ce414e85830b0a0bf2034cf5104fe0036324864d0ca2195c08a80df025602ac0e2800c80a7001402980691566023c001822d065e0762048c7b50b821ee2047c005001601a40018ab30462087411680530cfa0304058851307fa101c5cd8625011e030c1b583a90a3e02442e087b511f22dec48240c38016077c16040b181620306118821d0cf20dc409281070d220c32058c5130869024648e8f2b1211022e04585c101b1022e46383870f7101865cd833c80a7002c03481f70e66000c33e8061001601a40fb825d015e1ccc33e84351572014a034c1f51565018612e8b9b015e20fc029c51302bd009e2e6838f00a5002e0018005001625b43488581084a19dc32b842300c2009c2dc40618016000c2058581067225b43488257069a08c45594047907617343d6400b808e10bc33e8003000a109428980610b0219dc32b81ef00160bca013c6771192283c1538970801719dc00185810cae011c20783fd04ae0014212867d0a2601840f780210322383c0018005084a19f42898acd0cee160432b8047081e0ff412b806103de237401080e70a8e064409a809106a2009c0058e7880c336a42e6804d84ca0182023c003000a10942c086770cfa0ce428984350076019c09888cd0b71009e2a3800b02e60fd46a08d33198e367401380c1070a1682002c0030bce001439a804703820054034804d045a1b0c3ae4069800a011c18d8ab2808f000c061871d000600142f380c3012630f435a8e29008e179c39a80b1002a30f41958c630bea1ad432b863f090a056c2b3808b099a19f43ed810f035e01a40008075028e2f5c29e844a81631ad42f38505094e04943e285430c7d011e19585e7012619dc2118255008e02c2061c0030bce030c0028c63187a1ad4714872b0659030e00185e7000a30f435a8e29065a37e45598657174219dc231858107fa36e421287510ae21a4c1994089893e13fc0f1404782460dc2002c0030bce011c76a8093002a00142058da7011203fc5274089800600144bd86490bce011c205854b18fa3bdc04980151daa369c796801d01120d4c09287f702460a7c34c8c330186070c1b64089800600144bd864908163bdc2f380470126005476a8da71e5a00741b7808906e2030e1458354811314040bf84e4800b000c0238005064e0c5c244811e800b011c00185e71daa024c00e80c505ca032c00185e7008e024c00e867d000a151c22980c30a26015c00a80890fb6366c6ce845b1a02032415640cb818a000c023867d000a004c33c85e7012604941b88759002a03dc71380cb1c5a009404589a50d32066a062c0c3008e19f400180050bce031463e83270446033416e40c58cfe000c023871d0cfa031400185e7008e024c002867d0a26005404781df01d20be40d740e98cfa144c0d780e907da0e0429084b3159203cc3ef40e98bce0d0477b84350c9221fa062c003008e1c7400185e7008e024c092810f0cfa030c25380eb019605c433c875906e20ea424985f51ce60c5c2108f3880d303143cd8b8300d1032e3ac80f71cf5030e00185e7008e19f40028657174219dc2c0842304aa1094217844d01860bca023c00301d2032c4bd840b15663bdc118804685830be41a440cb80062acc2f382ff04620874186801d0c4a032a156c08b029702a40af40cb80062acc2f382ff04620874186822d01960ab426340cb9566000c17f822d046219f4002808f01d2077c06585130bce0874186801d02960d2417c82c102d20d562e9831685f31fdc17c4349871a1e2c2e287988197000c2f38ab305fe08c410e830d01d2) (ReplayFast.packedGroup 6 0x2a3c06a84f1022d03862ca80d501c103d626b89330481038635686670cd21994526406580161a240fa8225043e05d41a58e0f05da131c1df84e703be271c1d0843102a1002e0fa8225043e05d417781f5043e0d540ab81f5077e002c113817503be0e54182829105ba0cf4070843d00ca0c9418b85f5143103861df800b03be05d40fa821f072a0894182829105ba3c0c219831706a6383c076810d05ce0384029834908aa03d21a4c48501eb11a407a8348860b0b740a8415783ea087c1aa81f5077e077c0ba815705ba10940278057052210f20abc175084a144a005c00b03ea08940ba8387043e0e3a060c30510a5002e0fa821f06aa07d41df817503be055c14880c108620b741ca833d087a002c1928c4f036103060fa8291077e077c0ba8431084a015c21e40a581560294060415783be05d41df82dd02ae05421d2c80b1e56201a1d0c3b30376119418c8e1314790e7e547831906f229121cac38d04d505d60fa8215044a05d40fccda703f1045626b811504d50b8e1df833d09ae1dec120417583ea087c707810102ea0b8a1c7c0ab01f10b8e0fa8225042a369c0fa821f071e383c10a8397020204b41df81df05fa0fec15185470d323704029835504d6158c1718d4f1b1e13c44e5438f9c1e04040fa821f071e05d607c80ab02e90e3e280850f00a609ac195c56306550b8e2a38b2f0ac60b8c69343879c1e0bb444343859002313c3fe43739b0e35b42ed8d9082af014c135414182ae34940a08cbc82af05140ab8ca286ab014c40688030676014c00487d5101a0e6443140f581ea286c1aa40f5950603d45674355944233ea1a9cd23027a352a1a8c33d01aa349c09e8d4e82a30d440a8813d19450d4668c814119590d3642c837b0ff5029605580a5066105d60ba888686930e341bc8882867b34a409e8d508673218c424880d10b2207c56c87d486673ad425740238e9a008a196cb850b32303c3bd83f3161d035606a805a847b08f4008432b831e1ab20dfc79f1092200c0df880c847b182c35f82910271045e5328851047a2cb408b8d38864b217c58984f716cd06c60d888648647212c2dd884c81ab035402e85bb0e5d035602e85bb01a90ba63df87c10f960ba43e4431f94fa28c456d8b9712c50c36186899c8623298454d8b5f1722263a186ca6b16ea2e5c55142d78cb600b416e82d6826704cc707430b95aa2b5c687400d8b020032182cf2b10790bfe2a88c58817729b459a80bb169d0b861708157028a32a217cc3dd06c10bc641e853d10910a9679587b0851f0a3c15242e7803a0064086405b945a016a171c853022e299a02dcb2d0a7a016a16ec1f51c1e01146e242d78b620dc2168c85b14de045c59b42c7858613a46278b368587313c58742c196d23cac59d407b8af201ea0b0c5250e321ad44dd81bd181105760ae8160852f198c277868082e305c44ea84ef13b1067e1d38dd5014105f6119819f04320a72029c29700a619f40be871d0309014e1bd838d00a61fea15fc53102b1014e0be805312f90ae63ee84f50fc503fe08280ff0e5900a63af87d100510ad65228a41031a285a156cb7517da2dba003c00702190a9e35a81070a0a14740de81dc852f0dec4a14293844e2942146c5e70a95096e32d84cc8497399c12d419d87be092a021c583008505de75f8037802a05dc349868d006e00e40ce427f8d6a29e208dc11b1485099631281f484bb370c3cb81d51139096e6238874845b1ad46e34229845213ac27c8806845320142798a8484230ad4146831f057107e60cf87468137149435a850b050215b46b4809a83df014c5d4417b82f629120e9c99516d229945cb8a9c814f109418880a6838b139c2ba8056814f029c029867d06f6109432f81fd0d0107061bd81fc814f07d47078215014d067e20683fb05fa369c4fb419b8cee09541b68371038a109418240a7883e0bf2045c4a105f9014e0538003055e1c7400180530b8e022a0bfc6a311c505ee58a8973172e2a22029c053000602c2088c11115ea13e441d4173862a04820b8c4f509d6279a0adc5010585051e206804505a104d60fa821905c90476193821f05ae21ec14940f38e5e0352029c05301e6250405340cd843207d2060c60d052d014e06680c10bce014c3be8603043a0c3400e862480bb017429a8b2881b32e6c5e94053823a000c02980d9188a25dc5c189aa823b0334060800314a204742c1862502f9019603285bd0185047e2f483f902f504562de824081830334053871d0181033602981148183014c001837b019a030208ac00306f60e345e041078e5639ca074c6bd139a0faa06cc37b070226d2066c00301de383c07c80ab0142221a065c2e303e903061c580c10dca2a0446b40c395d60dca029c0cd00a6220405340538006033402980a701e6211c35a81070846223c29880c31c21014e06680a700a603160fa8215083e0b92061c38d0011014e066801300a6030c768846307fa1892061c0e906f6030c06580d9018a0e6431e867f16a5033633e80cd00060e343c840cd819a03cc053800306f6041c1c688310f7e1ffc3f782e705421fc44748e50819b03cc05380cd020f07d470784c701c2107c3c440cd822a000c08383c90199045600180a701e60c8c07c8309020f0e341bd800907a2074c50e8a63129a058415082c681f307d408380f9098d)) (q (ReplayFast.packedGroup 6 0x47209dc10905d60bf208ec14f0239030e00480c31102026c057813b022a383c52b800302ae077c12e8cf7071a09420abc00303ea08145c2877b10b613ec5b1413b8a4a0a9a096cf110021026e05780c31102026c004813b000605fc143812c8277002408fc003023d030e0b68065001205b433c81f5044a081400180af0cb6030c15381338d2604ca061c1570276030a0a7c67d02c6046c11482c9029e17f415d416d8012000c0fa82050cbe1a041648b85029d055e0ab86808017107400541578c6a19842ca8af282ab162c636415180ae1a02012c025062d0506273868082230a2c31540af814e002408880af023a07d47078215020219e4001865b05fa050417c823d05a9050624f867909ce196c151869307c902be0fa8225042a081408e80090222000c6d38e0f015e139c38c817f0b2a15e4096c39b06d10446053811d0012196c0888679025a1a341c881e0825b002400181f5040a04b409dcb850b2a15e41c6885a822323a40884133800e383a088c67d029e03de08889330235038e00a80e3024a035c3ac80f7105504b6579812d05e9029609d87510149047e08f8680825b06342fd8a7512b1047e3308663071a20da08ec115001104662fd8a74822b000c5d4410d839e075444f40f996ee2b7c5b98b83169d03d624f811905fa2f6a070c6b50a16149405240c9833e0804050cc330142031605582b31ba9021604283f903c902ee2048afc815f0fec17e40ad82220fda052c1bd03ba15d202ac10903f1011e1f480208017162c26740098cb6002c004852900aa011c0fa822d098e03e4040816d015e147417f4047808e383a03cc863103e216454b882e808f01540fa8225008e029400481790cf6002c32d805304d608541df80fd00f20a4461e869110c101e60a6886080bb2c5c5408b1280ab002c02a894103ea011c113800902f2014c02e80a5110201e408d81fd17da0fda03cc079017502960058065883a09ba02ec1170766200a02ac00b04de0024023805500a605e4135813702290156029800902f209ac1df80470c1604dc00f85051282364415b805501ea05540998d5280b72b1c71e8aba808f03140054009801600244a080128013002c1378009023a002402e800b008e2204052805b1cb2167c089868909ce197433781f51c1e03b40dd820502ae019405683f3038102b671e8b3115022cca032c0650bfa38f4561406595c2259453f8b97146501761fe828c80b70f6c00580470012014c44080a5083e047c1df8065015a154c02d805d0af203241f988e90b2d032651b8969172e2b9a056cd831432302a052c00b0012014c440826b0282167c34484e705ee119202ec9a316fa2e5c539405b962e17f45894009814a0fe402380a50016007c0568043083e0024086805b01920c3202dc047014a0efc004841f021a014c09b86890086151c02d8d931b0216442c780e080b7016c627805c821b010c1df8d97021a03542a38d94821b014c344810c8013002c440805304d605043448008821b04dc24940c98bf20ab453440c798e231e2056c21f042102964a0801f07b60f9c6fd841f083a002c02381db0836063c1df82b7015a0c34188831f091a04340528435019235fc0638cfe821b09e440d8626815b0efc1f383db1bf6007c20f841d0016011c0ed841b031e220415b801d049e04340fa8205014a382c32e8e0f025a03b405681e702a20fcc0bd85bb03122b820bdcac50ef2074a0a8c15102f6388c15a40ad86e6349416085bb05a102961318431014a153c06a8d891b1a365465f8d810c3202b2127c88103ea0814196418f801622040a0800988ca0024440851f031d00262768008848308142ca41e78b2e256c2bc82c1058e2d8a023c00b04de122400f84bf03ce09042cf81130cde185421880468483014c135841d0655079e20f860a83b70f8c13741c1896612ac25641bf85f60cc20ddc6ab031f050471e846482eb093c6ab4157886e1ab2032c26b00c905461618b14828b2a945bc818d16e50436029813704d628640864141875e0ecc50b410d80a604dc6628a7280cb2a945368b7706760192072c933181502c6548839d130101965528399133d002e0ba800b128207d411282ee8017002c0bc8064806b15ac2b4803480cb0194029880d10061e7c0f3884880cb002c03280b100a609ac0c786ad022a14c42fa80e5062e31641848eb0816305d4005806503ea0efc28282dd084a014c153826b0d3e05041488c3c80cb05d40fa8205044e01940868009037e070405889b9069904360048425021a045e4328c4f10bd04361bd838480cb05d40fa8205044e01940868053028a045c0c78189167a229c18c8b16828b0de40fe4117967e2c6418c88a8822b063c355410d8376135c135810d076607f2086c9b9073d01960ba81f5044e08141df800b0a0a0b74212806501eb014c30581371b220514695406589ae090408a877a80ab218c40688650f061f52005c17503ea087c11282ef03ea015410f800b0d12085415b8009074a00241df854707ea0ba40328d6f05421ffa032c3f51bfd01560fa8225043e05d41778065001607d40ba8e0f077e1a240ef89c701ea044c32e805502a20a441a240558d12151c2cf84e7077e1a240ef810d00aa0a441ac410d8376076c18c846481eb089c34482050c16271c1df81df0a8e0d4417183a101ea) (q (ReplayFast.packedGroup 6 0x52c08a4097848200ea008c6b50bd607d410c8e0f0cb6022427f81b70a4a025c07a809b05f2371c0088e651cc105d604282e481df02ec1c580ee80ef19e40fa82191c1e0b9c16e80771c620dc20b8c41d06c105b607e8028808f0e2c023416180060b3a0afc24906ca04162fd8a7b079238aa03fc681070205c2031c64911da080a025c07f0442018c20681050095055e00d824d0ec905561ab852c829f38640f5802e82970e0469741458e8e08cc325864f0ca2128c250810505be2962041c50b000e101470c802f010607920a1c2b909f213ec4ec4133880a142c0b0411d86120482077c5950b3215e41f988f881a717ec0a18c4e807707d401d40a7871a029a01dc0b113f607d401d40bb871a0e2c3d4403b807619f43ed403b83ea02ec01d800317520e341c08d2f084a034a06dc38d04c102ee0fa803b0006036c5d484e71d5615ec5da83ed0176058412440db807601ee0018ba901c2179403d842506c900ee01d81f501dd00f62fa8622807719f400386388073036c6ee403784f609f200bc06702ee0d7c01d80171e6e00e414e86930c9e00f414f8bc70f1a1a3415b8c2318520064348847108a630ac5d6845d006e2fd40c1888b05422212088c4250341041e04085dc817717e410d40b1816202ec07fc0b100a607d433e833501a3118c51a82551e9e0a5406881be81f30e047bc40e98702277206cc529139e0e9a058c0d9016207ba070c381065103660fa85e50cfa1f6c0f784f90702034e0a987e717061f82026c38b0099031632880ff149d030e43d8ea106d902ee2f78be28163139c02d40af8f6e1e843da87b9017a1e9a053c38b0f650286134825e812b17243dd409189b60dc2047cf4305010206003865b0d1501e62f38c3c80cb2a5c478405f86be016416c405d808e1eec48584f1123d01563dc848d0f5100260048b76803f05f402a801f00b900ae01587ac80bb07d410c8360801708740054047808e13ec27787ac808f240427987b0805713ac3d540259e8615d200ac04d123e242c27488fe80171cb406c400996fa16fc4964007800e066c0044007800e002c3388e0b000e1424005c0070e3a005432d800b0a5e002444087150ce6383c0fa80ed01fa08144868765051609bc72f8e0b0c161a5c34784e7016e0fa42378195004a031c71e84af093608d404a8933163d00962a3817501aa35ec1e78d5480170024707800b000e19cc38e865b1cbe1a3c050400b800e19cc00a865b020204243b2824d1cbe382c34784bd0055001e00a800b000e00244a0871d008e19e401280bb00fa39ac09b8dd31935011e0038e0f01da1c744a0801500160094440807d018900960128007800e07d410a8047083a0b92023c047002a001c00580091282383c38e81f501da081402e805f00ae023a02fc5e91c1e03f40fa825b0122191c3b2405d826e017455889a916f20aec5c0405d826e017402f893312362df202fc079075e07fc62782a116f90176552899f14ba2dda023c881000f0194040804700be07d40048e0f044a19e400a85e90cb6001c16e80a70d1e1d647848110808f020403289410016005470780ed03e2015c023805d075e12bc71e863d01610206040806481230a2c04840658012002c32d860b026e02bc33c80651c1e07d41028227044a01e41d7870b000d019603280af801607d41028227026e01e43a68aac81430b9c0678154810303a400a407995562a944998ab0808f2a2c5488779153d00ae023802a80cb1af400a405f8526005632d801500be1a341378065001219cc1f24065802a017c137868d0cb60024032867907c90196005805f128207d411380151c1e03b410288810d1a196c04084c70026064c0628065057a1ad40e2406580ca058c1fb811b062a0b1414d824712660ea45a78d73166901961998b13161a24cc58c405f8cb600540048e0f03ea040c07e821500be19cc72f868f10c1017e00a8065002a220438e800b03ea081403c8e0f01da028402f808e8143002c00480150e3a220470781f50a52028405786b50e9e15b40de895d018604c4148836b1e3a0c5a061c48702bd02be10281068143005400588811c1e03b4273808f86660176357805c802b0054012c94103ea383c10a80a0802b002400a8e010016002438e8e0f01da023c00a8679014e07d4102828b004a0382053c35d0011023e1cb801480b7102c04740158012196c707805b0e3a19cc0538e5f0d1e001c00a8afa814f0024797805b8012250405381f5044e002c707820501da02bc0708a5705ce0ce416e84530e9a016c098829106d60b6c18b405b886a034c273805a815f0fb406140a7801625047078a57021207d410a8227067207e405340a58a4a0292053c5630a8e077c08680af19ea029c03a874d0dda1ab2061c0c301f1041e083814481c3051407085970c7615e42588b12820f030c070cacb12662e045748a97163103165868b3516f62162061c59712b615e45be40af821a225c44f889b09e2322a053c981131a265c7b68c8a813f0384285814a8137027c2ba400b92821c74053809b0012002c70781f5042a02bc05080bb8cf239ac1dc81f5042a031404080130d6a2ecc2a18e6d0bc5002e05780c301d20474032811d015e030c00480030cf217a432d81070016053c32d81328017005c03180bb0272002a0a7cadd03d9047605780c301d2) (ReplayFast.packedGroup 6 0x86434480510226382c273806f005a17241c4807a805b19cc13b868f03ea08ac7078655029e00b42bb824080df19cc089803101ea00bc70781f5043203b47978e0b0d12139c028814f00de23d471e890080df00c408582dd06de0ea43b88909120e17e403786aa829f107c09a414983ea077c16e837102620a3a085c77111e503d67978673006203dc08580f51c161a242738771028505066fe81491c7903d6797810b006222ec07b87a309ee1a2407a410b86fa00c407b8673029e382c34484e70282309c085414f86fe1eaa0a3c3890fcd05160a088bc82870e243ef414186fe1eb208ac7b506fe230a017c673006216340178f2f02260454344813301d504ee09980cf053a0274095c7651c6238bc1b780ab025504ce0fa8e0f020603f40398764822b00c407b858d040e19cc19781ad1c161a24273811502160dfc07a4115822a17241898d5e822b0e241be87bc82171dc43d640f781ee0e241be87e281ef1ec41bf88be805f0814018858d03ea00bc104837f071208140fa86730062382c34484e701eb1dc445e40cf819e0146028873318be1d92028c36f06da014415440ef8cca199c578402f805e1e8410687bc81d3265c3ea81d110e103662a385631b3d00c60188689006205e40188715000e1634069c96f09ce03a41fa80ef0186036401f832301a503be1fa80c301b2213c5c4853281b303642af83cb0a6503a61bf8153045e28a403689e513cd037e2fe86a881b31dc441c40d786fe27b2061c85100f71dc441d406d86fe280201fcf1b13f900c6036800f000e00fc0188eaf00f6026c05c85050bfa19945c186a9057e1f6a03dc42500d900c6003800f1d5e1094018406d801e001c03d80a500da01f401f8eaf0172001c29e84991b6a1f6c18185f51e7901ee007800700f6025e04d8245014a17ec79e80b880f7003c0038eaf04aa19dc12285f9001e001c05286670d560ea41b6406d807e001c007858d0cb201ec33c84ff170e06dc75780c30d6a109404b81b50d1a3bd41f0858b040203640364097800e003c04d85fd012d030e01f807b036e0fb4003800f048a030c63f809a8187109403dc00f000e029401f8eaf018602e429e849d1b6a01ea061c667048a17e4354853d0171025e15d831b010501ee09987da807f003c04b803f0186001c04d81b3000e01f405c81e91d762a82018c09b048a01ec63f80310bee26c404182b10fb5030e0078097007e001c04d81b500fa06cc05c80a3893614d43328dcf1f460e4c5ca403f800e00fc051800f000e025c061809a807f001c01f800f012e026c0d980a50a6e1994003800f0d5a0ea41d188eb017100fe01f800f000e025c04d86bd0fb6030e75780c1970602e201fc007001e00fc0d940a593de0dfc41e409b90be0dfc506403f807e06d41bf8c57107901ee122807b0b760dfc42f4097884a003c003867704aa0db41d48e750cee09541b683a9001e0dfc06040838faa0dfc4a2407d92f220ba03dca130b762832026cb6d167e090c3b8404b95ea2c1c62b8a88807f280c4f78c57138500be10789388037095473f400f801e001c0fa820500060e341c58b850f6d003e2c6800f009a012c017801b00060e041c687bd1752139c01f8eab068e065c124403f8bca19f401d87db040a0fcc2cc401b83462e1c085801b0476020a017c11501c20134025811509ce149403d803b029e1014017803f08e21a5c052407b8cfa0cd400780030b1a08140a3823b0ef6055c33b836480c739fc06f87648097013433e800f00060e041c6804b00c62ea4273807b0fb6025c03e87d8812f2f542988159084a057a025c04d0006025c02581b6812f013433e833500060454273814507f60fb4206852302ae19dc5ef8364809b01340ef800f013619e400183810496025c1c0838d0f7a19f40d7858d0cb2127c35e803b0fb63a4403a8bab0316041c076840d02b5028e35e87da809b000c1c08097009a026a04bc143175101360018c2100970fb45da8eaa80530e0407489350232219a00fcc6f02a5003e014804b0006007c007804d03ea08647078045000e19e40ba82dd012e01da026c04b001e007c01481f50432383c022865b000605b4051804d0472026402c813881470b740fa8045000619dc04bce7f026204e416b404d8096007c0fa8205009a0452007c04b005207d410c8e0f008a025c051850501ae078c2a180c3001e08e2061c04b03ea0814003842507160cfc499831c812f012c00380bb0096197c00f81f5040a001c001868105920e341c58a970f55013633e80f6803f00a400f804a8053012c0fa82191c1e025c44080fd0052013202fc1390186017a014c04500510136025865f03ea081400380030099025e025865f000e000c07780f5012e109403b40f583ea08647078003028204ea077c04b0cbe07d41028007000603d4026c0ef0d02109402640f58096001c0fa8219040a05840b88046812f19f40a840838d7a00ea025c04b084a0d94041867d066a0c6c08282488107012c21280f900060d9404181870bc9020e1b2804b0d7a15e400180968097012c031c0e10229012e33e833500c619dc0ab809b0a16020c02581548107026c33e83351d5615ec04140638006018c0708ba880c70d9407a809b0a1619f419a804b02aa093410981571d5617f403140f5813619f419a85790107000c04180968137)))) (q (q (ReplayFast.packedGroup 6 0x382c2738e5f0d321a5c0128e330caa024c00a803f006a17ec332801f19360dba00fc6990332048c1544015802a07346d686530aee004c00a803d045e007c0a986a90bc2199449f403d807a030c025814101ad00f61bf803d1d1a31ec2fd89870f8d00f6414802f106d004634480090afe25bc273877113d20dfc41a400f8ce61954008800f0b02382c13b86970d1e2f8c5d080250de602dc04882f2804b19cc13b869717422f8c34785810caa095433683db004d003e3448025006a00fc2fd866503be3cbc00783cb0d55003e08785470c16003c6868d5500d60fd201ac06d10a100c60a2837d028500b637980b705e50096344896f09ce00543b889ca802b157c1fa837f045d0046004857f00221a24004834b09ce15fc12e80f30abd0046344800904ba077c797800910ee043c4b784e71a1603542af400f81de031c21b86a88013002421280108013004433b800900e200b4018800f0b1a005444081f51c1e03f40818133040a0864076802100820094042807b010d009649688ff152e02144784015802219dc0048071005a00c400780151c1e018c0fa82590262009416e836f002e036401a868d02ca389c415816703e604f41784035801e00b404380710cee0b741b783a91c1e07d41028063026200c401a8a9700bd00d632d80990be2045c2e480351e4220f2012c071002a07d411580111c1e018c12b81f90011005603880310b1a005407540178f76013c4354015802201c4018858d1c1e07d4031810900e500460048071005a196c018800f00ca19e4008888103ea383c29480fd02060814076802504320054074803d0d6a2f9c2f581c902720db471f8016802b24a4499892f0d6a17ac11681c90029009633c8071005a196c018800f0b1a0094039836d075201dc04380810d1a386c0b48e9c810316340838099092e01ee059805e80ef24a4540892c802300c403880650b1a004403b80ea804b248402e4011806201c40048065005a003c012801103ea081401e40258012019404484ff0346127c5c38525006201c433c858d03ea032c040807315ba1a3c1b680251c5a38ec1a74065801200b4038865b0062003c2c6807b110207d402882050c8e00f404c806501b2017c54b8087871220ba032c92d00ca23fa03dc009005a00c4007858d02aa054449080e900f61eec4858b9911fe023c04f403d822e00f40b780d880bb028419780f4806b0b8401a828e807b24cc4944015802a00f405581c2809f242c5cc88fe807b0054713882b18b100562cd836b0372071c62c4009802a1094038803d03ea08641158e0f002a08140168031001e16340278077029e03a400488ff152e05b4478404f80e200f40fa821902e2005602e8071007a07d410c822b1c1e00b4018800f00c604c4043851300ae005404e8289050a32e41698c99009e107c155404f83be0b741768caf009e32ac0c0879e813b00b40078071007a383c0fa821900ba0334043c88102ad01760a8802d0062003c074890b00ba1dc448f406f962e2cf40178b6a80bf0e2440f403d821a00f4038802d0cb600c4007858d02160b3402f867900de220470782ab03f607dc1b68371024e027404380130785027633c837106da1634166809d01461a3426f816a8147028c716816912560762037c03d021a042c01880710b1a03ac016800f00be0814018804d00e201bc70780c91de901be09a8285071201ba09ac86b11ce24b40ae891481d316fc09d405f801e00c401680710b1a017c440813300ae19dc00a85bf157a1dc45b3405f8062163404e800f005a01c402f85bf01d219dc3b28073008a383a074cabd16ce217c072c4f10ee1013602688b68147247c47f8929122a028c47340d98712218a054c92911ce1904496405f90d2247c02e8dfd121501361c487d4807b01c4016865b0062003c2c686b7009a02a444081f51c1e011408b803d026a017c213892080bf196c0fa8679026a129410c82051102036429c8e1d0d22017a06cc60b026e323c55783e101ca366201ec2050b1a01cc11b81fb01b219e41b8832f014203a401e8336822f24bc1c4886481d3319426d8d79036224cc19240a9809a00b4018858d0152036621289208153013433c802d00e200c400780a903ea081410c817102921eec432816f10c502a60268071005a00c4007858d01420cbc0aa80d901d2081404e804515f601cc4a480a9066e233400b81ca81d3003c018802d065e02840ef8d471abe21a410580e881b30cbc05080d8809b01c401680310b1a04344908677009a02560fa8e0f01fa04cc02282191f0d0136038811703ea08647078031005a16340868921001e077c031813102ae144c16e804d009e02520abc1f500c604c432d82fd0a8e158c0f98362802b247c00a87711215045e018802d021a163449080711c1e018c322810a81eb182c07a410d806201c40fa800f005a08145c2815681b3077c06c8d47021a045a0abc863071224b20aace0f00e10546018810b040a003c016814f8b2a15e4494813b8712217a085c1f500e1018e33b806281eb04dc6be40d983be09b2066c0570a26036203dc86b0b7e228a038c02d00620cd2037c79f0242207c1658071064100b633987750059014609d8e0f019a0142017c4e90ee100b633980f503ea0814089806f005a0e24428816f109d00b607a8673005e3cbc0188e0f03ea) (ReplayFast.packedGroup 6 0x1d1433c8007001619340fa8045043a0054006801b17a50036197800c802b019c0988e3f06d900360e583c9079e05340b38e8701f5002e0028009000607d47078007008a0874010812e8013000c002800700121a2400e4003800a001c0058003001a1d1476880150d1a1a3c7a4877302d2202200ac00b001a00140018ed11f2e0674707400380520014003800d0e8a0cbc005867700c607d409880150d1e04e40e582770005005633b85810cb6095c7cb819101160442001c00301410036002800d001619dc0038094801b00240028007003a002c33b802901da0054456890d005a382c273800c802b002c002806304ae0024003801d0cb60bf41b1868f06b500361c483068017002c0028007001a220400a838b071a00aa00ac1f5000e383c07e812b00061974340400b800a00340fa8e0f01fa011400f800b000a001c00681f51c1e03f40958673003e1d1410e826511020cbc05081170086005408d860b026e01742e18017015100560028007001a07d470780fd025619cc00f82650e8a087402180a1065e03b4440805d0c1604dc00a8017800e07d470780fd025619cc133802504e635aa00ac0a9002a38f4043400d800a001c0138745006600a401882050462003400b80030046002c08080bb01b62ea40238163023a01e2011c033002e00d400280170cbe000c01380310462087400381f9008e1a0200bc00d000a009c0188231040a00a40198745000e008c0058101002d008e00280270e8a00cc0068031043a08c40118007040a005e026801700be0e2401b402383f2008a006c0270052001420385ed000e00341a040378f3e0c3c0904035823e02b4082811a8067009c0028029000e19cc01b80ce806307d4002402d9206245c01788f68053383c0024027800a007e0038009001e0076053892507122162007c0070ce601447078101025607d2002c00f000a00a2008c10f002203c4185401b803a2e6a008c81f002223c2007c005001e1c5419a400f801e006c2f78005066a19cc013801f1741009e00280f7035a0cd401386891d1a00c2010c6570ca219342c1867903ae008200ec1250e7600ca00dc01d000b003c0028327007a088c4b3842f053100160078005007200b2002c00f003600b401a85ef0a0e00fc3ed8505000a024c757807d137e049405c8dc9093614c46da403f801e04fc016c01b006a141c0164035801e00fc01c8035007f003c00d803d007e1a244b3824503661f6c75783ed091a118405c403f801e04fc01ec00903521a2400d40338cf222d200dc00f00360c6c01f800f006600e6111803c806700fc004801b0e2a00e40018297006500fe00d800f0636006c38a80a5007e006c00782230e2a04fc515806f017230343ed403f80361c54016403d94a202c201cc301166900ce5028b608037003c00d81790066088c09f80b10fb602947578c0d017100ce00d8179005b00240d4401b801e006c111802d006602c44b3840b00821f6c05281b31d5e3d5c05c4033801e04fc00d402d801e006c3398967003f10b4705401b8012034c0d4400f8036003c00489fb006614a401c801f0d6a179c61e850504e2318a00fc01b0cfa0cd400489fb0072007c1b2802d0006046412440398036197c00489fb0006003c01c86808067006c016867d001227ec00781af00661f6c01d820502420c2401e8079049100f600d802d0cfa00cc3ed81af007608140b940398cfa0cd400280e08067006c00489fb00d2003a016c38112bd006e00d800f0053243419a4027822a0df40a34025921623c448a8c0d1259007600481aa8037009400d801d003f007c068401d801e00944868eaf013601a406087da8037009401385e7003a006c049401d804a009c2f3800f0126318c00e85d2804f009432b8033004d00063ed8083035e043c0788000804f003c4868096804b00240078179034d000603a80011e0602347488298801f00940078334804704dc0114025805a03e40168003007a009c2f380290cf20094049812506e208fc1b281291d5500a6016803d004e00fc32f800300fe0e34205897b029627cc062824b0abd006e00e86570cee108c64b82550b02006c227866d024604b2013c02d0cbe00e401e8003004e1a0460084e70052127c2058ab5034a016c39b8c210d3e085c06480e3012500e6016803d004e000c01c8248807f0e0401640278cae19dc20f8c9704aa16047a7802701fd00e65d48039073500f60168035801227ea016c00f036600d4016800f007a179c0128093024a1d641d4809b15023aba01ec00f0012069a01ac00f006a00b44f785370012281c01e8ed1141a3a8c0a9403d8fda13c4205814100f900d6016800f006a179c05286670a6e00f4768809b01be3aba01ec0a50816015c1a1807c806b00240078d48805b00b4212800f048a020c04d8eaf017a224c0da40338cee107c12a80d10b023d3c013c01b06da009c01980e706cd00b6016800f0cae02941228e8d013619dc12a85811e9e00cc179402d801e00245bc8b35001214dc3338e8d0d5a2e245b9402588c6007e21388b9004d005659c8a910c822cf2008c38313a5003e3398655001200440d5868904ee1a5c347800f0b022e840168be2801f002400881ab0d1219cc13b868f0d2e1a6470584e704fa1c5407b800f0caa00543b2812b04ea0182008c6890e2a003c0088f2f0ce6)) (q (ReplayFast.packedGroup 4 0x9fa00fc003055d006e3dc83790006236200ac50f0009002e00f801b002a1fac0bc800a8037007c0bc801a803f00243f6401b80121fb434487dd0fbe00bc3f1400b80121fb43f1801f003627cc1d48c7b0fce0ecc3eb8e9f0015007e3f085070fc614d463d87e70a060d2a00dcf2b0fbd005e1bc800d801a000c00b801b1e3e26cc1c4800711a5007634480048037001400b800300360dfc1c48689135e001c468401b81ca005e00280170a1e000c00b80190fea00343fc859f0696200474687fc8033140c7864017800a000c3f9800d0ff21a2401787f4801b05e4002400b80060032002c00b000900560028179000a000c3eb81130ce21f7c63587e2801b272400640118ce6001c05a805080031ad42b6869f0c66004400080070d6a0a0c0ac8c11086a1b1c1ed80490e8a1062008c001000e094c2b7400b800e002a000c6b50ada14a40ac801500760a0c00086b50ada1a7c61e86b50ada05642b782830a52005400b8ddf1ad200ec60884350dce019c00c84d50021005e35a856d0a5215bc6b480170d6a0f6c26a8334802f1ad42b685290506056400a803b00030c6c0bc8000802b1ad400a848907b613540024015802a016421a40158d6a02fa006c7d706ee1e8a005c003030900260018052800b18e4001c003084a001400180091c1e) (q (ReplayFast.packedGroup 3 0x2002c3770019000e1ba800c8003000c0008e57001100060048003000a1e043d6800f0f4a00041d982a4800700443d880030f4a0ecc46d87ae8023007c3dd86b3138a004c00d801f0f7600143da801117da1e92009c009002a006406e859f06961eb43d8801b1d1a1ed2004c0090f7500160028179003a008c65b80210c2e004c64b80ae8047008c27380050f6221a46fe86890f59007601086170f62015401184e7003a15743d64021800a006c3d880210f021eb2011c0050f62008c00d85e71c1a1ac42ec87ac8047001400e87ad06961ed474687b08003144452480010ece1e92010c01b0bce1ac42ec40018002) (ReplayFast.packedGroup 0 0x2005c001800a8003001c002800d06f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35146 : (runProg 6 (evenMask 217) (s35146,get4 s35146 0) p35146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h89 h94 h96 h99 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s35146 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4810 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5400,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1744,(R Z6276 u104 104),Z1744,Z1744⟩,(R u63 Z2839 63)⟩,⟨⟨Z291,Z4955,Z291,Z291⟩,⟨Z986,(R Z5538 u117 117),Z986,Z986⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6672,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z476,Z5158,Z476,Z476⟩,⟨(R u71 Z1171 71),Z5768,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u100 Z2270 100),Z7031,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3443⟩,⟨⟨Z654,Z5283,Z654,Z654⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5869 u117 117),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u121 Z2535 121),Z7773,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4859 u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z902,Z5426,Z902,Z902⟩,⟨(R u100 (R u99 Z1796 99) 100),Z6352,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z316 7),Z5048,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1032,(R Z5573 u117 117),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z6749,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z519,Z5178,Z519,Z519⟩,⟨Z1212,(R (R Z5792 u109 109) u117 117),Z1212,Z1212⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7211,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3517⟩,⟨⟨Z705,Z5304,Z705,Z705⟩,⟨(R (R Z1495 u89 89) u94 94),Z6028,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2611,Z7850,Z2611,Z2611⟩,(R Z4751 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4877 u76 76) u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z919,Z5468,Z919,Z919⟩,⟨Z1888,(R Z6432 u104 104),Z1888,Z1888⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z341 7),Z5082,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,Z5719,Z1082,Z1082⟩,⟨Z2185,Z6857,Z2185,Z2185⟩,Z3322⟩,⟨⟨(R u28 Z554 28),(R Z5204 u117 117),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1290 28),(R Z5817 u109 109),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 Z2417 63),Z7392,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3691⟩,⟨⟨(R u71 Z745 71),(R Z5336 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1602 u96 96) u127 127),Z6104,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2671,(R Z4770 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z4898 u76 76) u117 117),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z969 u67 67),Z5488,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6520,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z418 65),Z5109,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1132 7),(R Z5743 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2232 99),(R Z6896 u104 104),(R u99 Z2232 99),(R u99 Z2232 99)⟩,Z3382⟩,⟨⟨Z618,Z5261,Z618,Z618⟩,⟨Z1360,Z5841,Z1360,Z1360⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7553,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3868⟩,⟨⟨(R Z808 u96 96),Z5379,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u65 Z1695 65),Z6188,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4791 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4818 u76 76) u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z875,(R Z5408 u117 117),Z875,Z875⟩,⟨(R u100 Z1751 100),Z6292,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2858⟩,⟨⟨(R Z295 u69 69),(R Z4975 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z990 28),Z5548,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6700,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨Z486,Z5162,Z486,Z486⟩,⟨Z1182,Z5772,Z1182,Z1182⟩,⟨(R u100 Z2276 100),Z7078,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3449⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5288 u109 109) u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z5968,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨(R u121 Z2548 121),Z7784,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4709 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4863 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,Z5454,Z906,Z906⟩,⟨(R u99 Z1808 99),Z6372,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨(R u71 Z322 71),Z5054,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1046,Z5578,Z1046,Z1046⟩,⟨(R Z2131 u109 109),(R Z6762 u116 116),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5185,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1224,Z5797,Z1224,Z1224⟩,⟨(R u126 Z2390 126),(R Z7263 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3524⟩,⟨⟨(R u7 Z714 7),Z5310,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,Z6040,Z1553,Z1553⟩,Z2626,(R Z4757 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4881 u76 76) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z942,(R Z5473 u109 109),Z942,Z942⟩,⟨Z1897,Z6448,Z1897,Z1897⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z361 71),Z5086,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5725 u109 109),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2189,(R Z6879 u116 116),Z2189,Z2189⟩,Z3326⟩,⟨⟨(R u28 Z558 28),Z5213,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z5821 u109 109),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R Z2449 u109 109),Z7453,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3756⟩,⟨⟨(R u71 Z751 71),(R Z5365 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6120,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2679,(R (R Z4776 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4914,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z974,(R Z5495 u117 117),Z974,Z974⟩,⟨(R Z1972 u104 104),Z6572,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u65 Z431 65),Z5138,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),Z5750,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2243,Z6900,Z2243,Z2243⟩,Z3388⟩,⟨⟨Z624,Z5266,Z624,Z624⟩,⟨Z1387,(R Z5847 u117 117),Z1387,Z1387⟩,⟨Z2493,(R Z7586 u116 116),Z2493,Z2493⟩,Z4179⟩,⟨⟨(R u1 Z814 1),Z5384,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z6216 u104 104),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u126 Z2812 126),(R (R Z4795 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4850 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,(R Z5413 u117 117),Z887,Z887⟩,⟨Z1755,Z6308,Z1755,Z1755⟩,(R (R Z2875 u117 117) u127 127)⟩,⟨⟨(R u7 Z304 7),Z5016,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1008,Z5557,Z1008,Z1008⟩,⟨(R Z2053 u36 36),Z6713,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3197 126)⟩,⟨⟨(R Z490 u76 76),(R (R Z5168 u109 109) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1194,Z5780,Z1194,Z1194⟩,⟨(R u100 Z2285 100),(R Z7147 u104 104),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3472⟩,⟨⟨Z683,Z5293,Z683,Z683⟩,⟨Z1447,Z5984,Z1447,Z1447⟩,⟨Z2576,Z7793,Z2576,Z2576⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4868 u76 76) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z910,Z5458,Z910,Z910⟩,⟨(R u100 (R u99 Z1853 99) 100),Z6392,(R u100 (R u99 Z1853 99) 100),(R u100 (R u99 Z1853 99) 100)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5067,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R Z1070 u69 69),Z5584,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6790,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z545 u67 67),Z5193,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1232 u96 96),Z5802,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2401,(R Z7278 u104 104),Z2401,Z2401⟩,Z3547⟩,⟨⟨(R u7 Z722 7),(R Z5319 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1558 32),Z6056,(R u32 Z1558 32),(R u32 Z1558 32)⟩,(R u99 Z2655 99),(R Z4761 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4886 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z948,Z5478,Z948,Z948⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z6476 u104 104),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z366 71),Z5093,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1108,Z5733,Z1108,Z1108⟩,⟨Z2219,Z6886,Z2219,Z2219⟩,Z3355⟩,⟨⟨(R u28 Z563 28),(R Z5218 u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1341,(R (R Z5828 u109 109) u117 117),Z1341,Z1341⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7459 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3799⟩,⟨⟨Z771,Z5370,Z771,Z771⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z6148,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,(R Z2690 u36 36),(R (R Z4780 u76 76) u117 117)⟩⟩,⟨⟨⟨Z247,Z4935,Z247,Z247⟩,⟨(R u28 Z978 28),Z5500,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1976 u104 104),Z6592,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z3047 121)⟩,⟨⟨Z452,Z5146,Z452,Z452⟩,⟨(R u7 Z1148 7),Z5756,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2249,Z6928,Z2249,Z2249⟩,Z3415⟩,⟨⟨Z637,(R Z5273 u117 117),Z637,Z637⟩,⟨(R (R Z1391 u89 89) u92 92),Z5854,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R Z2504 u104 104),(R Z7658 u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4377⟩,⟨⟨(R u1 Z827 1),(R Z5390 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1720,Z6232,Z1720,Z1720⟩,(R u126 Z2818 126),(R Z4802 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4854 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z895,Z5422,Z895,Z895⟩,⟨Z1763,Z6336,Z1763,Z1763⟩,Z2884⟩,⟨⟨(R u7 Z309 7),(R Z5029 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5564 u109 109),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u57 Z2086 57),Z6727,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z514,Z5173,Z514,Z514⟩,⟨(R u32 Z1200 32),Z5786,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2313,Z7193,Z2313,Z2313⟩,Z3501⟩,⟨⟨(R Z701 u94 94),Z5298,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6012 u104 104),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7817 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4872 u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z914,Z5464,Z914,Z914⟩,⟨Z1876,Z6408,Z1876,Z1876⟩,(R u57 Z2941 57)⟩,⟨⟨(R u7 Z337 7),Z5073,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5714,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2166,Z6835,Z2166,Z2166⟩,Z3317⟩,⟨⟨Z550,(R Z5200 u109 109),Z550,Z550⟩,⟨(R u57 Z1242 57),Z5809,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2409 63),Z7291,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3666⟩,⟨⟨(R u71 Z736 71),Z5324,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1590,(R Z6084 u104 104),Z1590,Z1590⟩,(R Z2661 u116 116),(R Z4765 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4892 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z961,(R Z5483 u109 109),Z961,Z961⟩,⟨Z1925,Z6492,Z1925,Z1925⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u1 Z389 1),Z5099,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),Z5738,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u99 Z2224 99),Z6890,(R u99 Z2224 99),(R u99 Z2224 99)⟩,Z3373⟩,⟨⟨Z599,Z5229,Z599,Z599⟩,⟨Z1352,(R (R Z5833 u109 109) u117 117),Z1352,Z1352⟩,⟨Z2463,Z7497,Z2463,Z2463⟩,Z3824⟩,⟨⟨Z788,Z5375,Z788,Z788⟩,⟨(R u1 Z1678 1),Z6172,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2732,(R Z4785 u76 76)⟩⟩,⟨⟨⟨Z269,Z4947,Z269,Z269⟩,⟨Z982,Z5506,Z982,Z982⟩,⟨(R u7 Z1987 7),(R Z6656 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3060 121)⟩,⟨⟨Z461,Z5152,Z461,Z461⟩,⟨(R u71 Z1163 71),(R Z5761 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2258,Z6955,Z2258,Z2258⟩,Z3427⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5278,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5860,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R u57 Z2509 57),(R Z7728 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4535⟩,⟨⟨(R u65 Z843 65),(R Z5395 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1739 100),Z6248,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u63 Z2827 63),(R Z4806 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4811 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z859 u89 89),Z5401,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1746,Z6280,Z1746,Z1746⟩,(R u63 Z2840 63)⟩,⟨⟨Z292,Z4964,Z292,Z292⟩,⟨(R u28 Z987 28),Z5540,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u71 Z2018 71),(R Z6680 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3118 u116 116)⟩,⟨⟨Z483,Z5159,Z483,Z483⟩,⟨(R u71 Z1172 71),Z5769,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2271,Z7038,Z2271,Z2271⟩,Z3445⟩,⟨⟨Z657,(R Z5285 u109 109),Z657,Z657⟩,⟨(R u28 Z1408 28),Z5956,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u121 Z2541 121),Z7775,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4655⟩⟩,⟨⟨⟨Z35,(R (R Z4860 u76 76) u109 109),Z35,Z35⟩,⟨Z903,(R Z5427 u117 117),Z903,Z903⟩,⟨(R u100 (R u99 Z1797 99) 100),Z6356,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z317 7),Z5049,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1038,Z5574,Z1038,Z1038⟩,⟨(R u121 Z2119 121),Z6755,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 Z3228 63)⟩,⟨⟨Z531,Z5180,Z531,Z531⟩,⟨Z1215,(R Z5793 u109 109),Z1215,Z1215⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z7260 u104 104),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3519⟩,⟨⟨(R u7 Z707 7),Z5305,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1496 u89 89) u94 94),Z6030,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R Z2612 u116 116),(R Z4752 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4878 u76 76) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z938,(R Z5469 u117 117),Z938,Z938⟩,⟨Z1893,Z6436,Z1893,Z1893⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z342 7),Z5083,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1088,(R Z5721 u117 117),Z1088,Z1088⟩,⟨Z2186,(R Z6858 u104 104),Z2186,Z2186⟩,Z3323⟩,⟨⟨Z555,Z5205,Z555,Z555⟩,⟨(R u28 Z1291 28),(R Z5818 u109 109),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2432,Z7440,Z2432,Z2432⟩,Z3694⟩,⟨⟨(R u71 Z746 71),Z5338,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6108,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2673,(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4899 u76 76) u117 117),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z970,(R Z5490 u117 117),Z970,Z970⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6524,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z422 65),(R Z5111 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z5744,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 Z2233 99),Z6897,(R u99 Z2233 99),(R u99 Z2233 99)⟩,Z3384⟩,⟨⟨Z620,Z5262,Z620,Z620⟩,⟨Z1384,(R Z5843 u117 117),Z1384,Z1384⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7557 u104 104),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z3979 u76 76)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5380,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6192,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4792 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4819 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,Z5409,Z877,Z877⟩,⟨(R u100 Z1752 100),Z6296,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R Z2872 u117 117) u127 127)⟩,⟨⟨(R Z296 u69 69),(R Z5008 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z997,Z5549,Z997,Z997⟩,⟨(R u71 Z2023 71),(R Z6704 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R Z487 u76 76),Z5163,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1186,(R Z5775 u117 117),Z1186,Z1186⟩,⟨(R u100 Z2279 100),(R Z7080 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3469⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5289 u109 109),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5972,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R Z2556 u117 117),(R Z7785 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4864 u76 76) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,Z5455,Z907,Z907⟩,⟨(R u99 (R Z1817 u67 67) 99),Z6380,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R Z2926 u116 116)⟩,⟨⟨(R u71 Z330 71),Z5058,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1047,Z5579,Z1047,Z1047⟩,⟨Z2145,Z6775,Z2145,Z2145⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z5187 u117 117),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1227,(R Z5798 u117 117),Z1227,Z1227⟩,⟨(R u126 Z2391 126),Z7264,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3525⟩,⟨⟨(R u7 Z716 7),Z5316,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1554 32),Z6044,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2631,(R Z4758 u76 76)⟩⟩,⟨⟨⟨Z87,(R Z4883 u76 76),Z87,Z87⟩,⟨Z943,Z5474,Z943,Z943⟩,⟨Z1898,Z6452,Z1898,Z1898⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z362 71),Z5088,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5727 u109 109),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2196,Z6880,Z2196,Z2196⟩,Z3351⟩,⟨⟨(R u28 Z560 28),(R Z5214 u109 109),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5823 u109 109),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7456 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3793⟩,⟨⟨Z754,Z5366,Z754,Z754⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6124,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2681,(R Z4777 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4919,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z975 28),Z5496,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1973 u104 104),Z6580,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z436 u89 89),(R Z5140 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u7 Z1143 7),(R Z5753 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z6909,Z2245,Z2245⟩,Z3390⟩,⟨⟨Z625,Z5268,Z625,Z625⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z5848 u117 117),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2499,Z7587,Z2499,Z2499⟩,(R Z4221 u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5386 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z6220,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u126 Z2813 126),(R Z4796 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4851 u76 76) u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z891,Z5415,Z891,Z891⟩,⟨Z1756,Z6316,Z1756,Z1756⟩,(R Z2876 u127 127)⟩,⟨⟨(R u7 Z305 7),(R Z5017 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5559 u109 109),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2054,Z6723,Z2054,Z2054⟩,(R u126 Z3198 126)⟩,⟨⟨(R Z492 u76 76),(R Z5169 u109 109),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1195,Z5781,Z1195,Z1195⟩,⟨(R Z2291 u76 76),(R Z7158 u104 104),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3488⟩,⟨⟨Z685,(R Z5294 u117 117),Z685,Z685⟩,⟨Z1459,Z5988,Z1459,Z1459⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7794 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4869 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z911,Z5459,Z911,Z911⟩,⟨(R u100 Z1859 100),(R Z6396 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z334,(R Z5069 u117 117),Z334,Z334⟩,⟨(R (R Z1072 u69 69) u117 117),Z5710,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6791 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z3302 126)⟩,⟨⟨Z547,Z5194,Z547,Z547⟩,⟨(R Z1233 u96 96),(R Z5803 u117 117),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2402,Z7287,Z2402,Z2402⟩,Z3550⟩,⟨⟨(R u7 Z723 7),Z5320,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6060,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R u99 Z2656 99),(R Z4762 u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4887 u76 76),Z141,Z141⟩,⟨Z950,Z5479,Z950,Z950⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6480,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨(R u71 Z368 71),Z5095,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5734 u117 117),Z1114,Z1114⟩,⟨(R u99 Z2220 99),Z6887,(R u99 Z2220 99),(R u99 Z2220 99)⟩,Z3357⟩,⟨⟨Z564,Z5220,Z564,Z564⟩,⟨(R u28 Z1346 28),(R Z5829 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2454,Z7460,Z2454,Z2454⟩,Z3800⟩,⟨⟨(R u32 Z774 32),Z5371,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1659,(R Z6152 u104 104),Z1659,Z1659⟩,(R Z2691 u36 36),(R Z4781 u76 76)⟩⟩,⟨⟨⟨Z259,(R Z4944 u109 109),Z259,Z259⟩,⟨(R u28 Z979 28),Z5501,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1977,(R Z6596 u116 116),Z1977,Z1977⟩,(R u121 Z3048 121)⟩,⟨⟨Z453,Z5148,Z453,Z453⟩,⟨(R u7 Z1149 7),(R Z5757 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2252,Z6942,Z2252,Z2252⟩,Z3422⟩,⟨⟨(R Z646 u69 69),Z5274,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1393 u89 89),Z5855,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2505 u104 104),Z7659,(R Z2505 u104 104),(R Z2505 u104 104)⟩,(R Z4389 u109 109)⟩,⟨⟨(R u1 Z828 1),(R Z5391 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1729,Z6236,Z1729,Z1729⟩,(R Z2821 u117 117),(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4855 u76 76) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z897,(R Z5423 u109 109),Z897,Z897⟩,⟨(R u100 (R u99 Z1792 99) 100),Z6340,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,Z2885⟩,⟨⟨(R u7 Z311 7),(R Z5034 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1023,Z5566,Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z6731,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3204 126)⟩,⟨⟨Z515,(R Z5174 u117 117),Z515,Z515⟩,⟨Z1201,(R Z5789 u109 109),Z1201,Z1201⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7198,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3503⟩,⟨⟨(R Z702 u94 94),(R Z5299 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6016,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2607 u116 116),Z7837,(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4873 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z915,(R Z5465 u109 109),Z915,Z915⟩,⟨Z1877,Z6416,Z1877,Z1877⟩,(R u57 Z2945 57)⟩,⟨⟨(R u7 Z338 7),Z5078,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,Z5715,Z1076,Z1076⟩,⟨Z2171,(R Z6837 u116 116),Z2171,Z2171⟩,Z3318⟩,⟨⟨Z551,Z5201,Z551,Z551⟩,⟨(R u57 Z1248 57),(R Z5811 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u63 Z2411 63),Z7303,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3670⟩,⟨⟨(R u71 Z739 71),Z5325,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1591,Z6092,Z1591,Z1591⟩,Z2667,(R Z4766 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4894 u76 76) u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z964 u67 67),(R (R Z5484 u109 109) u117 117),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1928,Z6500,Z1928,Z1928⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u1 Z392 1),Z5100,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),(R Z5739 u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2225,Z6892,Z2225,Z2225⟩,Z3375⟩,⟨⟨Z606,(R Z5231 u117 117),Z606,Z606⟩,⟨Z1353,(R Z5835 u109 109),Z1353,Z1353⟩,⟨Z2472,Z7508,Z2472,Z2472⟩,Z3825⟩,⟨⟨Z799,Z5376,Z799,Z799⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6176,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2735,(R Z4788 u76 76)⟩⟩,⟨⟨⟨Z270,(R Z4948 u117 117),Z270,Z270⟩,⟨Z983,(R Z5534 u109 109),Z983,Z983⟩,⟨(R u7 Z1992 7),Z6660,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3069 u127 127)⟩,⟨⟨Z465,(R Z5153 u117 117),Z465,Z465⟩,⟨(R u71 Z1165 71),(R (R Z5764 u109 109) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2261,Z7001,Z2261,Z2261⟩,Z3428⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5279,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5863 u117 117),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u57 Z2512 57),Z7731,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4571⟩,⟨⟨(R u65 Z847 65),Z5397,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1740 100),Z6252,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u63 Z2830 63),(R Z4807 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4816 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5404 u117 117),Z864,Z864⟩,⟨(R u100 Z1749 100),Z6284,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2848⟩,⟨⟨Z293,Z4968,Z293,Z293⟩,⟨(R u28 Z988 28),Z5542,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2019 71),(R (R Z6684 u104 104) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z484,Z5160,Z484,Z484⟩,⟨(R u71 Z1174 71),(R Z5770 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2273 100),Z7049,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3446⟩,⟨⟨Z663,(R Z5286 u109 109),Z663,Z663⟩,⟨(R u28 Z1409 28),Z5960,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2542 121),(R Z7782 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4667⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4861 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,Z5428,Z904,Z904⟩,⟨(R u100 (R u99 Z1799 99) 100),Z6360,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z320 71),(R Z5051 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1041,Z5575,Z1041,Z1041⟩,⟨(R u121 Z2123 121),Z6760,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 Z3229 63)⟩,⟨⟨Z535,Z5181,Z535,Z535⟩,⟨Z1220,(R Z5794 u109 109),Z1220,Z1220⟩,⟨(R u126 Z2386 126),Z7261,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3521⟩,⟨⟨(R u7 Z710 7),(R Z5307 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1497 u94 94),Z6032,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2613,(R Z4753 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4879 u76 76) u109 109) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,Z5470,Z940,Z940⟩,⟨Z1894,Z6440,Z1894,Z1894⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z343 7),(R Z5084 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5722,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2187,(R Z6869 u104 104),Z2187,Z2187⟩,Z3324⟩,⟨⟨(R u28 Z556 28),Z5206,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1302 28),(R (R Z5819 u109 109) u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2434,Z7441,Z2434,Z2434⟩,Z3696⟩,⟨⟨(R u71 Z748 71),Z5363,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6112,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2675,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z4901 u76 76),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z972 28),Z5491,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1957,(R Z6528 u116 116),Z1957,Z1957⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z424 65),Z5112,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5745,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2238,Z6898,Z2238,Z2238⟩,Z3385⟩,⟨⟨Z621,Z5263,Z621,Z621⟩,⟨Z1385,Z5844,Z1385,Z1385⟩,⟨Z2487,Z7561,Z2487,Z2487⟩,(R Z4031 u76 76)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5382 u109 109),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6200,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4793 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4824 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z879,Z5410,Z879,Z879⟩,⟨(R u100 Z1753 100),Z6300,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R (R Z2873 u117 117) u127 127)⟩,⟨⟨(R Z297 u69 69),(R Z5013 u109 109),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z999,(R Z5551 u109 109),Z999,Z999⟩,⟨Z2044,Z6708,Z2044,Z2044⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R Z488 u76 76),(R Z5165 u109 109),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u32 Z1187 32),Z5777,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2280,Z7081,Z2280,Z2280⟩,Z3470⟩,⟨⟨Z679,(R Z5290 u109 109),Z679,Z679⟩,⟨(R u32 (R u28 Z1413 28) 32),Z5976,(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2560,(R Z7788 u104 104),Z2560,Z2560⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4865 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,(R Z5456 u109 109),Z908,Z908⟩,⟨(R u100 (R u99 Z1846 99) 100),Z6386,(R u100 (R u99 Z1846 99) 100),(R u100 (R u99 Z1846 99) 100)⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R u71 Z331 71),(R Z5065 u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1049,(R Z5581 u117 117),Z1049,Z1049⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6784,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5188 u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R Z1229 u96 96),Z5799,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u126 Z2393 126),Z7266,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3545⟩,⟨⟨(R u7 Z719 7),Z5317,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1555 32),Z6048,(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R Z2635 u179 179),(R Z4759 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4884 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z945,Z5476,Z945,Z945⟩,⟨(R (R Z1919 u69 69) u109 109),Z6460,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z363 71),Z5091,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,(R (R Z5728 u109 109) u117 117),Z1103,Z1103⟩,⟨(R Z2212 u171 171),Z6884,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3352⟩,⟨⟨Z561,Z5215,Z561,Z561⟩,⟨(R (R Z1339 u89 89) u94 94),(R (R Z5824 u109 109) u117 117),(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7457,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3794⟩,⟨⟨Z758,Z5368,Z758,Z758⟩,⟨(R u32 Z1614 32),Z6128,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2684,(R Z4778 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4921,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z976,Z5497,Z976,Z976⟩,⟨(R Z1974 u104 104),(R Z6584 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z3034 57)⟩,⟨⟨Z440,Z5141,Z440,Z440⟩,⟨(R u7 Z1145 7),Z5754,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2246,Z6911,Z2246,Z2246⟩,Z3412⟩,⟨⟨Z628,Z5270,Z628,Z628⟩,⟨(R (R Z1389 u89 89) u92 92),Z5850,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨(R Z2501 u104 104),Z7656,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z4313⟩,⟨⟨(R u1 Z823 1),Z5387,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,(R u126 Z2815 126),(R Z4797 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4852 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z892,Z5420,Z892,Z892⟩,⟨Z1757,Z6328,Z1757,Z1757⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u7 Z306 7),Z5019,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5562 u109 109) u117 117),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R Z2055 u36 36),Z6725,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 Z3200 126)⟩,⟨⟨Z493,(R Z5170 u109 109),Z493,Z493⟩,⟨(R u32 Z1197 32),(R Z5783 u117 117),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2308,Z7167,Z2308,Z2308⟩,Z3498⟩,⟨⟨Z689,Z5295,Z689,Z689⟩,⟨Z1461,Z5996,Z1461,Z1461⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7795,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4743 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4870 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z912,(R Z5460 u117 117),Z912,Z912⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6400,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u7 Z335 7),Z5070,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5712,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2163,Z6807,Z2163,Z2163⟩,(R u126 Z3304 126)⟩,⟨⟨Z548,Z5198,Z548,Z548⟩,⟨(R Z1234 u96 96),Z5805,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u63 Z2404 63),(R Z7288 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3613⟩,⟨⟨(R u7 Z725 7),Z5322,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 Z1566 63),Z6068,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u99 Z2658 99),(R Z4763 u76 76)⟩⟩,⟨⟨⟨Z158,(R Z4889 u76 76),Z158,Z158⟩,⟨Z952,(R Z5481 u109 109),Z952,Z952⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6484,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z386 u104 104),Z5097,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1123 u94 94),Z5735,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2222,Z6888,Z2222,Z2222⟩,Z3359⟩,⟨⟨(R u28 Z565 28),Z5224,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1347 28),(R Z5830 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2459,Z7487,Z2459,Z2459⟩,Z3821⟩,⟨⟨(R u32 Z777 32),Z5373,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u1 Z1666 1),Z6160,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2692 u36 36),(R Z4782 u76 76)⟩⟩,⟨⟨⟨Z267,Z4945,Z267,Z267⟩,⟨Z980,(R Z5503 u117 117),Z980,Z980⟩,⟨(R u7 Z1981 7),Z6600,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3058 121)⟩,⟨⟨Z456,Z5150,Z456,Z456⟩,⟨(R u71 Z1158 71),Z5758,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,Z6943,Z2254,Z2254⟩,Z3424⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5275,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5857 u117 117),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2506 u104 104),Z7701,(R Z2506 u104 104),(R Z2506 u104 104)⟩,(R Z4405 u117 117)⟩,⟨⟨(R u1 Z830 1),(R (R Z5393 u109 109) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1730,Z6240,Z1730,Z1730⟩,Z2825,(R Z4804 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4856 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z899,Z5424,Z899,Z899⟩,⟨(R u100 (R u99 Z1793 99) 100),(R Z6344 u116 116),(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,Z2888⟩,⟨⟨(R u7 Z314 7),Z5036,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1025,Z5569,Z1025,Z1025⟩,⟨(R u57 Z2095 57),Z6733,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3205 126)⟩,⟨⟨Z517,Z5175,Z517,Z517⟩,⟨Z1205,(R Z5790 u109 109),Z1205,Z1205⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7199,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3505⟩,⟨⟨(R Z703 u94 94),Z5300,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6020,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2608 u116 116),(R Z7843 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4874 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z916,Z5466,Z916,Z916⟩,⟨Z1879,Z6420,Z1879,Z1879⟩,(R u57 Z2947 57)⟩,⟨⟨(R u7 Z339 7),Z5079,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,(R Z5717 u109 109),Z1077,Z1077⟩,⟨Z2177,Z6852,Z2177,Z2177⟩,Z3319⟩,⟨⟨(R u28 Z552 28),Z5202,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u57 Z1254 57),(R Z5812 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 Z2413 63),Z7316,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3689⟩,⟨⟨(R u71 Z740 71),(R Z5332 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1600 u96 96),(R Z6096 u116 116),(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2668,(R Z4768 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4895 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z966 u67 67),(R Z5485 u109 109),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1931,Z6512,Z1931,Z1931⟩,Z3018⟩,⟨⟨(R u1 Z398 1),(R Z5107 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1128 u94 94),Z5740,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u99 Z2226 99),Z6893,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3376⟩,⟨⟨Z609,Z5259,Z609,Z609⟩,⟨Z1358,Z5838,Z1358,Z1358⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7518,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3854⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5377,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u65 Z1692 65),Z6180,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2738,(R Z4789 u76 76)⟩⟩,⟨⟨⟨Z288,Z4950,Z288,Z288⟩,⟨(R u28 Z984 28),Z5536,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1993 7),Z6664,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3071⟩,⟨⟨Z472,Z5154,Z472,Z472⟩,⟨(R u71 Z1167 71),(R Z5765 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2267 u36 36),Z7003,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3430⟩,⟨⟨Z652,(R Z5281 u117 117),Z652,Z652⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5864 u117 117),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u57 Z2518 57),(R Z7732 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4631 u109 109)⟩,⟨⟨(R u65 Z849 65),Z5398,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1741 100),Z6260,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u63 Z2836 63),(R Z4808 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4817 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z868,Z5406,Z868,Z868⟩,⟨(R u100 Z1750 100),(R Z6288 u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2857⟩,⟨⟨(R Z294 u69 69),(R Z4971 u109 109),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z989,(R Z5543 u109 109),Z989,Z989⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6688 u104 104),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R Z3120 u92 92)⟩,⟨⟨Z485,(R Z5161 u117 117),Z485,Z485⟩,⟨(R u71 Z1175 71),Z5771,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2274,Z7064,Z2274,Z2274⟩,Z3447⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5287 u109 109),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u28 Z1410 28),Z5964,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u121 Z2547 121),Z7783,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4703⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4862 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z905,Z5429,Z905,Z905⟩,⟨(R u99 Z1805 99),Z6368,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R u71 Z321 71),(R Z5052 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1044,(R Z5577 u117 117),Z1044,Z1044⟩,⟨(R u121 Z2125 121),Z6761,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 Z3231 63)⟩,⟨⟨Z538,Z5184,Z538,Z538⟩,⟨Z1221,Z5796,Z1221,Z1221⟩,⟨(R u126 Z2388 126),Z7262,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3522⟩,⟨⟨(R u7 Z713 7),(R Z5308 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1498 u89 89) u94 94),Z6036,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,Z2620,(R Z4754 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4880 u76 76) u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z941,Z5471,Z941,Z941⟩,⟨Z1895,(R Z6444 u116 116),Z1895,Z1895⟩,(R u121 Z2954 121)⟩,⟨⟨(R u7 Z344 7),Z5085,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5723,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2188,Z6878,Z2188,Z2188⟩,Z3325⟩,⟨⟨Z557,Z5212,Z557,Z557⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z5820 u109 109),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z7442 u116 116),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3732⟩,⟨⟨(R u71 Z749 71),Z5364,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1605 u127 127),Z6116,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2677,(R Z4775 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4910,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨Z973,Z5492,Z973,Z973⟩,⟨(R Z1971 u104 104),Z6532,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u65 Z428 65),Z5113,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),(R Z5748 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2242,(R Z6899 u116 116),Z2242,Z2242⟩,Z3386⟩,⟨⟨Z623,(R Z5264 u117 117),Z623,Z623⟩,⟨Z1386,Z5845,Z1386,Z1386⟩,⟨Z2490,Z7563,Z2490,Z2490⟩,Z4103⟩,⟨⟨Z811,Z5383,Z811,Z811⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6212,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u126 Z2809 126),(R Z4794 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4849 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,(R Z5412 u117 117),Z882,Z882⟩,⟨(R u100 Z1754 100),Z6304,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2874 u117 117)⟩,⟨⟨(R Z298 u69 69),Z5015,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1002,Z5556,Z1002,Z1002⟩,⟨(R Z2052 u36 36),(R Z6712 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z489 u76 76),(R Z5166 u109 109),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u32 Z1193 32),(R Z5779 u117 117),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u100 Z2282 100),Z7146,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3471⟩,⟨⟨Z680,Z5292,Z680,Z680⟩,⟨(R u28 Z1414 28),Z5980,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2563,Z7791,Z2563,Z2563⟩,(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4866 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,Z5457,Z909,Z909⟩,⟨(R u100 (R u99 Z1848 99) 100),Z6390,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,(R Z2928 u104 104)⟩,⟨⟨(R u71 Z332 71),Z5066,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1060,(R Z5582 u117 117),Z1060,Z1060⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6789,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z544 u67 67) u76 76),Z5190,(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1230 u96 96),Z5800,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u126 Z2394 126),(R Z7267 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3546⟩,⟨⟨(R u7 Z720 7),Z5318,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6052,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R u99 Z2651 99),(R (R Z4760 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4885 u76 76) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z947,(R Z5477 u117 117),Z947,Z947⟩,⟨(R (R Z1920 u69 69) u117 117),Z6472,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z365 71),Z5092,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R Z5730 u109 109),Z1105,Z1105⟩,⟨(R u99 Z2217 99),Z6885,(R u99 Z2217 99),(R u99 Z2217 99)⟩,Z3353⟩,⟨⟨(R u28 Z562 28),Z5216,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5826 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2452 u127 127),Z7458,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3795⟩,⟨⟨(R u32 Z770 32),(R Z5369 u117 117),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6136,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R Z2689 u36 36),(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4927,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z977,(R Z5499 u117 117),Z977,Z977⟩,⟨Z1975,Z6588,Z1975,Z1975⟩,(R u121 Z3046 121)⟩,⟨⟨Z450,Z5142,Z450,Z450⟩,⟨(R u7 Z1146 7),Z5755,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,(R Z6912 u104 104),Z2248,Z2248⟩,Z3413⟩,⟨⟨Z631,Z5271,Z631,Z631⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5853 u117 117),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R Z2502 u104 104),Z7657,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z4359⟩,⟨⟨(R u1 Z825 1),Z5388,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1717,(R Z6228 u116 116),Z1717,Z1717⟩,(R u126 Z2816 126),(R Z4799 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4853 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z5421,Z894,Z894⟩,⟨Z1758,(R Z6332 u104 104),Z1758,Z1758⟩,Z2878⟩,⟨⟨(R u7 Z308 7),Z5027,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5563 u109 109),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2083,(R Z6726 u104 104),Z2083,Z2083⟩,(R u126 Z3201 126)⟩,⟨⟨Z503,Z5172,Z503,Z503⟩,⟨Z1198,(R Z5784 u117 117),Z1198,Z1198⟩,⟨Z2310,Z7169,Z2310,Z2310⟩,Z3500⟩,⟨⟨(R Z699 u94 94),Z5296,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1464,Z6008,Z1464,Z1464⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7796 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4871 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z913,Z5462,Z913,Z913⟩,⟨Z1871,Z6404,Z1871,Z1871⟩,(R u57 Z2940 57)⟩,⟨⟨(R u7 Z336 7),Z5071,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5713 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2164,(R Z6816 u116 116),Z2164,Z2164⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u28 Z549 28),Z5199,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1239 57),(R Z5807 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u63 Z2407 63),Z7289,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3663⟩,⟨⟨(R u71 Z733 71),(R Z5323 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u63 Z1568 63),Z6080,(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u99 Z2659 99),(R (R Z4764 u76 76) u117 117)⟩⟩,⟨⟨⟨Z162,(R Z4891 u76 76),Z162,Z162⟩,⟨Z958,(R Z5482 u109 109),Z958,Z958⟩,⟨Z1924,(R Z6488 u116 116),Z1924,Z1924⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z387,(R Z5098 u117 117),Z387,Z387⟩,⟨(R Z1124 u94 94),Z5736,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u99 Z2223 99),Z6889,(R u99 Z2223 99),(R u99 Z2223 99)⟩,Z3372⟩,⟨⟨(R u28 Z566 28),(R Z5227 u109 109),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1349 28),(R (R Z5832 u109 109) u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2461,(R Z7488 u116 116),Z2461,Z2461⟩,Z3823⟩,⟨⟨Z780,(R Z5374 u109 109),Z780,Z780⟩,⟨(R u1 Z1677 1),Z6168,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2731,(R Z4784 u76 76)⟩⟩,⟨⟨⟨Z268,Z4946,Z268,Z268⟩,⟨(R u28 Z981 28),(R Z5504 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1986 7),Z6628,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3059 121)⟩,⟨⟨Z459,Z5151,Z459,Z459⟩,⟨(R u71 Z1161 71),Z5759,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2255,(R Z6944 u116 116),Z2255,Z2255⟩,Z3425⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5277 u109 109),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5858 u117 117),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2507,Z7702,Z2507,Z2507⟩,(R Z4407 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5394 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1732,Z6244,Z1732,Z1732⟩,Z2826,(R (R Z4805 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4857 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,Z5425,Z901,Z901⟩,⟨(R u100 (R u99 Z1794 99) 100),Z6348,(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,Z2897⟩,⟨⟨(R u7 Z315 7),Z5040,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1027,Z5570,Z1027,Z1027⟩,⟨(R u121 Z2112 121),Z6744,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z518,Z5176,Z518,Z518⟩,⟨Z1209,(R Z5791 u109 109),Z1209,Z1209⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7200 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨(R Z704 u94 94),Z5301,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1487,(R Z6024 u116 116),Z1487,Z1487⟩,⟨(R Z2610 u116 116),(R Z7849 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4876 u76 76) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,Z5467,Z917,Z917⟩,⟨Z1885,Z6428,Z1885,Z1885⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u7 Z340 7),Z5081,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,Z5718,Z1079,Z1079⟩,⟨Z2183,Z6853,Z2183,Z2183⟩,Z3320⟩,⟨⟨Z553,Z5203,Z553,Z553⟩,⟨Z1288,Z5814,Z1288,Z1288⟩,⟨(R u63 Z2415 63),Z7362,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3690⟩,⟨⟨(R u71 Z742 71),Z5335,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1601 u96 96) u127 127),Z6100,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2670,(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4896 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z968 u67 67),(R Z5486 u109 109),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1937,(R Z6516 u104 104),Z1937,Z1937⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z415 65),Z5108,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1129,Z5741,Z1129,Z1129⟩,⟨(R u99 Z2230 99),Z6895,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3378⟩,⟨⟨Z615,(R Z5260 u109 109),Z615,Z615⟩,⟨Z1359,(R Z5839 u117 117),Z1359,Z1359⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7520 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3866⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5378 u117 117),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u65 Z1694 65),Z6184,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4790 u76 76)⟩⟩,⟨⟨⟨Z290,Z4952,Z290,Z290⟩,⟨(R u28 Z985 28),Z5537,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1997 7),(R Z6668 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u28 Z3091 28)⟩,⟨⟨Z473,Z5155,Z473,Z473⟩,⟨(R u71 Z1169 71),(R Z5766 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2269,(R Z7004 u104 104),Z2269,Z2269⟩,Z3441⟩,⟨⟨Z653,Z5282,Z653,Z653⟩,⟨(R u32 (R u28 Z1406 28) 32),Z5866,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u57 Z2525 57),(R Z7771 u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4641 u109 109)⟩,⟨⟨(R u65 Z853 65),(R Z5399 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z6272,Z1743,Z1743⟩,Z2837,(R (R Z4809 u76 76) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35146 ok35146)
